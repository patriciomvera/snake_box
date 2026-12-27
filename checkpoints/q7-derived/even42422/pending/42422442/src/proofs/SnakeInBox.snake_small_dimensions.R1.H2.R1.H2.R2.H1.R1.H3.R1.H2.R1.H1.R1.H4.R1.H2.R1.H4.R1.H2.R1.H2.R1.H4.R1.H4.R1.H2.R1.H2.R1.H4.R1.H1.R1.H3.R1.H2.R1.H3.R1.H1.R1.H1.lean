import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s30379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 1044936279962452104) (lf 11543085086) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306155323589) (lf 9298122893429356281928) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735783) (lf 130856380489838) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 110512261111941) (lf 89620666892316) (lf 110512261111941) (lf 110512261111941)) (node (lf 33538661720085) (lf 138550679928886) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272279) (lf 1044920335097200652) (lf 15101272279) (lf 15101272279)) (node (lf 16577880279) (lf 107761266884616) (lf 16577880279) (lf 16577880279))) (node (node (lf 30238650327047) (lf 819747502097350696) (lf 30238650327047) (lf 30238650327047)) (node (lf 516157) (lf 783718697226534942) (lf 516157) (lf 516157)) (node (lf 15101305041) (lf 1130494776001740822) (lf 15101305041) (lf 15101305041)) (node (lf 3318163) (lf 7674728321559367811092) (lf 3318163) (lf 3318163))) (node (node (lf 125906229469349) (lf 1135007169977540662) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559225) (lf 8855401018067335692328) (lf 12953559225) (lf 12953559225)) (node (lf 13282160193960349040680) (lf 138003206307896) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227973) (lf 9076680890955053170744) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 131954482479139) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 100066832859176) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130856783577290) (lf 698139315229851656) (lf 130856783577290) (lf 130856783577290)) (node (lf 62129856946257) (lf 1130534364192292972) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 42334217805837) (lf 900827138327379996) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 139651399532616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056415) (lf 828747553117241358) (lf 2056415) (lf 2056415)) (node (lf 16577896665) (lf 5534689831825006821388) (lf 16577896665) (lf 16577896665))) (node (node (lf 153935386148872) (lf 810742501865848876) (lf 153935386148872) (lf 153935386148872)) (node (lf 1466523) (lf 918834384642424862) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 1130537656955863062) (lf 1892515) (lf 1892515)) (node (lf 3162383) (lf 747680006213517334) (lf 3162383) (lf 3162383))) (node (node (lf 127005338443943) (lf 1080973869248479267) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 8855337969871575646252) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638012073) (lf 118760410406980) (lf 15638012073) (lf 15638012073)) (node (lf 3244369) (lf 972891881875308612) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 12080144436) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 117659287601196) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948553) (lf 118757658787848) (lf 16174948553) (lf 16174948553)) (node (lf 132507124990160) (lf 7231790284410349322248) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1215988393071165446) (lf 107213926793246) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 135802102669463) (lf 131956428636256) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369933) (lf 10403037198) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 1062968268711362572) (lf 1024123) (lf 1024123))) (node (node (lf 8117414155484147122316) (lf 810743601377476654) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 1135039055815114782) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 1098968479434702884) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 9002947939163911618582) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241189) (lf 138551552344148) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 7379562419573154644020) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 14496784454) (lf 68726792233005) (lf 68726792233005)) (node (lf 3318163) (lf 13959299142) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 688195) (lf 2617368583) (lf 2617368583)) (node (lf 11216124835161132335144) (lf 100067638165556) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 12544308438262509879316) (lf 666609718919331852) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549875) (lf 7231871349203642138632) (lf 16980549875) (lf 16980549875))) (node (node (lf 5704491029) (lf 117660831105054) (lf 5704491029) (lf 5704491029)) (node (lf 3825655849) (lf 7527055294175667142684) (lf 3825655849) (lf 3825655849)) (node (lf 15101321431) (lf 138003206012948) (lf 15101321431) (lf 15101321431)) (node (lf 9335178535360133824700) (lf 9002686729286012026900) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 417827) (lf 900827139937992756) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 8855256902879259574312) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 1062940781927301158) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 129753378816036) (lf 3244337) (lf 3244337))) (node (node (lf 57728185999369) (lf 1144052856904466556) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874766045380) (lf 1135007169977679926) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 9298240007368016167116) (lf 138003206504528) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3178861) (lf 16376332404) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 12885426206) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 9372081006510169096264) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735727) (lf 2056408) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 900812293645844612) (lf 774708756574732316) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93091568025198314593337364) (lf 12885590080) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778333) (lf 1071941932861472780) (lf 778333) (lf 778333)) (node (lf 17114783927) (lf 1107960283043250184) (lf 17114783927) (lf 17114783927))) (node (node (lf 100065692762246) (lf 918841537642201128) (lf 100065692762246) (lf 100065692762246)) (node (lf 417835) (lf 819749693805658142) (lf 417835) (lf 417835)) (node (lf 827427) (lf 1130511268676403222) (lf 827427) (lf 827427)) (node (lf 3514795) (lf 107762072190996) (lf 3514795) (lf 3514795))) (node (node (lf 6641602578041397330052) (lf 105564055699520) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 7527055302971760164908) (lf 581699) (lf 581699)) (node (lf 13282160193960214593576) (lf 1130533261190987832) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3227975) (lf 12348604472) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 1335326) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674276) (lf 117659019165736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783577230) (lf 1130493675550572552) (lf 130856783577230) (lf 130856783577230)) (node (lf 7584211025) (lf 1099009161364930670) (lf 7584211025) (lf 7584211025))) (node (node (lf 95118293049477) (lf 107212853379100) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 131955086458956) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 85221681184782) (lf 1728667) (lf 1728667)) (node (lf 16577667257) (lf 81373255860236) (lf 16577667257) (lf 16577667257))) (node (node (lf 1286299) (lf 918828887084204067) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 1144014369366392862) (lf 2056347) (lf 2056347)) (node (lf 1990851) (lf 747687708499165220) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 7674674279463350894614) (lf 3408153) (lf 3408153))) (node (node (lf 100617059360903) (lf 112155823800355) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026930679425286276) (lf 8855355984270085161004) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960523) (lf 1062957274601717828) (lf 7449960523) (lf 7449960523)) (node (lf 3473749) (lf 9076734940747651481668) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074117765) (lf 13087719478) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260750) (lf 139649520484396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132506252353741) (lf 1062934733338279944) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986913395) (lf 8559955857719852957704) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 98960543219742) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 139654083887216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 738675560972320788) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 91268994875406) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399822) (lf 918829992434565166) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980123837) (lf 6641602578033813061672) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 828753601303609382) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 6789149506826970382372) (lf 3260709) (lf 3260709))) (node (node (lf 31338833174537) (lf 1080981571400237142) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 900818887158333492) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 129752774836294) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490145) (lf 15838576710) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4765048839) (lf 15033720928) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 117659824472116) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 747682759690207244) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549813) (lf 8560036922513145774088) (lf 16980549813) (lf 16980549813))) (node (node (lf 810733704834072708) (lf 131948912074782) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543145) (lf 9297969746852769595420) (lf 4362543145) (lf 4362543145)) (node (lf 17114587351) (lf 1130533258775068692) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544365527102) (lf 738671707447132180) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1466531) (lf 1008905283517022260) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 900812290088566824) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 1098969578946330662) (lf 7449927719) (lf 7449927719)) (node (lf 3424567) (lf 101166210285606) (lf 3424567) (lf 3424567))) (node (node (lf 101716168335497) (lf 95667980976156) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044953874766045320) (lf 9298059838636526469184) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 9298226494919463764140) (lf 1130533262801600592) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342701)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 14362001438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 1144052852273938516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 1130534363923857512) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885804043) (lf 810737553593761820) (lf 2885804043) (lf 2885804043)) (node (lf 134702859493557) (lf 138551351017536) (lf 134702859493557) (lf 134702859493557)) (node (lf 104576584825608356753915930) (lf 1107970729880502284) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421719) (lf 8707800026287440527368) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117659959222406) (lf 1080956277062172707) (lf 117659959222406) (lf 117659959222406)) (node (lf 1548459) (lf 1135001672419213342) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 118757658902550) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 8560226080294565445652) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113556504708) (lf 1135012670153392192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 8855247897879028072492) (lf 1663171) (lf 1663171)) (node (lf 15638257833) (lf 1130538758749208632) (lf 15638257833) (lf 15638257833)) (node (lf 3162443) (lf 14497022008) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 13087604776) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 139649252048936) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 1130504670667014152) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584161873) (lf 15973179502) (lf 7584161873) (lf 7584161873))) (node (node (lf 774704907278172292) (lf 1080971123422527516) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508503) (lf 15033172052) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 1130531059349127182) (lf 1810525) (lf 1810525)) (node (lf 15638143161) (lf 90169349013516) (lf 15638143161) (lf 15638143161))) (node (node (lf 10478164980977407000588) (lf 963877534184423468) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 1080973869248479262) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 90170355925028) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 882787995034877974) (lf 3440925) (lf 3440925))) (node (node (lf 8486322024707362447522) (lf 1008918477656555596) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 7896026214343152943150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 1098986071620747332) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 14497120324) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 13423108168) (lf 13221798021) (lf 13221798021)) (node (lf 7583686701) (lf 109962840309806) (lf 7583686701) (lf 7583686701)) (node (lf 5839167571) (lf 1098963530357309448) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 972859992011096072) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 109964249595934) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1144000075715035164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 828747553519894548) (lf 16980353181) (lf 16980353181)) (node (lf 14020088513050675216444) (lf 14496677902) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15033958556) (lf 1008901984982138926) (lf 15033958556) (lf 15033958556)) (node (lf 12684992669) (lf 9297933724652820332584) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 91269867552806) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 972878685588095012) (lf 3211559) (lf 3211559))) (node (node (lf 2751766537) (lf 1144031966183538774) (lf 2751766537) (lf 2751766537)) (node (lf 114912455598217) (lf 7896125296833490157620) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057823949) (lf 134150821412934) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195235) (lf 8707908152260916215888) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10134610055) (lf 16107044931) (lf 10134610055) (lf 10134610055)) (node (lf 16308953267) (lf 139650057355316) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 882790748511567884) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 7674674271766769500168) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 139648916504606) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719529) (lf 7527172387765978988572) (lf 106115288719529) (lf 106115288719529)) (node (lf 1585320401457348688) (lf 1107970730417373204) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555360443547838) (lf 7674593213570546450452) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88255274414894044227608610) (lf 1144013269854871604) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114341567) (lf 9298059825442386935848) (lf 17114341567) (lf 17114341567)) (node (lf 16040927463) (lf 11141341222) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 114360350015526) (lf 3350935) (lf 3350935))) (node (node (lf 128105521160357) (lf 109961632350236) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925323) (lf 9298077853035035983936) (lf 1925323) (lf 1925323)) (node (lf 69826572574767) (lf 1130537660848177232) (lf 69826572574767) (lf 69826572574767)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 3020201997) (lf 17046683678) (lf 3020201997) (lf 3020201997)) (node (lf 16040845521) (lf 698134917183275016) (lf 16040845521) (lf 16040845521)) (node (lf 17114718383) (lf 1130538761970434152) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476787339) (lf 819740898585133084) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 117661166649416) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 698140415144149006) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 1044953869933412360) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3825377289) (lf 1144006675268616232) (lf 3825377289) (lf 3825377289)) (node (lf 1564843) (lf 1080959575597105182) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 1062934734277804054) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 134150351650836) (lf 3178765) (lf 3178765))) (node (node (lf 88859811084653856798556166) (lf 918844280247222307) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 7896026213243641315372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241449) (lf 107762541969476) (lf 15638241449) (lf 15638241449)) (node (lf 3490125) (lf 118760409710660) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 11678277678) (lf 2483200005) (lf 2483200005)) (node (lf 7449468943) (lf 105564659515436) (lf 7449468943) (lf 7449468943)) (node (lf 14027432137) (lf 85221278531592) (lf 14027432137) (lf 14027432137)) (node (lf 132507057856721) (lf 16846323828) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7527046286980775231620) (lf 1144021518205829148) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 123159664394326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 1130534357884059662) (lf 6510321693) (lf 6510321693)) (node (lf 1108019664322756792) (lf 9395814412) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10537312397) (lf 1135001675037114412) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 1135019264605519902) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 1130531060825522212) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 936831191234428950) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 1144026466477916236) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 9298122879135705120814) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930667) (lf 16845930564) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391835) (lf 1044949469739221062) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543577607) (lf 13691543628) (lf 1543577607) (lf 1543577607)) (node (lf 4362444841) (lf 123156980039726) (lf 4362444841) (lf 4362444841)) (node (lf 1089988771729391762) (lf 16845438984) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329300533) (lf 972867688592605192) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1220629) (lf 10939432990) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 756690504942682140) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338079) (lf 137998641971220) (lf 6510338079) (lf 6510338079)) (node (lf 1139548161054703836) (lf 7231799298206673846292) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1335331) (lf 1144009973803499566) (lf 1335331) (lf 1335331)) (node (lf 4362592311) (lf 7527082322370501181480) (lf 4362592311) (lf 4362592311)) (node (lf 9003074085041038983332) (lf 118758397141030) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195179) (lf 11006427172) (lf 3195179) (lf 3195179))) (node (node (lf 57727112224777) (lf 1144046255204073539) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668971721) (lf 1135006070466052148) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507057627309) (lf 1269830) (lf 132507057627309) (lf 132507057627309)) (node (lf 3211625) (lf 135253889826896) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 12214501430) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108004270019068054) (lf 936833944040112140) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69826975162423) (lf 7674728314962298044424) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3691241495) (lf 878296496611885096) (lf 3691241495) (lf 3691241495)) (node (lf 12953526453) (lf 8855355975473992138780) (lf 12953526453) (lf 12953526453)) (node (lf 193520556802128) (lf 9933119508) (lf 193520556802128) (lf 193520556802128)) (node (lf 3187075) (lf 972878684514353172) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 100061195821110) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 9298077839840896450600) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 101165472202808) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 882806686732550200) (lf 3522881) (lf 3522881))) (node (node (lf 1044936279962468516) (lf 131951865233436) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388872717) (lf 8855355999663247949896) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143666995246) (lf 127557845606504) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 11677319198) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 8855446071655795523656) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 138005085618292) (lf 16175194343) (lf 16175194343))) (node (node (lf 92368171745412) (lf 85766403506204) (lf 92368171745412) (lf 92368171745412)) (node (lf 64324987297813) (lf 139650191573046) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384969) (lf 1130531059214909452) (lf 14564384969) (lf 14564384969)) (node (lf 16577880247) (lf 936823494653034504) (lf 16577880247) (lf 16577880247))) (node (node (lf 47832447049751) (lf 878301994170105896) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007677) (lf 900812289282998302) (lf 1007677) (lf 1007677)) (node (lf 15101272273) (lf 828747553654112278) (lf 15101272273) (lf 15101272273)) (node (lf 3350935) (lf 972885281584218132) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 1144014371850010678) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 9298239969427482083368) (lf 106115624304824) (lf 106115624304824)) (node (lf 108807456308923179341512744) (lf 1044936279022436408) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293509) (lf 107764488110136) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (node (lf 130303739125901) (lf 109962437656616) (lf 130303739125901) (lf 130303739125901)) (node (lf 122059750981774) (lf 1130484879457419272) (lf 122059750981774) (lf 122059750981774)) (node (lf 7584211053) (lf 1099008061853302892) (lf 7584211053) (lf 7584211053))) (node (node (lf 9887652997285959254020) (lf 918841536836894748) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9002839869819446395028) (lf 13690896460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826971) (lf 1130504671069667342) (lf 1826971) (lf 1826971)) (node (lf 16577896633) (lf 6051198665889813790732) (lf 16577896633) (lf 16577896633))) (node (node (lf 1269787) (lf 810742495423397932) (lf 1269787) (lf 1269787)) (node (lf 2056371) (lf 100061195714590) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1130538756467507222) (lf 1990891) (lf 1990891)) (node (lf 3211535) (lf 91269531746326) (lf 3211535) (lf 3211535))) (node (node (lf 100616656707719) (lf 1080973874818842696) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026932878649893058) (lf 918828887621337132) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8855486620552901755048) (lf 138003206406212) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375445) (lf 8560226106682844512324) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074084997) (lf 13087703092) (lf 11074084997) (lf 11074084997)) (node (lf 855780147877691534) (lf 123156845821996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16175079633) (lf 138003205914632) (lf 16175079633) (lf 16175079633)) (node (lf 132507124957392) (lf 666607516339306504) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1215997189164187654) (lf 95668450738206) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135801968418983) (lf 138553498501216) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241755165) (lf 16845488142) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 14496661516) (lf 1040507) (lf 1040507))) (node (node (lf 10551816850382935736334) (lf 819750800632234030) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 1144046255204073502) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1107975678689460260) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 9076734915458884042774) (lf 3178789) (lf 3178789))) (node (node (lf 3825541159) (lf 139648916504660) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874309) (lf 7527136372163099492404) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016382146554406048989228) (lf 16846094406) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375457) (lf 127557845188678) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764852231) (lf 1597524) (lf 4764852231) (lf 4764852231)) (node (lf 1369155862459154472) (lf 109963242962996) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 12544308434414017740820) (lf 1130484879725854732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443662517) (lf 747672309632122888) (lf 16443662517) (lf 16443662517))) (node (node (lf 5704687637) (lf 123156241842206) (lf 5704687637) (lf 5704687637)) (node (lf 35737953542185) (lf 8855220867485170778140) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843423) (lf 1044920335634071572) (lf 1843423) (lf 1843423)) (node (lf 2089087) (lf 82473304375316) (lf 2089087) (lf 2089087))) (node (node (lf 1351843) (lf 918833290969448500) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 7379562412976084877352) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 1130533259983028262) (lf 7047274535) (lf 7047274535)) (node (lf 3391797) (lf 7231952430489609371686) (lf 3391797) (lf 3391797))) (node (node (lf 101716168335525) (lf 10469228572) (lf 101716168335525) (lf 101716168335525)) (node (lf 972891882211803272) (lf 7527172407557188288576) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9298240007368016167084) (lf 1044949473161969744) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195245) (lf 129757942218856) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 13422362654) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 963882476215369804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194287) (lf 1062977065811017832) (lf 16175194287) (lf 16175194287))) (node (node (lf 109962438189190) (lf 878296495806578716) (lf 109962438189190) (lf 109962438189190)) (node (lf 101716973740197) (lf 117660629778496) (lf 101716973740197) (lf 101716973740197)) (node (lf 761939) (lf 1130534357749841932) (lf 761939) (lf 761939)) (node (lf 16577781975) (lf 9127378952) (lf 16577781975) (lf 16577781975))) (node (node (lf 117657878806662) (lf 92369916166184) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178124558540946620442) (lf 918828887084204062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 876647) (lf 85222218055702) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 936830091722801172) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855906) (lf 105558753960000) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 7379508371979579588652) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 1071957876786708536) (lf 16175145191) (lf 16175145191)) (node (lf 3293511) (lf 8560226100085774745656) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 548894) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 123156577386536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528078) (lf 747682759421771784) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722695761) (lf 1130537662861443182) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112710479093893) (lf 963856087936163868) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508531) (lf 138552156323916) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056395) (lf 137998239318030) (lf 2056395) (lf 2056395)) (node (lf 16443580633) (lf 82472767504396) (lf 16443580633) (lf 16443580633))) (node (node (lf 1269907) (lf 918828892922937388) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 918844280247222302) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 828752501791981604) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 972878684648570902) (lf 3424537) (lf 3424537))) (node (node (lf 127005875364007) (lf 112161125466188) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 9298077842039919706156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040960235) (lf 1130533261996294212) (lf 16040960235) (lf 16040960235)) (node (lf 3539285) (lf 114362363281476) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221601413) (lf 12886237248) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664227982) (lf 98967723868206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353737) (lf 1130533257969762312) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577896691) (lf 6124994647185017716744) (lf 16577896691) (lf 16577896691))) (node (node (lf 95667109314694) (lf 100066497314846) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 139654889193596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 1130493676355878932) (lf 15101304989) (lf 15101304989)) (node (lf 2056427) (lf 107761669537806) (lf 2056427) (lf 2056427))) (node (node (lf 15101075613) (lf 918841538044854318) (lf 15101075613) (lf 15101075613)) (node (lf 12685058221) (lf 7379472340983537303592) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 1130504672680280102) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 972868789983297572) (lf 3309861) (lf 3309861))) (node (node (lf 57728185999399) (lf 1135024762163740739) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101532526851584983048) (lf 8855337974269622157364) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 139104127639757) (lf 138004547862598) (lf 139104127639757) (lf 139104127639757)) (node (lf 3514795) (lf 1044953874765250640) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 15033172035) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 123157382692916) (lf 12148170899) (lf 12148170899)) (node (lf 12617996332616565440534) (lf 1130494775330652172) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443547829) (lf 91268592222216) (lf 16443547829) (lf 16443547829))) (node (node (lf 85771907383428) (lf 131954482479134) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115288719541) (lf 7527091322972686172188) (lf 106115288719541) (lf 106115288719541)) (node (lf 2089183) (lf 1071941933398343700) (lf 2089183) (lf 2089183)) (node (lf 115457101795695841518534718) (lf 8707601874500905631764) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 1135006073083625524) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 7896107275837910876200) (lf 8523341855) (lf 8523341855)) (node (lf 7986798663) (lf 1130537658029604902) (lf 7986798663) (lf 7986798663)) (node (lf 3359035) (lf 107763280150566) (lf 3359035) (lf 3359035))) (node (node (lf 128105521160359) (lf 98966515908636) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443753096) (lf 918839882737614912) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9298240007367613317292) (lf 1071971070926241872) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162479)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 15033171998) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 9372081028500401651824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1099005862830047336) (lf 17114718439) (lf 17114718439))) (node (node (lf 5033287691) (lf 810733699330375708) (lf 5033287691) (lf 5033287691)) (node (lf 101716973625493) (lf 139650862661696) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 1130538755796418572) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 8781587002582412951560) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1543675913) (lf 1080971124227833896) (lf 1543675913) (lf 1543675913)) (node (lf 1548443) (lf 1144008871808172062) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 138003206029334) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 114359142055956) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 1135014321366990912) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9297969755648862617644) (lf 1728707) (lf 1728707)) (node (lf 16175145189) (lf 12349300792) (lf 16175145189) (lf 16175145189)) (node (lf 3342667) (lf 127555697705016) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 11544059948) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 95669054717996) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 882790748243132424) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 16846274670) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918820095354028164) (lf 1135014318951071772) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633258007) (lf 16107044948) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321749) (lf 1062934733740933134) (lf 6510321749) (lf 6510321749)) (node (lf 135256306680024) (lf 91268860657676) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10478164998020038606868) (lf 1008900885470511148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 1135017065582231582) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 137999715713060) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 7674728322658879438870) (lf 3473693) (lf 3473693))) (node (node (lf 8486285992611741450374) (lf 1008918479804039244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 9297978763947629002798) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 1130537660042870852) (lf 16040943787) (lf 16040943787)) (node (lf 3490135) (lf 127556503011396) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7231862348606289805445) (lf 13422362691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362461225) (lf 112161863598126) (lf 4362461225) (lf 4362461225)) (node (lf 5704933395) (lf 1130537656016338952) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056519836713138) (lf 8559964864919107715080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 112161125400606) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 6641584557038233780252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 882790749048438804) (lf 1826911) (lf 1826911)) (node (lf 14020088513050138345532) (lf 130851414065166) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15033958556) (lf 1080971124630487086) (lf 15033958556) (lf 15033958556)) (node (lf 16980091053) (lf 6715398561528040243240) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 137999849930790) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 8560118002699601379364) (lf 3227943) (lf 3227943))) (node (node (lf 7046766629) (lf 1135030259721961539) (lf 7046766629) (lf 7046766629)) (node (lf 128107668906181) (lf 8855355988668131672116) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057823917) (lf 138005084799046) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260771) (lf 127557308317776) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208351879) (lf 16107724912) (lf 11208351879) (lf 11208351879)) (node (lf 16308920467) (lf 105565330604086) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568621101266) (lf 1130511268005314572) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69826975260759) (lf 972878683709046792) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 98966516703364) (lf 139646432993310) (lf 98966516703364) (lf 98966516703364)) (node (lf 12953526455) (lf 900805693018800156) (lf 12953526455) (lf 12953526455)) (node (lf 193520556818524) (lf 1130538756333289492) (lf 193520556818524) (lf 193520556818524)) (node (lf 1148555359906676926) (lf 9002758786880050085908) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88255274378863047984037892) (lf 900827140072210486) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 9371846801737359360040) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 16845684774) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 14496874534) (lf 3375425) (lf 3375425))) (node (node (lf 128104447385737) (lf 112160655638556) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 1080969471202066496) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 1130538760359821392) (lf 69826438324271) (lf 69826438324271)) (lf 3277173)))) (node (node (node (node (lf 1597575) (lf 1597475) (lf 1597575) (lf 1597575)) (node (lf 7315234853) (lf 94569274638376) (lf 7315234853) (lf 7315234853)) (node (lf 16040730767) (lf 1130480481410842632) (lf 16040730767) (lf 16040730767)) (node (lf 9372026984762366017710) (lf 15570526312) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1155085) (lf 878301993364799516) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 123158724870216) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 738675560569667598) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 14496628744) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1261038683465875464) (lf 1144021519011135528) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564827) (lf 819754091852234782) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 1130533258909286422) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 6789140491931134230550) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120682653817520134) (lf 918844288233209928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 7379562415175108132908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175145161) (lf 138001863196740) (lf 16175145161) (lf 16175145161)) (node (lf 3539277) (lf 1062957271447289924) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630683653) (lf 11677491246) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 109962706092076) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206733) (lf 137997836664840) (lf 15101206733) (lf 15101206733)) (node (lf 1085498367919587536) (lf 16510050422) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 918828892453707908) (lf 92369915805726) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101717107957927) (lf 131955757547606) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820749) (lf 1098963530759962638) (lf 6241820749) (lf 6241820749)) (node (lf 135255501242552) (lf 972891878117212172) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14832345229) (lf 1135014320024813612) (lf 14832345229) (lf 14832345229)) (node (lf 8389107765) (lf 131948912214046) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 1062939682415673380) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 1044917583901933590) (lf 3408159) (lf 3408159))) (node (node (lf 2751782949) (lf 1144026468625399884) (lf 2751782949) (lf 2751782949)) (node (lf 40136939708425) (lf 9372080992216517935150) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 114359611818054) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440987) (lf 1062963868517138502) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617319431) (lf 13690830915) (lf 2617319431) (lf 2617319431)) (node (lf 7583670313) (lf 131953073193006) (lf 7583670313) (lf 7583670313)) (node (lf 64327135043605) (lf 698136016963354636) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 8560027915313891016712) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946329107) (lf 5637693470) (lf 1946329107) (lf 1946329107)) (node (lf 3825655861) (lf 8855193845887406506012) (lf 3825655861) (lf 3825655861)) (node (lf 8523604055) (lf 936833944576983060) (lf 8523604055) (lf 8523604055)) (node (lf 1139548161054703804) (lf 675621312663830548) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 303139) (lf 819754099167117364) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 810740297540993064) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 138003206160422) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 114360215797796) (lf 3457325) (lf 3457325))) (node (node (lf 3825541129) (lf 1144046259834699888) (lf 3825541129) (lf 3825541129)) (node (lf 119311039013001) (lf 9372080995515052818484) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104127590605) (lf 1007686) (lf 139104127590605) (lf 139104127590605)) (node (lf 3228009) (lf 15571026024) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4899282953) (lf 17046986878) (lf 4899282953) (lf 4899282953)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568621101206) (lf 1130517865075179532) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 69826975031351) (lf 972885280778911752) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838725143) (lf 878297596123529256) (lf 5838725143) (lf 5838725143)) (node (lf 12416622761) (lf 1134992876326518812) (lf 12416622761) (lf 12416622761)) (node (lf 15101321433) (lf 16845537300) (lf 15101321433) (lf 15101321433)) (node (lf 3195139) (lf 8707691946493453205524) (lf 3195139) (lf 3195139))) (node (node (lf 95119098552453) (lf 963870386754863158) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575929) (lf 9371864816135868874792) (lf 4362575929) (lf 4362575929)) (node (lf 1108016365787996326) (lf 138001057890360) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3547567) (lf 7674728341350577111096) (lf 3547567) (lf 3547567))) (node (node (lf 1044928033423917192) (lf 138548935098396) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 1080973869248577608) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735787) (lf 138004280311912) (lf 140203907735787) (lf 140203907735787)) (lf 3277175))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 12080021534) (lf 3154485291) (lf 3154485291)) (node (lf 130306960662733) (lf 9298239987019668127816) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507192058031) (lf 138005219836022) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 109960357789828) (lf 107212852936732) (lf 109960357789828) (lf 109960357789828)) (node (lf 93089501971846011145191444) (lf 109964048269376) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272265) (lf 1062934733606715404) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 118756383178760) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782145171) (lf 900827139132686376) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 1080956277062172702) (lf 516147) (lf 516147)) (node (lf 1013431976714764496) (lf 1130504671606538262) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3416479) (lf 8560172037099036901396) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 1144014369366499382) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 9372026945722454507560) (lf 1597507) (lf 1597507)) (node (lf 13282128667113555558440) (lf 1130531062167699512) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342661) (lf 936849882932101176) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 10469531676) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 112161460944936) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855844003982) (lf 1130485978969063432) (lf 130855844003982) (lf 130855844003982)) (node (lf 62129856913489) (lf 1130537662727225452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887797121270128132100) (lf 89620667334684) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 117661435084876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 882790748645785614) (lf 1728715) (lf 1728715)) (node (lf 16577798361) (lf 7231790286609372577804) (lf 16577798361) (lf 16577798361))) (node (node (lf 237595) (lf 819749701120606252) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 1080963973643681822) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 10066550806) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 7231952421693516349462) (lf 3244303) (lf 3244303))) (node (node (lf 127005875314855) (lf 1135017070347386952) (lf 127005875314855) (lf 127005875314855)) (node (lf 918844288368394372) (lf 7896125292435443646508) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449976939) (lf 1044942876092203076) (lf 7449976939) (lf 7449976939)) (node (lf 3391829) (lf 8707800059272789360708) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221568645) (lf 12215148598) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260774) (lf 131952938975276) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085556937) (lf 1044920334828765192) (lf 123709085556937) (lf 123709085556937)) (node (lf 132506990739664) (lf 7674512142180183867400) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1215997190170861574) (lf 107214061027358) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 135802505322663) (lf 139653010145376) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369885) (lf 698140415546802196) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 129751768203276) (lf 2072827) (lf 2072827))) (node (node (lf 10551960965571011592206) (lf 878301994572759086) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 1144052852273938462) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 11007123492) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 114359276273686) (lf 3195173) (lf 3195173))) (node (node (lf 2751782921) (lf 139646433132611) (lf 2751782921) (lf 2751782921)) (node (lf 44535120437257) (lf 8855301945472603127860) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091627) (lf 127553751547974) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408225) (lf 1769542) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617434119) (lf 14362001475) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 112162266251316) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509764628) (lf 698140415009931276) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104664576181) (lf 7674593206973476683784) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801187861) (lf 123151745310750) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 7379508363183486566428) (lf 4362543157) (lf 4362543157)) (node (lf 17114603743) (lf 1130531059751780372) (lf 17114603743) (lf 17114603743)) (node (lf 69826975227999) (lf 6789140490831622602772) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1368227) (lf 98966985932852) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 8855301938875533361192) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 1071947981182058534) (lf 7986864231) (lf 7986864231)) (node (lf 3424565) (lf 7674674288259443916838) (lf 3424565) (lf 3424565))) (node (node (lf 92919941079177) (lf 92369446043676) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249731208) (lf 900825484228100160) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8855504637150434525356) (lf 1130531063778312272) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3244397) (lf 135255768875116) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 13690830878) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 1135019264605585484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718443) (lf 1130533264412213352) (lf 17114718443) (lf 17114718443))) (node (node (lf 109962438189188) (lf 783715955829489692) (lf 109962438189188) (lf 109962438189188)) (node (lf 134702591025331) (lf 123158187999296) (lf 134702591025331) (lf 134702591025331)) (node (lf 778323) (lf 1098963530625744908) (lf 778323) (lf 778323)) (node (lf 16577781943) (lf 972891877848776712) (lf 16577781943) (lf 16577781943))) (node (node (lf 117659959222418) (lf 107213658685480) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564861) (lf 94563637493790) (lf 1564861) (lf 1564861)) (node (lf 843811) (lf 137998776188950) (lf 843811) (lf 843811)) (node (lf 3383707) (lf 1044916484390305812) (lf 3383707) (lf 3383707))) (node (node (lf 8412490009117514285188) (lf 963875879145463872) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 7527082324569524437036) (lf 680003) (lf 680003)) (node (lf 132506789404873) (lf 1098979474550980664) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342663) (lf 8707800052675719594040) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 1597470) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763674252) (lf 131952670539816) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712209) (lf 1130494775062216712) (lf 1712209) (lf 1712209)) (node (lf 7584194665) (lf 1108016360619688046) (lf 7584194665) (lf 7584194665))) (node (node (lf 112711552835717) (lf 1008892084880957468) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 139651667968076) (lf 31339772698647) (lf 31339772698647)) (node (lf 1663131) (lf 936833944174329870) (lf 1663131) (lf 1663131)) (node (lf 16443580601) (lf 6789140486433576091660) (lf 16443580601) (lf 16443580601))) (node (node (lf 1269899) (lf 918841537910636588) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 109956800512030) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 882795697320525860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 8707691947592964833302) (lf 3375389) (lf 3375389))) (node (node (lf 127005875298439) (lf 112163272949836) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736550504451858498) (lf 1080958476085788716) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726091) (lf 1071964473856475204) (lf 15906726091) (lf 15906726091)) (node (lf 3359063) (lf 1044953873959944260) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 12885450816) (lf 11074183301) (lf 11074183301)) (node (lf 3154485289) (lf 100067235512366) (lf 3154485289) (lf 3154485289)) (node (lf 1080987069898653896) (lf 1071941932593037320) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16443662547) (lf 675614715594063880) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 100060054863902) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 918820090991067164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353229) (lf 747682760227078164) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 9530032142) (lf 2072701) (lf 2072701))) (node (node (lf 1573020) (lf 95668451049518) (lf 1573020) (lf 1573020)) (node (lf 12685058205) (lf 7527046293573482151976) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 882796796832153638) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 8560036937906308562980) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241161) (lf 1135024766928781398) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013061) (lf 9371846808334429126708) (lf 119311039013061) (lf 119311039013061)) (node (lf 139104127639725) (lf 130852286480454) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539297) (lf 1062968273274765392) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134560903) (lf 15033983072) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 131953475846196) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672278) (lf 828747552983023628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461493) (lf 7231952413996934955016) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 98966516703378) (lf 138549404860446) (lf 98966516703378) (lf 98966516703378)) (node (lf 101717107974313) (lf 7379562406379015110684) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843297) (lf 1130534358286712852) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678942) (lf 90169885884436) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 29140078370853) (lf 1135006070465912884) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 8265042157312772997160) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 1107976778201088038) (lf 7986798631) (lf 7986798631)) (node (lf 3391803) (lf 11140644902) (lf 3391803) (lf 3391803))) (node (node (lf 128104447402121) (lf 100066027552796) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328511995280900106) (lf 7896125303430559924288) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1957999) (lf 1130534362313244752) (lf 1957999) (lf 1957999)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 3020251173) (lf 16107044894) (lf 3020251173) (lf 3020251173)) (node (lf 8707854109071898083468) (lf 85221278965768) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 1130537662458789992) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9597722763) (lf 878300893853155356) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 112163608428616) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 10403020812) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 9076734907762302648328) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3825393685) (lf 1134999476013858856) (lf 3825393685) (lf 3825393685)) (node (lf 2056381) (lf 819750793317302302) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 1044920335768289302) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 14496727060) (lf 3293449) (lf 3293449))) (node (node (lf 30239724216359) (lf 1144019866924638272) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 9371756731943835041836) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 16845832248) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375437) (lf 129754720993336) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483134469) (lf 11543273516) (lf 2483134469) (lf 2483134469)) (node (lf 3154436111) (lf 98967589650476) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192777) (lf 1130511267736879112) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 1130538762775740532) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 918828891447050372) (lf 1144003926019784732) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633159703) (lf 16912449620) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 1130533258372415502) (lf 6510321741) (lf 6510321741)) (node (lf 135256306679992) (lf 972878683977482252) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10478164998020038606860) (lf 1080958479508570156) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 963882476215304222) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 118758262923300) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 8560172038198548529174) (lf 3490077) (lf 3490077))) (node (node (lf 8486322021408760414342) (lf 1080976073842098252) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 9371846805035894243374) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 1130538759554515012) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539287) (lf 129755526299716) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1105927) (lf 13423370312) (lf 1105927) (lf 1105927)) (node (lf 7583686697) (lf 11677630510) (lf 7583686697) (lf 7583686697)) (node (lf 16309215443) (lf 1130538755527983112) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 6125057697579801018376) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 112155286855710) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 7379454319987958022172) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 1130511268542185492) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 6124994653782087483412) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1835200) (lf 1135002774548742190) (lf 1835200) (lf 1835200)) (node (lf 16980091037) (lf 7379481348182792060968) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 936839992360697894) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 101166076067876) (lf 3309863) (lf 3309863))) (node (node (lf 31338833158153) (lf 1144037461594194016) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 9298077846437966217268) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091597) (lf 135250333057094) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309923) (lf 8781713142954398154832) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 109963377180726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917878962176150) (lf 85221546967052) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69826975260727) (lf 8560117987306438590472) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1237015) (lf 139651063988254) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 8855337961075482624028) (lf 12416639145) (lf 12416639145)) (node (lf 1585320401457348688) (lf 9932333076) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 7231952420594004721684) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 918834390481076278) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 918826688598081576) (lf 17114325175) (lf 17114325175)) (node (lf 16577847527) (lf 882806692436803640) (lf 16577847527) (lf 16577847527)) (node (lf 3408193) (lf 129753513033766) (lf 3408193) (lf 3408193))) (node (node (lf 128105521160329) (lf 10469670940) (lf 128105521160329) (lf 128105521160329)) (node (lf 42336231399437) (lf 9298239982621621616704) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291503) (lf 13959913552) (lf 69826438291503) (lf 69826438291503)) (lf 3309941)))) (node (node (node (node (lf 1204363) (lf 107214463729699) (lf 1204363) (lf 1204363)) (node (lf 7315234829) (lf 95668786282536) (lf 7315234829) (lf 7315234829)) (node (lf 16040681615) (lf 698136016694919176) (lf 16040681615) (lf 16040681615)) (node (lf 1974385) (lf 16846225512) (lf 1974385) (lf 1974385))) (node (node (lf 24740957888523) (lf 864780749122306076) (lf 24740957888523) (lf 24740957888523)) (node (lf 6936804533563976614036) (lf 131954818023496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827027) (lf 747682759824424974) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 127552476479496) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 153933104447496) (lf 783720904101576748) (lf 153933104447496) (lf 153933104447496)) (node (lf 2056383) (lf 918833285130780702) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 1071941933532561430) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 90170020102166) (lf 3244301) (lf 3244301))) (node (node (lf 100617059377319) (lf 109964249694280) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 8855301941074556616748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145129) (lf 936856485035114564) (lf 16175145129) (lf 16175145129)) (node (lf 3178833) (lf 1107993268392083524) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 13087653934) (lf 4630814725) (lf 4630814725)) (node (lf 61026049777679) (lf 112161729380396) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 936833943771676680) (lf 16174948557) (lf 16174948557)) (node (lf 132507124990184) (lf 16846340214) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1171471) (lf 107213658325022) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 138552827412566) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 1130537656418992142) (lf 8389369941) (lf 8389369941)) (node (lf 134155989614776) (lf 8707800028486463782924) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 14832607389) (lf 1144008874291871788) (lf 14832607389) (lf 14832607389)) (node (lf 4094009373) (lf 138546787287070) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 1130533259848810532) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 10066903062) (lf 3440927) (lf 3440927))) (node (node (lf 31338833174565) (lf 117653516222531) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 7379517383576880857140) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930605) (lf 138002668585030) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473755) (lf 1071971067906097222) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4764803079) (lf 13691805772) (lf 4764803079) (lf 4764803079)) (node (lf 7583834157) (lf 138550143057966) (lf 7583834157) (lf 7583834157)) (node (lf 12544308438262509879364) (lf 1130481581190922252) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724936101522781798452) (lf 90169080578056) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46731190509587) (lf 117658683621406) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558569) (lf 6641602571436743295004) (lf 35737953558569) (lf 35737953558569)) (node (lf 6376054815) (lf 1130517865612050452) (lf 6376054815) (lf 6376054815)) (node (lf 1139548161054572732) (lf 7674521155976508391444) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 319523) (lf 864790095440904244) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 8855247895680004816936) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 1044926383417786406) (lf 7449944167) (lf 7449944167)) (node (lf 3178801) (lf 14496858148) (lf 3178801) (lf 3178801))) (node (node (lf 7046897705) (lf 1144052854756982908) (lf 7046897705) (lf 7046897705)) (node (lf 128107132035209) (lf 7379562420672666271798) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590573) (lf 2056262) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309929) (lf 15839461484) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740205152082650513412) (lf 17046683715) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325255864357) (lf 123157516910646) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951382) (lf 118757658820620) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13798700558169410289718) (lf 8707745983091911983112) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5838921751) (lf 810740302842593320) (lf 5838921751) (lf 5838921751)) (node (lf 12953526441) (lf 9298239962830412316700) (lf 12953526441) (lf 12953526441)) (node (lf 15101321425) (lf 738675561106538518) (lf 15101321425) (lf 15101321425)) (node (lf 3219847) (lf 101165002326036) (lf 3219847) (lf 3219847))) (node (node (lf 125905692598437) (lf 1008906383028650038) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 1080956277062533160) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 1130517868027969592) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 972885284000137272) (lf 3178821) (lf 3178821))) (node (node (lf 8560118005452542083208) (lf 139648446742556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551661581) (lf 1144024264971288648) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 129756868862060) (lf 16175194347) (lf 16175194347)) (lf 3449251))))) (node (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 90068884478223274941366282) (lf 12214255646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 9372026963314640552008) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114734831) (lf 1769627) (lf 17114734831) (lf 17114734831))) (node (node (lf 900812293645844612) (lf 756694358065217564) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93091568025198314593337380) (lf 112163071557696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866687688) (lf 1130533258238197772) (lf 123159866687688) (lf 123159866687688)) (node (lf 17114783959) (lf 1062924286098456584) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782145159) (lf 918826688060915747) (lf 118209782145159) (lf 118209782145159)) (node (lf 1007679) (lf 1144006672784883742) (lf 1007679) (lf 1007679)) (node (lf 843877) (lf 882790749182656534) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 9076680871163843870740) (lf 3449251) (lf 3449251))) (node (node (lf 125906229436549) (lf 900827140743299136) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 6641611587432091074604) (lf 565315) (lf 565315)) (node (lf 13282160193960348811304) (lf 1062950677531951160) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3162439) (lf 1044936275599605816) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 13087506460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 11274977320) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1071978771065159822) (lf 738675560167014408) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584211049) (lf 16846258284) (lf 7584211049) (lf 7584211049))) (node (node (lf 95118293049483) (lf 85767544659996) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 123158993305676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 1130511268139532302) (lf 2056403) (lf 2056403)) (node (lf 16577798329) (lf 972858892767887372) (lf 16577798329) (lf 16577798329))) (node (node (lf 253979) (lf 900827139401121836) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 1135007169977434142) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 16845553686) (lf 1925283) (lf 1925283)) (node (lf 3326223) (lf 828744799506333718) (lf 3326223) (lf 3326223))) (node (node (lf 127004935774343) (lf 1144024269602144328) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412634141899923931268) (lf 8265060173910305767468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742795) (lf 1130531062973005892) (lf 7315742795) (lf 7315742795)) (node (lf 3424597) (lf 8781587035567761784900) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000375941) (lf 12214362166) (lf 10000375941) (lf 10000375941)) (node (lf 1071952929991475342) (lf 138550008840236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132505178579145) (lf 1130531058946473992) (lf 132505178579145) (lf 132505178579145)) (node (lf 1990771) (lf 972858892499451912) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 98966985670686) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 138554572243056) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 1130485979774369812) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 134149814779916) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613777399830) (lf 900827139535339566) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559197) (lf 6420241649148895789096) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 16845668388) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 14496743446) (lf 3227941) (lf 3227941))) (node (node (lf 7046766631) (lf 1008923977362178134) (lf 7046766631) (lf 7046766631)) (node (lf 57729259970569) (lf 7527172400960118521908) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057873101) (lf 138004279394374) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440993) (lf 15570108486) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764917767) (lf 14362894422) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 12080283700) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 738675560435449868) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 972868788104249352) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339626117) (lf 131948911812638) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639465) (lf 7527082315773431414812) (lf 3825639465) (lf 3825639465)) (node (lf 1827031) (lf 1062934734143586324) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902398014) (lf 7231862348601457147924) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1400995) (lf 107214463991860) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 7527172394363048755240) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 1130534359494672422) (lf 7449927751) (lf 7449927751)) (node (lf 3359031) (lf 8560118003799113007142) (lf 3359031) (lf 3359031))) (node (node (lf 128104447402149) (lf 94568469331996) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296242312) (lf 8855337980866691924032) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9298240007368015970476) (lf 1062963871671484496) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 688158) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 1135039055815114836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485231) (lf 1071984265065775208) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1006739467) (lf 878297595318222876) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 131954281152576) (lf 99517816152213) (lf 99517816152213)) (node (lf 778315) (lf 1130537656284774412) (lf 778315) (lf 778315)) (node (lf 16577650871) (lf 8560226073697495678984) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 1008898686447255592) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548467) (lf 1080958476085461022) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 1130517865746268182) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 9932685332) (lf 3178761) (lf 3178761))) (node (node (lf 8412526037914533249156) (lf 1080971125838446656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 810742496564248620) (lf 1614019) (lf 1614019)) (node (lf 15638257865) (lf 1130537659237564472) (lf 15638257865) (lf 15638257865)) (node (lf 3457353) (lf 114361557975096) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 11275624488) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763625100) (lf 138549740404776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395977) (lf 828747552714588168) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194641) (lf 1130538762373087342) (lf 7584194641) (lf 7584194641))) (node (node (lf 112711552966797) (lf 1080953531236483100) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508519) (lf 14362001492) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956932425629850) (lf 1044920335231418382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16443449529) (lf 8707601870102859120652) (lf 16443449529) (lf 16443449529))) (node (node (lf 1286173) (lf 94568939421740) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 963880277192015902) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 1130511269615927332) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 101165136543766) (lf 3391773) (lf 3391773))) (node (node (lf 6715398561535624495238) (lf 963882483530252364) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736542807803314182) (lf 7379517380278345973806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726059) (lf 1130534361507938372) (lf 15906726059) (lf 15906726059)) (node (lf 3408215) (lf 1062968272469459012) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221666949) (lf 13087801408) (lf 13221666949) (lf 13221666949)) (node (lf 4362461229) (lf 105564793733166) (lf 4362461229) (lf 4362461229)) (node (lf 1728595) (lf 1130534357481406472) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 7674521149379438624776) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 107215269134366) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1080949679992324124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 1130494775867523092) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050675347516) (lf 114358739402766) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1835164) (lf 963877534318641198) (lf 1835164) (lf 1835164)) (node (lf 16980091061) (lf 8855211866882985787432) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 1130511269750145062) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 91270471270436) (lf 3162407) (lf 3162407))) (node (node (lf 3825541157) (lf 1144031961552699459) (lf 3825541157) (lf 3825541157)) (node (lf 128107132035269) (lf 918833285667848244) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091621) (lf 138004682096710) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162467) (lf 14497218640) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 138550545711156) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 1130504670935449612) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980596) (lf 828737102924939272) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966046916740) (lf 138551552344094) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416639157) (lf 7527136358968959959068) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457348688) (lf 1098963531162615828) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555360443678910) (lf 6789149498030877360148) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88253503491431971867082756) (lf 1144013272338382900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 8855337967672552390696) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 1130538757541249062) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 8707800042780114944038) (lf 3506491) (lf 3506491))) (node (node (lf 101716168319113) (lf 105563585773596) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679563) (lf 8855355995265201438784) (lf 1679563) (lf 1679563)) (node (lf 69826572574827) (lf 1098992668690514000) (lf 69826572574827) (lf 69826572574827)) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 7315234859) (lf 16912449566) (lf 7315234859) (lf 7315234859)) (node (lf 14027415695) (lf 2056219) (lf 14027415695) (lf 14027415695)) (node (lf 16040911023) (lf 1108013062084804712) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 819744752848519196) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 13422461000) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810635) (lf 16845471756) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 114358336749576) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3825393673) (lf 1135014319756378152) (lf 3825393673) (lf 3825393673)) (node (lf 1564851) (lf 900815587817930782) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 1130531059885998102) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 9076897043945958047764) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952419553314) (lf 1144021520621748288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 46734412161093) (lf 7084369473998944649260) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241481) (lf 107756837699611) (lf 15638241481) (lf 15638241481)) (node (lf 3457357) (lf 936856480001867844) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 13087637548) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 100067101294636) (lf 7449468967) (lf 7449468967)) (node (lf 1513271052884082760) (lf 74771488530440) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507192074449) (lf 16375832692) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 918828892453707914) (lf 1144000075715338268) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93694038668630720082395158) (lf 17046683732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389402717) (lf 1071941932995690510) (lf 8389402717) (lf 8389402717)) (node (lf 135256306548920) (lf 972885281047347212) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 85837127663780156267462668) (lf 1080971124496269356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 1080976068271767582) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 1044925283906158628) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 107762206408726) (lf 3522845) (lf 3522845))) (node (node (lf 8486322024707295297670) (lf 1135019269370642508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 1135002771931168814) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 13154607172) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 118761215098950) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006706695) (lf 13690830883) (lf 1006706695) (lf 1006706695)) (node (lf 7583834159) (lf 117659421818926) (lf 7583834159) (lf 7583834159)) (node (lf 14430134419) (lf 10402988040) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300565) (lf 6789140484234552836104) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14161207443) (lf 112163272884254) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 7527028272577902870556) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523620447) (lf 85222083837972) (lf 8523620447) (lf 8523620447)) (node (lf 139104664527069) (lf 6789077440436839301140) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15033958556) (lf 1135002771931029550) (lf 15033958556) (lf 15033958556)) (node (lf 1564735) (lf 7379508369780556333096) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 1130517866820010022) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 972885282657959972) (lf 3326247) (lf 3326247))) (node (node (lf 57728185999397) (lf 1135039060579942512) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 1080962874132299828) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091565) (lf 138005219033158) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178857) (lf 129756331606096) (lf 3178857) (lf 3178857)))) (node (node (node (lf 747680011046158471) (lf 16912449603) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1482805) (lf 112162400469046) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 137998105100300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975162455) (lf 101164197019656) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 2080563207) (lf 774711505823563816) (lf 2080563207) (lf 2080563207)) (node (lf 106115288703145) (lf 918820091528314908) (lf 106115288703145) (lf 106115288703145)) (node (lf 193520556818512) (lf 10403086356) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162371) (lf 7674674278363839266836) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044026257412) (lf 100066497560630) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 8855355982071061905448) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 1130511270958104632) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 130853024677926) (lf 3506497) (lf 3506497))) (node (node (lf 828755251310133384) (lf 117658213859356) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162629) (lf 918844280784126024) (lf 59928820162629) (lf 59928820162629)) (node (lf 110621361578709332567834670) (lf 16846028880) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3211639)))) (node (node (node (node (lf 1335435) (lf 100066497421366) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 98967321215016) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845455) (lf 1130481580922486792) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946281) (lf 1071986464089030764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42333143932939) (lf 878307490923020316) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002857885867424759972) (lf 138551887888456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827019) (lf 1130494775464869902) (lf 1827019) (lf 1827019)) (node (lf 16577896681) (lf 129751499767816) (lf 16577896681) (lf 16577896681))) (node (node (lf 153935386165268) (lf 878297596391964716) (lf 153935386165268) (lf 153935386165268)) (node (lf 1466539) (lf 1135006070465789982) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 1130534358420930582) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 6789149499130388987926) (lf 3293453) (lf 3293453))) (node (node (lf 96218610196615) (lf 963880284506996808) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943859833552900) (lf 7527172396562072010796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789159081) (lf 1130517868833275972) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211601) (lf 13153910852) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 11543412780) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206729) (lf 1130517864806744072) (lf 15101206729) (lf 15101206729)) (node (lf 1085498367919587536) (lf 7674476113383164837896) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9961448981879698046982) (lf 94568939094046) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802102669479) (lf 139652339056726) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 1130538755930636302) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 114358605185036) (lf 2056315) (lf 2056315))) (node (node (lf 103914386137229) (lf 1144021519279570988) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107757) (lf 139646433132574) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 1071946881670430756) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 8560226081394077073430) (lf 3490079) (lf 3490079))) (node (node (lf 22542605918217) (lf 123158389325908) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 7527091336166825705524) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722466349) (lf 14496088091) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539291) (lf 1107999865461932102) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1543626759) (lf 1335380) (lf 1543626759) (lf 1543626759)) (node (lf 7583834153) (lf 139649654702126) (lf 7583834153) (lf 7583834153)) (node (lf 12544200348022960848916) (lf 698139315498287116) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13724904574675183108148) (lf 6789149491433807593480) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3557007381) (lf 117653516083230) (lf 3557007381) (lf 3557007381)) (node (lf 4362543159) (lf 7527046286976412385308) (lf 4362543159) (lf 4362543159)) (node (lf 8523603999) (lf 118757658886164) (lf 8523603999) (lf 8523603999)) (node (lf 1139548160517701820) (lf 972859992816402452) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 352291) (lf 900818892459933748) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 7379517376979811090472) (lf 8523358271) (lf 8523358271)) (node (lf 7986815079) (lf 1130531060959739942) (lf 7986815079) (lf 7986815079)) (node (lf 3211569) (lf 127554355527716) (lf 3211569) (lf 3211569))) (node (node (lf 7046766601) (lf 1144052852273938499) (lf 7046766601) (lf 7046766601)) (node (lf 128107668906121) (lf 7896125297933001785398) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127393965) (lf 118761215713360) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342697) (lf 15973679214) (lf 3342697) (lf 3342697)))) (node (node (node (lf 110512261111943) (lf 17047249022) (lf 110512261111943) (lf 110512261111943)) (node (lf 64325255864341) (lf 131953610063926) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622509769) (lf 138003205947404) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783987) (lf 9076680864566774104072) (lf 17114783987) (lf 17114783987))) (node (node (lf 47830836371475) (lf 819747494782369827) (lf 47830836371475) (lf 47830836371475)) (node (lf 864792845495992488) (lf 774711497837576222) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101305049) (lf 747682760361295894) (lf 15101305049) (lf 15101305049)) (node (lf 3227907) (lf 882786895523250196) (lf 3227907) (lf 3227907))) (node (node (lf 99517145063557) (lf 1135007172595253302) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575609) (lf 1134999473396285480) (lf 12953575609) (lf 12953575609)) (node (lf 13282160193960349040712) (lf 118759605100600) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195205) (lf 8560172056890246201400) (lf 3195205) (lf 3195205))) (node (node (lf 1044936279962468488) (lf 11274616862) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939109294114947140) (lf 8855401035659521736776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192090799) (lf 138004548747372) (lf 132507192090799) (lf 132507192090799)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p30379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44828b4c4e30a09459e2a285ab0c6617928b2c507075d458e22d8b5aa2c30ab4892515f808202128aec68f059d447e034911f2195456e3478478a2b307d40455157871e0ea28aac0410105454e1d7915181861c943c4514f894a127c239514d807e020a3aec75d0e9d452e01f8084a2930ab40cd513f871e012c89f42c188e20b04086514787de109a865c15d219545162d285c2a287147c2908026a2830e2415a90f9224a444e889878aa27f10241d3511fa23e1d5a89ec567075d44ee09c8047016511ee23d8756a27301741d7464f8cfe14b2162c64f06550b0e16182c506551f4628390b28f0720043e8850e836b05940da47018e021e0a891c549224544de00e80b8a26b057402d90cb8ada432a899c5ab0bc944c615f81b4a25f0e1c018839ca25b119c154810ea2470e3c891512b8ade42ca894c72f0e7542ee107832a8eff42ec3bf5127827e03c2891c04f224544960ae856f033541d62b99074a2470f4c1d45121846a066288fc7710f1a431a88ec1392237011c05d5119a21215fa7fbc00b00363fda88bc00b222b005c07551058016005c88251138f821d52888c49f0815443e291861aa21b14c42c2510b8b0a44261d79107a1421f5a882c13901d5440e11b8198a2031c5c23dc7710f1a0eba23cc479093a11ea87fc64b0aa614b287ec553215143ee1c78ff6a1db0ad487650f98ad611a41d847158f821c52168c06d01110b3e167831705a143de01f90d2a12f056c84b50ed82ba43b287ac15d055e072c0cd90b50b0d43ce3a987258ff21c92878c00f00160422877c00b021543b62b18065033543ae0fa83df01150a9e343868902190a8e153830f054543a609386c309ae0dac3738fef028d439e2738472a07f13ac30386ec82230ddc81f410d8222005c08645eb82c601240c445e787de108a289c5eb0a26179a3adc7f10eb543962b08584a1c7155c0c850e1812a02c286fc37305914376067810aa1b71444289861a8fbf1dc43ef50d98a9e409210fc7ff0f0e0eba0b9c15b006a087c0b950d7819e03ba86ac0950195434e04a80b4836f05942bc81b6a0870dbc8214815857220543b4c7fd0ed143461c785570755433e04a80b2a19b04b409480b2a167017485950cb855e066a864c0190a59431e2b783af87120eba862c38900d20ec23a4c7490fe71fb43f950c384d20caa860c313064a089a85fc1650aee14b285ec7790e1d1d1603e87452177200438847db8fb61d863fc8760a173160c85bc199216b1de43eb475d8ffe1d72859c389075e01f43c387ff0e1d42c61e483bd187542be1048242a15b117440487a78ffa1e9a855c6190196108a854c38f07aa429e02283a8900b056c81881768e0b201438290a58f8a13ca851c33306f90e6e1c3839a875b0e241d650a18ffe1e1a84fc49b095a103284ec15b02e51b3e36086cea13701b4042464d8d92193284cc3870a6a0f0c1cd464d8c9a12ba84bc27b0a6e00e40ba40bb819e03aa05bc0b7001a02ea34dc6c709d21a6c3785095824e0d8c07c8146a127166c2238644a1231b1c33f86f0a11f0cfc2e086d2a11b1f243e587768dbf1b1c1b884e50de215d41a484c90dbe16ac079508b89ca422636383710de5421e23690858e0e1cf2841c4cd0dbd42061f886cb09d6183437983190b6903ce36286dd0dbe192c2a6852c81db03b400780f2811b058c0218555052a07bc0c7408b811a002c045507f80da022a37ec04f07491bee00486fd0df541f627a86e920f7203c3e1472b8ffa1caa37ac3770de941e62a483a2a0ef152c0f385a2a0eb059415e81eb036941ce313855d0b0d08fe29b81728133026411f80caa0e30554265814ca0df09c4195506d84d20b2a835c0cb003a042a834c7ff0fad419e067810e8deb1b1c37a5061871e4182832c38f02c6014401350638a3e1444830c3ab08720ea23fac209044d1fae3ff87ea8e031c043fa505f997232dc257505da0aa1f6282dc55700a20e9a82cc7c10f05415e084801d01954156400874481a303441955053819e1d36026829b01dd1c0e381874ca0a3131c1f7843b081941160bd80268e73411439c504f8bda0922386c7390e1a41363e184f4a09715e40da504982ca06da06ac0d50211411e0678108a08b20443e1504384120922820c7b309e940fe36384eb0c321bca81ec4c7088a103281dc7810e3b1fe438e47e58ff21f9281cc6c50dbd40de400877ea06b1f943fc87808f5b20443d650338e5e1f123d9cff50f891ec63e587b28e0f1c1c3d850318f061f043a5502f868a405a816c7650ffa1cc2815c2fd0b421aea377c6c70ddd40a63bf88010fb1409e12b8a50a04b16ac2f150238eca1ff440450218412091280fc7091015407604d85b7202d406e4078802a033059c0b4832aa02f082411650159ffe2a727fcc6c11ff1404e7fe837ca0231dd4397c8070e5d403e0bc900d8696089a3b1c8070ec5402e1c88393095d4026228846ca00f0a2c801500584d2400e104834b0655400609284c502653ffe12e8a3a9ffb3fd43ba4ffb889e12ba7fcc4c50da13fde2a983a88f9f1d0c3bcc7ff0e9d1c2e38587788df31be43e7850e9feb201c4024ff38ee63fc640887389fdf205c39fc7cb0e7d203e408880e9fdb0c3c1654feb869608a2384c7090e6913e609384d906ba051a27bc4f9091213da7f4c5b5064a12ba7f3c3f10841) (ReplayFast.packedGroup 6 0x464e2a19192a42b159c909c02b2165484613482cca41f46f4387520d8462032a905c04b21e942f603e90bd033148263c583aea40f18c41de8582a40b0e6c8148582a40701bc8a55201806a086484e51ff80ca0ab48c451fd8772019c88551fb8aaa063a82ec03d077205d482e90e4a3f309a41b982cc8fb7098c3ed8586a3ef124c23b51f58a9606328f9d0550fb2160a8f8d1bd0e8547be8df8582a3db010c04251eb8aae063a54cca9901f6282a8f4c3190459479e1ed808aa3cb155c0c644158086020a207c40f092e10528f1c56f00d208dc847517b8a6a45ec8a045898b120fbc2498420a2ef09042bb9048a0d7090483545afa2ee4502111c6610a59025e11185af012d47861b68382a3bf00dc1fc91daa3bb13cc3b687c4a3b710dc3cf879d206e42848b251d98a9e475e20483aaa2a3018c89e823922a147562bc81b2841f083c29651d3894612b4211510b8ac214d48854097812e08428e8d0290afd473e2768154a07714ec0478037043a029481d839aa39b0fdc84c51cb87de102a8e4c4ed029d471e0368082a38b132436c51c39fd245a28e0c54f0755464609781568f0f01943c34625875e18948c851bf8fae46f685090c68f8316ac3e051bb8a6616128a0c037228146e63188586a36f0e0c18782c8a36b14fc1ce47238e46030a8d9ca9901fa29d28d8c2350331002600480c2a35f01142a483a6a17308d485c51ad81f60eca8d5c2ad222546a653a81031531469e0f691a580de021a845d08b1ea6071c7a447258a0e0e6a004c725001116261f7840c8b0f16242838586a3471f5c2bf51a19a6234cc257519387f20e6a8b2d1650735460e2a286330b4545de81490f2a2df43cc29a803b0fb240dc1ce51619fe2051a8a2c061046a158c0cc50f38a6a160a062c061046a066487980c4a227431c8899124a2830fe484c512d8d7a192c35d512180c64342847d08f218d43fe2a783a6a1f3166435286ab0ca614b224ec49d094a108a87ac54922ad4346863856f046a423a85cc0c321e60662847c78d0eae0662845c1dd03863d32835c57703653fa62498fe8a0af138c2f34fe9892e108a408c4b909e5201e2b190f49003158c85c47ff8a6244b23fec56323251fee1e9916e8ff3014486847f180e2415a3f6c07120d51f563658fe888070e3c20147d380ae460a3e5c62322891f2602d91208f830e3c87f47bf80d245023dec38921f11eee0349160847f056c11f477b8d82423a36fc6df211504ce09281328287049c0a14149824e052236ac6c10da905c60ad817082ef056c0bb416f82b605ba0bac15b02e904d60928134826f049409b4131824a04c21ccc38707310e7e1c3839e828f049c0a34145824e05121d8c389076106660ae8198832f05740cb46eb8d861baa373c6c30dcd1b4636086d087670e241d946d38d821b4a374c6c30dd11d063bd87408e6f1dec39b47998f961f223b8c7cb0f311c9e3b887268e2f1dc438b478b8f821e2a38fc7c10e3d1e5e3f887968f1f1fc43c747658ffa1d923b6c8070ed91bfe40386fe8edf20443b7476790221d9a3dcc7ed0ff51e863fc87a0840f2004103471b90021c6a3acc7ff0eb11bde3ff86f68a1f1f5428747b78fa6143a248c7bf09211e4e3dd84908f231ef4248476f8f6e12423b6c7b909210fb63c983ec8eb31e441f6430b8ede0c2a37fc76d0615081e3ac820680131bfc00446f78dee002289ec063227944960349124a1c7058c87141738a7a05ca81fc6c7207d431e03490c6a1071b14841509783ae425a37ec38f0df941e61c79078a0ef15cc83b409980e60262329c6c90ca508460b382108ddb1b1c37646f18d8e1bc2379c6c70de506ce0b281b2836305940d84141825205020c8c1630321063e0b1818e8317058c0c5418d82c606320d7c165035d0e961c783a487570e3c1d545b58d9616d236ec6c50db91b6e36286da8db31b1436c427582d209d222cc39308b106260b181888dc31b143704ff986823fe21d3c38f074d0e8e1c783a2a09701d482550b589d645da83ac07520e91a6e1ba869aa0b70e3c82d440388060e9a853c31f06320b2a117c38f214d066e2b1815d216a066a115c22b062208ba8cfc61f0afd467604780c2a173071c85c519b83d2022a8bac5ab0bc141a60dc80828e9f15843a7906921c944fe2a7913ea00b0dcc80247358e6a0c2c3e5876ea29301bc0f491308eaf1dc43ab512d83ba45d23c3c1cb22911d3e0ae83890e9e1e1c0cd912d0761043e233810ea16f05748398237216d46661f78410a32f01ac04250b982ba08dc31390b8a32b01141ea82d09fcf16ac7f3447b8ac211ea37ac4e90de9464e0e590cb216b42d42c2504b82ca0b1c8255191a20e160a8c7c4a508f946361f78420a2630594898518b8f8a1e9640387a487530e3c1d4439d870e0e728c4c15d033545260ae85632291461e2b09100a30b15841d740c7818e009a881c15d2205460e2b19120a30314d42ae86270b0545fe2b09108a26315e4898517d84460caa8bdd02921c91f7e38b87df0b0545e63ef8716a2ef186437a51758c5a160a1d4c04f075141f626b907ca2e704bc3f1c379029910a640087e2884b109424f8428a2e314fc22d865ea2df011404447218ffe1c828a2c21d0a760ff48a2516d808202223f7c5f90eae1dc43f7516b89d6402a3b5c8110ed60c2a890c15d038a)) (q (ReplayFast.packedGroup 6 0x5940138935106d4b8e48f92dd895a128c21552098472032c62d4935926a4b7464249358432087469d492b925608e411a8d64925712b4251849b0952327411b905e923f04b4065421f86260c9411684ad02560c6c24d812d25c6482410f8243126a4bcc83292f10826247c6348c5b18e231d403090d107720eec64081f31831247e10e892b123d4bce18d8313064a08b4971821f04864824256812b093604b497a821d25e6247c013838f082624ae49583fd1a9a08d465252f598d2316c63382350436247a979c313064a08b4904821d106524d697184ad0256126c09681b925ea087448f825525e24ba497b8027126a18dc20892f2a5ef12b425189370c6e108a978c12b025a4bc297ac1b925e9087e9048313064a08b497184ad0936106c208821f03724bcc97acc690376071c63391f519014bce095812d043a24ac97683fb20ca35540dd8f5a843f106c095812d25e6087449592ed07f60e3c8328d551b76009c7ad856f00d214640b983a70e860ed410f52f3883604ac0968c790c5e4bd4633821b12564bb41c7802725e624d297ac41b025604b40b19065004e4bb44da92f38c16032a978c18d02c6145c01352ef86ba0df2495c12b025a24ac4968026a5db4bb41fd83f718e14bb663c83fd1b394bae97581bb03a230aa975cd29038a309a974d2e903a6071c69452e99a6e06ec6ae520986260c94116812b025a48240138c8502c634ec906c219106548261898325045a4b8c6b08c85095a126c1c784131b52372401b856f00d2482469d82190a8606ec496909d07f21d0c6f387792362106c65952099ac237242b7838f1b5200dc28b818d0372482470581f318920eec8595209837235846e480690ade0e3c6d483b9241201a42b7812d0eaa45140cc920d19654b8e095812d02ca009c1c7851725c632146d48dc9006e4b9469d818d037207940f38c491c160f1c973c56121654b9610c8836a5c74b7c24d84ad071e104c10d892d192a0e3c970c3fd1b6d4b7e28b92df043a20da96fc12b0252319c0c681e303ca31b460c811901d6317a400cc89190a14c41898325045a04ac18d812d18d2091411b891f0436319c8328c7118ea01a41dc8800923f04ac096891f123a009a96ec21b18cd44e60b2812b025a44e40dc81df1832010c0138517031944e6096812b20ca31c42ae816525b6009c28b8c75031a0ee40f2913918314b6e096812b20ca31c4021804d1832317c1e3916f08b632342aa811918da078c96c414581f6051296cc2950315174605081348b8f171c2e8852c8cdb0d5426892bd2072198433645b18d9616c425752d7897249b296ac4d70d86049425c876c85370a6c95c52d3871e0e44205466d8b9e171429646658cca19b429652d18baa104a967c73909ed4b362a9922122ae4b2e0558140893f129424f8476a5930524963c73909e54b164078ff106d64a8c0a485ed017a10aa8c7c4e7231e10aa8a3c67101ea43a27d1c43d228d3a3e7d18e8f07763ee2899c63522654b0e1db83c51cdd4b061e283c31d394afe7d58e8107923eca95ec3550db94aee2288460a52b134494a45238a4619ba95cc55503214ade30c824684971a1c27486f0848f092c18c8246a56b1a1c85a477b896a41043bd52b38baa102a957c609255d429e0ce90a704894ac627292af86ee1bca956c4c920714aae2bc81b0a5530d2481c52a780e606ba946d28d10114a962f892a386d6137c374527581b249d294bc33d24ce196c39b880d252d443e28e910ea5431304369504f817a413a94fc55103154a7634486f0a5371b0c3608c08a53315542a886e0a52f170426086d4a52b0d5481c430989821dea143c309042a0a1a949c65b25014a462ce8200a51f19a436e528d8f4e11822e4c5d30b9214b2945c35f0dcd1ec619d865b0da111b63d8846ca4e70d4c93952898be21ba2943c26905414a162a79156a5070d4c26486dc8ee31dc41ff52818676408c368527f8ed21cf2939c4c924e549f62bb81b0a4f7203c3745279844e15440c7527782f20a7a93ac655054149ce2eb9038a4e30dac3738fef029149be04d85b7045949b606f8132a047408c144526b863e08a2934c67b0dcd09e613c876a844309e411047918f220ffa933c3370976028407281368f631ec440b47718ee2202a932c55503151ca63978728a4c7089c10585e0a4c301340c44f2181ea19c41664e63833a090a725c54b03150196790806500d2019c72540659e42398c0328e4c9e43016402d805d1e41497e2a19200a4bb152c021818ca4b7073c9005259819e419292bc56f033149563a29200a46b48d41955253805e1d1491f52518c62160a927c4e50de1493631b85a2a36b116c8da524b8aae0f34201506b80e641aa924c049031905be13d816ea43f013490f524783ce063a893c047224d491603a82bd0369490e02685550536063a920c553075548fe29b9200a47b01f491dc7150fba161a91cc561078200bc91bc537245548d62d98210a3e714dc2ae862723e64802919c02b00ae01f2918c0cf052603ba917c05b220548b62ab805122ad48ae3ef807ca4530fcc1cd5227852603a2312c55d0c4948962818486a44715241e78402a443013c87d44038096100a3cbc03121651e463cb8790a20715a4881521f83e2152c90ec293031d486613e9218a437150c1cd52198a8205d290bc3bb075d) (ReplayFast.packedGroup 6 0x4c189822d0bf21f841fe8d988fc3087451e45f98bf2369429d87cb07fa0eec323c7e720b20e6a2fcc567071208742d285730bf234ac6ba854b0a761f2c1fe852d0fc224a432386f88bf315cc19084a920ea44c42fc854b0fd314b43edd2d90ca517e625184a908fa34b467e8d4307fa11a45d245f580a217d215fc76103720c9418d8261048a126c25184ad09521f5410f801100260c8415f85f9072a1fbc0e981cf188a30bc2b98549226214b435686528bf30afc60c821d06260c9411684ad0936104c4a58c32857f087c02287610fb60afc3f781d3039e36946ba90eb1b410afe192831b04c2087c0218935093612b4022841300821d84122823100520c4c11682bf1296319a15fc62303720c4c19081d3039e0afc1fe8c8118be31b43568c8d054a116c1418b8e857f14ec2d2812915be170c3f087e70fd21fac82c87030bf20e7c0bb855b0aca03940da8cd1057e33c23edcc4d111e074c0e78e0f1b1643ac7004761864a0984118821f062608b43b087da911f31340218d3e8fb700a43ed8623111e3064022804318e224d4633853b04c6427482a875e911f188c10e82630ebe10a482a87cb02e61fbe3f78051008a309a3f7cc33008634b23edc4ad09363224626821d008a104c4a58dac8ec30c9418d8261048a08c410f80290fb624d43f7853d213a1d1c3b082630c4638c23edc32506360984122821f062608b4256812b093604b48328413009a04b40959065046200a444787db0c46324470f821d04c61d7c21487cb19a6044c08c8d071aea44e615e90f09c3f31c41dd8c749923188c096812b20ca01f4388870f0e2640dc850876104c608746388c5f236a31f464691390d5632023edc231191236b410e83fd169a079c707862d078e1f6a447c12d025641944474b4782120af4491ccd7023235e2447c05d18ea3734311821d04c61d7c21487cb1b311fbe49a8c671a7e188c131875f08521f2c3aecd2d0beb013c6648595825604640898d2b19fa0af40844261843e0c4c192822d0fde24d4447862304c2165461385f512461d7469449238fde09842ca85f5184e0c4c192822d043e223c3118935005204b450d892320922d1c0f58d2b17121c4c3b092df1c3d2e5626c92c8971300a425684a3093612a45c4807d00ba46825c4c1191992013c69683bb1a612d1e0148c27040234dc15e8cfd00b22d1c03e83c7022634b45c3c04f19912d1e2ae85310c4612b4251849b09521c543ee858307824682491c55b0ae634c469b805d0a620f0491547e5a2f201f22facc2703724bac0ef81b30ae634da2cac2610fde16540dc92eb03a2074c0d98573188916562ca8313064a08b410f87ef111e24d431181730e8e1d8496f812d019633022cac26106260c94116821f0fde223c49a849b094612b425487d50052319c60c853d03a242743a187790fca16549178c688b2b16943118c670a7a00a40e8909d20aa1f643a1815b0022004c1898321168e32042b981eb209231b42fa8c71070e248c37c86470a5a151c2ca8c8d053e09f45c849238ace31d22facc6d18ce056c008801306260c84027854918be0a74296827b0c8e248c5c386f90aca17d4648869317292d1e2ae8583078231d24a9cc5f022631923f2c313064a08b40969209168d09861898325045a087c3f7888f126a1f9463382610372074c0dd8c81100231a2130c53d0c4600a4094909d0e8e1d8448f8c5b04721f8c13047e5893612b410f804508260c4c192822d0fde223c3118935025a254c5c481730e8e1f943b087cb25be032c65252df8472098a5c4c045025a34b41fe8b890472387e0658c9a92a701144a9894b1a59254e0dc804503a606ec51e83fd1b4a20046a6488f926a12b424d8c891a7e254c70f8c4d008a104c6d683fd169a074c0dd888e9c3f254c0e88a1a9bd70ff45a649538a7a3224256849b037205cc3a5905912a601140278c4d19d6387c2088deb25b70fec51e4e1f825604a408c81131b16380468e850302120bc40a84953991200a425681290936104c6d683fd15be0e6c1cf8953189a01040708cea92a70eec6e647ef843e0c4c192822d095a04ac094849b025a4194021804d08261fbc6d68c89189a33ac1fe821d15be254c0bf80df1719254e5a681c503be223e6b28e0f100315cc0d947ef893612b4096812b20ca104c10f804306260c9411685a50c4620044478c190fde31a40d9855b0ae632040ef92da8fdf07143f7488f843a223c4a5c3fd1479223e10e8c33111e35340d985731b4a077c50d488f846e07145a348018c460134021812d0256419401481b902fe200410e888f1866334c4a58d4d0ebb08dc2b4805b04c61d740cc494b825a04ac83281e3023235d2447c21d02520ff429d87cb17122b7c5c687e7046e41641cd839f01ca333461081e7078e338a400c1b90c4616940218c190fde31a40f38c810aba4b6a3f7c2370ad2016c3f78198843f0c4c192822d02560c6c096821f25c6058c0b5906525e2009c979888f043a4b7c6448c7118ea31a440082450c4608dc640895303e6167c60c83bb128d223e24d84ad08260c94094831b190a387c6d48dc925ea09146b082371296028444752f58ace00dc0dc81e503ce312470583bb00ba01f4313917921e54bce1898325045a4b8c096812b02c620dc01352e3843e0c4c192822d02560c6c09692e3048a))) (q (q (ReplayFast.packedGroup 6 0x2e36095812d18ea2e342b0805d20ca31c40188b918fca43ca5a8c61d18ae001431a809f16a12e3e0158394971b319c63a8b8980ba48e25a8c1df025604b463e8e011b8200ac2ae91f300ba34d403e90650e2a36843ee90f29693027c56fc4ad0946108256ec08f22a1252e233810a926b1004899492980ba0ec2447c12b0252013407548058b5642fa3f7c38f07cd1fa62a7877e8fcf157c2c247e188020e8a3efc54f079a1dfe20083a68ec310fc0a947598d561b7238cc2af12b517d6095812d2285169e21f814e8a7b10e42d143b38022004c2a28321095218cc2d590f90b45098e3aa878b0765087e095810a824720141cd4005843e0c4c192822d095a126c0028c850246104c6d482631892010c49a853d0b4e379c1ed8dfc8b4f0fe451e453d9b920104021853d1966169c6f383f9076e2e7a2d3c3250636247c20d82451476339c69d831306420ee46fe8e0b21d607b46c3829d039e09ec5a4453d8a7a027c6fe453d817a474a229c09f1bcd0e560ef92e684c700141898325045a087c0918da9005232141318d3b009a0e5470583c703be114c8598dc888a715846e443959b52098c69d8453072a0eec6e444538a9606e40e281db031635846c3857305de06d21cacda904c634ec2a58ce7072a1c443879037214246d47118dc9218e35840f392d90232361a1cac07d00ba3722131c1d124be1d2c38a8dc900ba0eec03e412380520144022804f126a34ec6248ce703a2048c6fe8029022634640948dc900ba01f41df81191bce43c46c3850305e60542091cc8503a21c4482a909d247e05bc2a08e0b1b0e1ab47114005843e0c4c192822d0246001424d8045008212b42098c95043a098c1fe8ba319be04a40708ade84c701146d040058246001462042618e8e1c7429e8177811e0292091c313064a08b410f8005192a0874256849b04c6048c20892db1879048e0028313064a08b410f826104c6305464a821d005212b40918129093610b40bb8395070e14ec1fe841312522b7c585850308362e9c60e84d9097213c404787c3014a1c6438e878118720e7c3b086f708a61dbc2d3875882ef0c4c192822d043e09840028263192a087401487ef1866056c0278c2102ee30e41c487610836307404785f48ec3018c29ec41b183905de29e821d02e605dc92d81d3050630bc62286ad18a117d63b08c2084c73254256849b008a104c131809f8252027a131c045043a4bb451e409f8a06053a002cc9504c2087c0148313064a08b4002809f04c617d43af841b195d1d7e02e862d0a62077c1e08561245517d602e8389043a00a404785f50ebe3694028804f1a6e338c0ad81d102e61d863a187470dee1c7406d80a28ebf0eec3b045f58c5a14c40ef83c10ac21f7c9194263805208746e2862d03be17d43a8875f04c608c43bf804f19ae106c65491451aa2044c08c85772092342c15e8d788eff12b424d8413129636622fac531095a04ac251849b095204b481b905502e646848328d9907fa0f1c1cd409f813e1fa43f0409f895a126c2088005043a087c1898325045a28f402e83fb25da378c028862d03be48e47ad4005843a087c0148313064a08b4256812909360c842fa816b02b614f40e892010e861f9c3bf8411000a0e2402e925507760efc6ce8def009e0a9466d828315ba2e3404f80db0ded0016256849b0822074429e92010e8e1c743a1815b043a00a41898325045a00140148129147a279c41a83fb25da027c02786f701b6336a002c005014a1fa61fd8dba8eff17d40e8853d24021d2c38a8261043e00a43bf92552466017420d8ca88eff0c4c3f3821d064a08b46ec83bb1c0e1dfc6d8804f19de1ac408c8d8c8eff18dc358849b06261b840b584ad06420a7c6c9811904fa1dfc5c68413009e33da3f3c6ab1c0d1f8610e8313064a08b4256849b082228f23eacdc1077e377a2fac261043a087c1898325045a12b4095849b025a17d46a29065009a05fc0f884130faa1f841fe8d750232334a3f0c12915be2e3406f86ab19bd1f5624d84ad08260c4c09486e10faa2e3456f8bab17461f6e32d80e519dd1f561fe92ed1aea36c4669863704fe1dfe5c885bb17251d761cd85f98efe01f22fac5f5043a01e41898325045a17e49758a1a8bf30874130821f06260c9411684ad0256126c0969065009a152c20985f90eba4b6437087d5038a35346668d6907fa116c5d147d5969a2d4497685bb0c6e2d3a3aec21d1a9235d40e28dea8bf308740ed87d48beb0874130821f06260c9411684ad0256126c09685f503b61d742fc906508261f569708b4c8bf341ac2fc475d8bea098410f81e70eba076c5c4871308361e847ad8d310c5e0fec1df84368ebb17d410f85f99936023c0ed821d00522e24388871b014a0ff43ae45f58bea079c0f58d2a8beb09842b8821f06260c94116812b025a41ac0d981b50bf2419472585f50bfe41dc17783b5194235d43b0c3fd207517e669586b11a6917d60098313064201342a58e4b217e0afc33182a0857f0c8425491310fb5098610f801100260c4c192822d095a128c18d849b064212a43ea8261048a1d840dc82bf03a2077c0ed87e10bea34fc70785f91b151f8619084a918ce320463685f98a9615cc89887e88beb126c256821f094612a43ea832506360984122876103720afc0e881df03b617d420980290022) (ReplayFast.packedGroup 6 0x10346cc9167070e0e6c6e685090a7e440c6e88d510bea079c66b8ad7013a0372491c0530146062c02e805b1aa234c40f392f1009a26a206dc2190426014c051818b01b6017402d80591aa234c468581e725e241d402689229353046466b40db843200ac02980a3031601f40e281db01b635446988d7920ea487c685811319ad036e12d8259049a076c0e2821900a6028c0c58005025604b41c484370f3a42841d7855b0ace036c1c790651a5234fc6488d2a81b7086410980a300a6062c00284ad093610348b38dad01b6266669f8d8b243e33aa06dc02b064a0c4c094831b0226036c5708aef15f218cc1c1824520ea347206dc09d01c2036c1cc877d13521bda0c5c4ad025604a424d812d190231146f18dc500560efc1c4805d196e2e7c10c8d3702c6419420683e51b4a2bc44cc899b013a009c0268ce301ba1c4403e81c503b6044c6ae818b1b05037681b86fb01ba0e625cfcc81188a378c6e28cb7077e12b40958129093604b464e8d3702c6419420683e515e22e7c4cd8027009a060c67180df178d327602e83bf0056327265bc05d077e00ac095812d07f236948328d37193b0744613c7d124a91d761e28c270eb932460b28c40991b045c6364c5189be49c2620c545064212a42d5852d0d5a1a9c3294c2f8cc21b72613d0312325308610c8a3280a7028c0298e1a983b076c6c1418ba2723452029c05303164b72527cc691aca354456e8c9c933b1514189849b0b46146c35586dd0bc1169e015803118e1014e0968313064a014c11380050c72062c094831b019609142d3907680a7014c094843b029d1f6e3ed8935147209445474935849e095c52247db94661f6c52d4053800a18e4189849b0a26014c36e47db84ba293a3b0cdd11c5244f465d4053862604a418d80530d5a0e0c3b045698ace42ca29ec26118da35e46ba8d2b00ba150c92a426183a2076c6954053800a18e4289812d025615142f285250a4e009c28d853d0252168c35581b90d3e19a42b4826101da014a2b4cc5703160c9418d812d048a032c2b48e2d1aca32dc2b687da8ad335c42b48cc10fb71f6c0478c7c8fb7015c85c453d8a8a10041e783a2857f20f4013426186260c842b981e71c964bc40da8669009a0bbc150421f8d5a1b720c5c0050b5618d410f8935057e151489985e307e61f6c0c5853d0372267460c8c271866086492f803504c1267600285ab0c6a15142f18935133a2e3c5c9cdc1077636825c7c31309361d625c6c02f0056319a4cec0050a8a44cc2d586350bc61f6c29e81eb0872267229ec5710a79267600285ab0c6a15142f187db02ca15c4189849b133a1b725a8c8550a5926762f18313063619841c1852d124e261c12e89a2831715c40f3818a8fb715c418984a30636126c4b086dd0d3e1bc23aec1d124bd0afe002821f126a028c6408c451b4a00ac15f875d1a6e150c4ce87db24a926761dd8dc48ebb31145a8875d0fb701746e2475d8aa244cc1f982bf126a369403e8711206e0e6c28390b31b8917d6026829a8317058c189849b25e2062c00986650db90afe2d581b9038a07440ed8d5d1a6e360c0b285770aa24bc415f80130a59087e00280a3064a0c4c1138b5118ae1f6c6408df9005604b409590651b4a15446e2805d0eba156c2fa8577009a357467181c5022601f468a870f043e428423389288ebb371402e802b0eba385c2b5899d037207146ae906b036632bc118808f22a526762b5805d025601f438790a10f7a24a44a58d148ebb371402e802b0c6a16ac189849b0d421aa470986dd1b0614fc2f081db07e61d723edc571000a16ac31a8313064a089c2a8816309460c6c24d87db0de2258483b84390bc21b7433086690a5a004c9234961864a0c6c30d841b04851f6e2b880050b5618d41898325044e15445a8812d025641940b184ad02520c6c24d86a70d3e0e0c36e85e1171a009c3ed900f0b4640f40a947db825604a40c780f10b4226744d289610fb622825c6c57102f614f25a8c12d0256419462b8b479b6e0eec6ec481d872a1f4a051c81d0146315c1e483c11b75207605183b5000a20741e383c10fc31f846cc481d81460ed40028c39077230cc3f0c54f0fc11f4e61983b918710e760508a32872b0f1c1e08d988147315c0ef8b93072a00ac05192e7005604b4095906503be37346cc91810fba1c5403e805b00b2223c6a88b471a15028e62b8b8d17260e54015812d02564194002855102c62d440ef81290b562e3c6cc83870a6a106c654808f00ae48cc388870f206e1c6c3bc8721073a0e6c3e980c307e6354411885e50aee06cc109817b02f2028c01380f119ae0374072881d0df52e3e62b8b93171e0e56096812b20ca31c401883949727315c5c98c67005e0e561ca8c74972331c449ac54f12692e3662b81df172231e43188b8c9723315c0ef812b025a00ac5c99065172218c46dd8d9d00ba14d403e87150fba43925c9cc57171e30725a8cc5703be18745a88b9300562e449738c1d83be15f425684a3093612a48d0925323e6016c02b80591b9a35446548d0b20d645dc15e8200982b36645c48d2c972300ac0ef857d095a04ac24d812d20ca10341f28b9117574b9c6cc4b9180562eac6dd856100ba2e425d5c163025604a409683f90b5e266c5b38af10ac2009c0bf804d178e037c66b4ba78226341a5c9c61d03be)) (q (ReplayFast.packedGroup 6 0x31225cfcb9f076a0014642804906260c846e483bd076e382c6d48dfd03e6152c8918ff7031e43ac1504b9f825604b48328da9076e37225c3c42d095a128c5c3807308452e1e0028c85025a0124216849b095a04ac3aed06508164332002c09b173e32cc002875d174d00160028ba5189210b4256849b013610441da83c520b636a23aecba5189207145c34005974a312469d875d1c160f240ec80051ac2016c9294005973e32cc04d807300091d765cf8cb301361d745d3cd6100e6014a3aecd3b0eba36a45d38ba5189206fc5c34ba7885a12b424d809b08220ed483c4b87974a312402d802b170e01f23aecba5189200ac3ae4ba5973e32cc04d806b00092e7e05e842d23a52e1e38790a1218e37225acc3bf1b912d3626f8148968f14c40e6858295f315fc814914095e313141a086d295df07146b849a99fe60df24a9c0fb1a2124c60e281df1ab9248e17c8382911f076c6a447d3877e48523e8c63908411e3600c801b0ae231023bfc3f50edd1d5e3e98c448e4b04a40a747178a8a168a389c68708e50f460958129005a2e349138c5e80a70c4c02981290636053410fc2fd0705028e6d08df907723702040c54f008a0f443bf405380a60204094814f087e022a04ed06b084502060408adf013a41ac8e9409d80a602041898129063607a41c1814c81030c9418d812d23a6020412280ca8103474c0408313064a028c113809d025a032c160860b148a087c3188dc4858312b4251849b095231d410c91a084c332bc11a8d5c831734a411a8c9a810312b4251842303160c4c19280a3044e027402984ad0936325456f821f0582103404083bd076e3692040d2e9025209840408595952a27c40508a3a810302044f28a250142286a130c12b025a0982160c12b025a0114130c027241a04b469b86310196182c437421f800a0c4c19280a3044e014c8b3909f008a0f5c942418ba3a6149418983250146089c0028517095a126c1c7840d0bca0c6c48f80dd8c160912051c4ad0946108c04e812d02564194256849b081a058c0298043004e03740518c7118d20edc2b78069025a010c0658231075e1e343ab90690331028e096812b02c6010c0139065014636da06ecc751b32028e1fc885c813b36ec6aa8053025604b404e80cb0462028c0b190650086367401390690ade01a40cc88310eaa07cc3c58de30772431a051c56f00d231e4029832502560c4c09682271eb608640dd8833106e06640138751008a415492f8d9c813b355463c8053064a04ac189831b025a090c6568235107a20e40138043044e30847ad405380a6027461e8dbb00ba0b0463c80a3031612b42518421084603741cc8d5520d6087c0dc8c271eb50376029809d1b7630f4051818b000a0c940958313025a1f541dd80db1b3a4194113409d800a028c029818b095a0c940958313094604b404e83f301ba0b04210842322ce089c8328b47043e09841fc8d990a1335341ccc1c52255098663a8c690ade0982160c12b025a2e3483285a684c342cc0e281d103b631a46338c6d243e41d44a940dd813a0fcc051805303160014256832502560c4c251812d18320fe46199065044e037210fc1e720d5027604e8c5683070c4c24d85a3043e07da06dc5450305027600280a300a6062c2a2832502560c4c096809d077e0f143ea8d9920ca089c06d8dcd030716ac3198b8f0bc5036e25684a30bda108204ec0530146062c095812d013a31d402e80db038a07440ed8c6918ce31b483285090b4e31c430e91da81b70174095812d01b6319c83285a718e205ae03e8711206e1f441cd40db80ba00142a28325062605ac017822700fa1c443878713206e42843d0921b18e22b8464485ab0c66178c4d490c718d1027604e8dd903a200ac02e8c26813b027402980a303160014256832502560c4c251849b095204b406d82272342060c0dc92eb04c2059483a913119fa11f46a1846912622e942ca8027170e427a0c1c05d0056151490a807d1a7e1c3c2d5863322ce428457740db9bb2014c015805d01b61e3438b807d0372071425684a30842108c8358d7081b701742568053093604b40959065081a027401580a30316036c0ed807d0e2240dc0c181e70e49060e25680530936103451240db80ba04b409590650056036c0c182c107321c9686383af0e4a35321ccd21f00ba04b4095906520ea142430e91df174e334a160d21f00ba1e1438b807d038a0e640958ccd022633fc6ac82c1021635b4233856b12510e6602e80db22620e62284d0770d620f8a1ccc3af0ad638ea0c1c05d025a04ac832802b1aea060c0e28d4907321e7c28487810e3a05dc650906b15c2362a284c12d025641946ba839b0a0e24a4447846719a2042c0898d02873340dc8b24183825a04ac8328d7502c604a403e8b4d15ae24243888027206e01340c1839919a203945ac40db83ce07c48638d48813b014c00280a30316086406d870f21420274284892295c318a421b4923895a128c24d84a9234234ac02e8ae103d641d48988cfd0f7a350a04ec0db0e1e42843bc87110432084c0158053000a028c0c5854503b6248c04e92150a1234fc2d5863322ce2bbe2f1909f13522b868638d2893530e3c189849b185e42fa284c213095a04ac251849b025a419420680dda2ce108204ed0370432084c256812b0252126c0968d3120ca) (ReplayFast.packedGroup 6 0x1dc0ad8da500621e340028129025a371402e823f1a6e089402480b907e605aa11fc05d02b6369411f804719c60174018878d00fa04643888d83206e46d470986af1bf108fe0ad8da50a8600c43c68129025a01f43a28711042640dc91480b882b70014060c54f0096475a05fd1b51a7e350c6a085ab0c96153485f405980ee1e340028059017e00040148031005e00b40608561047e18c40ad8409182a334c112829b1b620b0688491ba82b704a4096815a847f0014094812d0582056e05c8225238234b205fc78d000a04a4096815b047e02cc62080b107a2084c1128785017e3d6a1e8c3f301fe0b0211fc15b0f1a08fc388807d00aa015a11fc78d000a12b409484a3093612a4096903720aa1a441e8909907e602e41098225047d1a468ec800487a31e345d5415b800a1e34005804b00920f440ad83f30d2240dc07f8d99058234b43188b8887a30124005878d095a128c24d84a904261a4482a823f847e0f448d0469180ae1c4403e4057825a017402d80571aa232a412080ca82b704a405b40bf8e0608fa02cc0770f1a04ac09480bf02ca056c1e88dcd0aba189c34891810fba1c5403e805500b2342c08482bd1af2046488d8cd68d231e34002812b025a36641c7804b004e030402a923687a31e3497342c1880e10246ce415b82ca1e34002812b025204b40008029000600c4017802d0582189c060915102b601cc013838f182a334c112829b017236c420385330c4a3672060c4ad0252128c24d84a9025a46840608d98858304a40968dad018234fa0adc129025a329464d80c18812089405c40bf817e158c03b878d018237340ad80292165056e0028c4115bd03062b1805b0f1a42da05fc07700f21e340028129025a35446b2805d0c4e2e246948551188a089402481ff032202e414a84071ad235542998624814b00ac1cc407780a601dc038800b014a00ac632811707a231b2052c05300ee01cc0028dd900161a4464a83991ab901de029805500361e3400284ad094602fc2a880771b8a32a463a808f00561bdc91987110e1e1c6c3bc8721228a354403a8d0b0182030c11882391b9a16ac2bb90bf014a068c16085ab00aa12b425184a9221e108c3cb815b0bc211f421c91a88f2f16ac00c801b0ccb0c4c24d863581e6128c18d86f0814b00142a88053003616ac85f85770032002c19084a9031e06348e981b1042618d4052910f07e61a4c2f086650ca51bde1e48dbb076a0f1c4988d9880ef014c02a800b0f1a01dc1e085610dee01d4909856107821e3462d910118ca2e9464646f78782014c02a878d0d2200ac62d90d118d11a462b083c10f1a42ca07fc535073501de029805500161e340028c81195e00ac64a807d0e1e1de403b8d1500ea35742b787c880ef00146578c8100a6002c64a8add1c1e16ac02a878d005601f438787212142023c05f85510032006c03c84ad0626128c24d80f50f7a01dc70b8577217e03fc11880f302b60b0631a842282b716ac25684a30c36178421184390d261a448d480c081ff00140058c9500aa1e34015807d0e1e1c848ce40bf80a601543c68005064a0c6c8608b8d0fc201f4388870f20aa428416083890f8208c412181a9049201d40cf80bf1a6e32046578d1502b6495410c808f0df6141c57f80ff076102fe1c4805300aa1e345c6807d0e1e1c8485090c10ac20ec43cb8c9b18ce33f404780bf01fe040c47f86f68f2f014c02a878d1712158400292530c621e5c5c88c7885833714160823f1a611f0660e878d171a00143f092e700a601e40fd81a700ea01543c68b8d000a1f8403e870f21421c4482a80191a6e32046578d1524be495456e87bd1b4a15047078e170f82384a3f0c05300161f841e08c95992a0efc6f147e1876a37141e483c70fc236ea64ac3c1077637e43ef8da4983b307496e4c85993644f469f4c1da3a6001431a878d143a430450d825114592e9603e923307a12bbe82086d29263100482d488f9aaa08d4656478d800a06e43c68aef174a3114029893100e6223a5d2c1df03a234da447caef095a128c447842a95df2e9462b488f8f1a06e44988577111e49140ef81d11a2a34dc2a88c4500a6002c0c782930226338a447c1df18391e365d28c57111e1e3435281db1afd223e353878d95de2e940dc8c85188a315c0298075111e1e3402984ad094601c42154aef992a2e9462b857315dd325664281b9188a014c0058545031e2e9462b8c950f1a0bbc5778325063601cc12481b0992b06e42a28c85188a014c005818f00362e9462b8163064a0c6c19084a9059a223c03981b1049216ac29686630ca5223e0e2888e988b01246224c85974a315c0e88d4498e31c048b84c499b8a0eec6d24c458aa208940c64c41880e43325d2cba5184f00fc0058052984304ac09685250a4e009a5d2cba520d2306625684a3174d2f1e25684a300a62e9e0358422974b06e4045808307b60f740378d59038e37e2229c04101d500166fe800508a52e1e1928313025204b405980b7009208a25acd21b07e602da3aec03f010d1d162a1803d0e8a4272002c75d000a32142168325062608a42568129093604b405b80b10096102a3aec005190a10b4256812b093604b4024875d085a12b4251842300d631245c38d611b922d640028c85038a483c02a807d005a44146734b9f817a108a5accb9f16b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2c41098005219a10241f98395013e0ed43c6807f21aa08c414d80ad076501fe02c8053184e00141ca812d064a04ac18d824300fe062c41c82be80ff027c1da8005184e016402990cd081202fa02cc09f00b21e3425184a900de01fc035806d08ea0c6c1928243143a27fc51480fb0305027e02c809f00a60c6c037832500d6090c0b580db094612a40368475000a09840518a99030733fc11a8c988147028c040888f077a37020b5c4a3095201b423a8a5712a6280a06dc09f00a600141e781ea817f04b409480b1042643341f9878d015a126a04fcc27013e021202bd0cd000a04b409480b104260fcc1ca805700b21e3405183d11a6e3694056c54301b5027e61380051882306202cc16b00b202b404f8c18815b452c029405980b21e3425684a3076a02fc0b583d507b6309c0c18dc5015a357421184ad09460e6421040ad8a1204b40349121195e02b4065450980de01ac6ae9121195d060e2848005025204b40c18bc68a132f1c1da878d095a128c5d383d0893736646a6912119490f46094812d01660fcc058821302560f4401385090a6a036c24d8f5a8a13367424dc63110e50f460b291d321aa08c414d853701b60ece6cc816f1a990a6e25684a3093612a48d08d2902df01a438140db807a0eca05fc02918ae0f6c5e38005007e015a02cc05900520f7c62b4059800a151401480bf00b215cc2d181ed18ad016605f80050a8a01642b883cf01b6168c02982250d62452c0fb4059895a128c02c816f02d700a462b4077807a150c84e40598f1a00a40028053227e05ac01f807700b105ae0028053227e02fc2a280290f1a30845c785e1080e05aa0f5c4ad094605be035842a82d7014c8a58058817f001431984ad09461f4202ccc39187a31346198c2b076e478a02bc129025a02c42ec80b28053001425684a300b200a40b5816f0a121f44002802902d601640b780bf0ae60ed42a28313063641dc2d18b8f03d60e0c1e8819f05360ed489f805687a30ed40298c2107a114261da85450b5618cc1e78b8f00a60f462f0913f080e0f4205fc00500b200a40b5816f076a151403c85090c6615c41e780db0b4602fc0294509800a00a40b58059169205be5c9816f0fa90a6e86087da82d7376402c816b005600b414d85a718be448c63e429b800a00a40b5802f0062142414d8d2c8a1300140148395825204b40c1c225016105ae01480050306310456f8183000a01642a2878d094616ac31983950bc2178c1f984070812084c112816b0bce0e6402e87450a110e66096824100e6032a0b5c05d02d634b21cac02903060014094812d0166177c0584321803643220c1c029000a0164029801b003214f40c185ab0c6615c41908073073214344b083948a1b16ac332439980a6001402c80290a7a060c19080730a8a16ac31985e108360e6484f83d31ab10c8602985450ae216ac31984ad064a128c18d83210486186c21184390f2e1782190c053003215142b8801b0b5614b431983210952143432986630cc2491c86085e28a1b00642a28571003616ac29686330626126c33f839501e610e42f0418380ba1e3403e870f0ef21c44029838900b212b4251849b0952060c2b680752166141c28685671912417c68e9255011e1bec0668117133114f60298059000a0f3c56f800500b2014c1e7805d0f1a01f438787790052151431c816f030615b42b9805d00fa1c3c8509077190a1c4482a85a303d614f490c87610d5631f492f8da08adb293c49592568307014c039839903050f3e00c801b0a8a0c9418d85ab0c6615c429685a3079e186c1ca841b033e090a1e7c4a3063642421cac4ad09460e5430d43b3873640c484e43958192108a14dc409219905be1e787e8817f1ac411281f6815b08c43814029800a016405680290ae612b4189812909460c6c2108639029e053421f871703d60e0a02bc3d10c72101c281844c8053016405685730016014c0258005095a128c14d824108460e545c9800500b202b42b984a3095a002c029829b0482004c2a28423080e44cc02b821319220124023804b00521e3430c871120aa02fc6698d2d02de35d205fc00500b202b42b984a3095a002c029829b0482004c2a28423080e44cc02b82130bda0124023804b00521e3405f87451a610e561ec83b2817f1e34002807d21661c44283856b206e415484e8d2d017e3322056c0ad0016014c024804b00521e340948d4d1a52354402e83bb00fa1d143888213206e2d620c1c5691ac902b60058053009601643c680050326016c2b68b93015a060c1ca892b0c321c3c3bc9103033215bc6e64619805201f20c1c6390016014c2d5857112c2186414d40ad8016014c025856d1726064c024800500b2151403c878d0d220f8c2d586330ae2060c056456d80b6064c00580530052001402c878d0c6a1a442b8829b04621bdc3818dd50ada42f2381c56f211d1bde35280588d2300a402d807d0e1e1de48509103218e373203bc00b00a6012431c840707b201da31ac00b00a601240258079076a0f4431c840700ef01dc4ce43d187a20eec1e28dba87a336641df8d9c872b0c9418d8245123d0a6e00880130a8a0c4c24d85ab0c66186c31a80ad8bc202b42f1423f81c603844f540778d6207da02cc00500ee01641da913f072a016403b8005076a44fc624415b82c60124013405980b2) (ReplayFast.packedGroup 6 0x39862888c6885670d9426f87d10566051a646c4cf069a323272ac457095d35c62738d709c7716840424e318e7a38b6395811e9367195406c92ba936326c44d980269c53136c33d878d08a203f42364e239c2e492414e4e1f90061b4a668c4df06d63fc44078cd09c370dd494e4e17853a15541504e138ce211f2707c08b1ce5362e26e8d8a9c1713042dd86d48deb0a7c2a886f49c031cf408dc72b023537f60fc820100de41226fcc0d301d537be00e80ea9bd7012c8704de78d120b326f1c59b0d79377e7fe8ff89aeb1cdc6ba4c9d86e232726eace5f1caa075c7344dd1824a1cd22bcc5790d693736808837c8d23137434847298e5204826e2c4bf1b89372625f83331b8b03840994dc18d8a0d2c268892b252a0a5c146917d028136ee07092ba9b630eac3fc804b044d36b68aa804122291a4e27586f30de218343494cd78ce203d466b4da983b6077c0e28f669b4b070c7304da18bda4a8a6cec341200136662c586ba9b1b1154340866304d90fc62e483f10a59362e228869099a70dac26f8cd32545361e1dc8e829a7f0dac69f4d839cd6071c74e4d7f84d20b226bccff11a590f461a084c507a135d640686d49ae30fbc2154d6d895610aa6b4c4e708413596397850c9a17342c7354d619b2a38740f08c589abb03ac14e4d5980d6020c6aac00d01950e562758509072a1bca6a8c4dd06d61e340818cd2851f0a3c1954d4d8ece1cb26a4c80b0e121f026a2cf691cd607547a74d439f223d1c08b8e9a99770d0465d4d41902e1cfc6964d3f8412090c81080bd0bda34fc5a646efa4fa4aac37741b7840207e403781b69a7f3fbc9514d3b89b62e4269bd0f1238d34d605482269a6303e415c4d2d89be4252695c4c107f61b4a68ec6f92345346603a918e9a2b02bc26791989a23127423a4d0b9cba070474e4cef84d232cc80286c919dd341e1ac82df06f91d263a4865e9a070cd43684cff8cd224aa678c5d70bed33be134900506e61b2c6134ceb82f208aa0c0c66b03020a8a64ec6071939339e2ea908299c7168435e4cdb9882206266bc7d119a73fbc0a34cd18fa23c840a34ca986be32a2664d2a3209e2d32660c317053932ee7fa872f069613143e4850d0da60c7c9374cb78d96082c1954cb386960614335829e995f17b405e84e71f4532b62f6863e9953200c406871118813296035808698eb1a2463a4699815e1a62650c1850cd60a8a64ec4eb0de5326e32a8b48993305e42db86550ad932562ce817903f132467fa86d2818f0324063426b825609ac8014c89898a0d046448132991b039c9654c89a03e3fe2642d0d50016434a640c64918d931fe81a85c298fb120c23c4c7589d61bc2638c31f06220a7a136c26d0ca531b6638899c8deb0a7c150804d031916d634386f487e30fc42da4699899e0502349c6990d2531a61228c690491083e80c820f065531a603981b498cf11043038c658b36190a62fc39108410a2e1a5828a98b726a484a4c5784120d2c0149007044d0a2e114828b0655185630a852c8d271a4c2964c4d8872103a620c70b06f930f61a880af045930e61a880af202d30ce08184dd028d30ae2dd92a0984f14b434181ab059530861348b488d071a0c346852c8bfb17f4301852c8c0b082411445ff8bfe18142964c1d83a2495260cc3b722fd3056361907c813f0ef404f4b478ac62d1a143c337050d18961de8624978f150c82e4bab877a45ea5d2c561240d16be1e185ae97270ee4885471b8aa61c6a5c8c3692511056e2ae815a8fcf14cc3f340a38a82028a5c6c05d242d051626e8144971313349684b59867249b25a4c34b24ed2bfe0e991f295bf01c4085406180c246c2103c15f040d0fb61c583ec95bb0cf42e847d189be1f423c6c3650f19109e27184268def138c37b45f7869e17da286c3410a19142627585088937131c24d4a99807a486a527c06924ad1ec625e87b0933b00ec8da4999838e45123dec0670f79062e2a8818a82d7154c0b5496180a247924a9c349255924ae26892bc923f07cc92e48ff87ae46ba447c05121c520461b58ff1101e137c3e881470ce203d423b47e9896a10cc27a45d1898617423f0c4c306fa40442e847d584724a8a3e8c36b0dcd1f261a084c50e5e3fd409992751ff11f0625e80e1068204ca3cbc19d21bd1e3626d92688f0b1a0c34685c68ec313941ba86f0884f0fbc21d84268e8b131c22485048e370e8c26792cc8e23137c7f8880f028e0ac4373470f89ae13ca386c1a10c0a4082381c4d510211bee63f8c7d095d1bde263843b0a091a4684381468d0b137407d81468ccb136436184f520fa1f0c2f68ff1208602f40a4464f89e618d683d86e68c330dcc73145f78cd21b6a2d3c31f061e05e4114456d869649ac14f453d86960bec0bc926b24ed143626281348a13184c34286ec895b110c320449b87de10ec20843d1826a1cdc40686d2879f110c28243b3809e4a121ccc5df21050e56306852c857f1c340a4429b887a4662130c6850c9d07ae12b8a9c831701241128190830716942fb413f808e04fc89b912682d7013c1d5415b8a62467a06dc06d20cd02fe095812d02b5028e1418174813f01a4312407f8872179a02cc2ad0335015e20085e0805300a462b8c270f1a0014095812d00b2014c62090cd081201fc0b2802700ae07b4418407f984e04b4094805900a6)) (q (ReplayFast.packedGroup 6 0xbec64a51a186a64682051c03901454b2e19c92d6864b0c9401485b7062608b23a7c0690e9d19961b58664a58b137c96251db876e476a87cc59121f12bbe25b8aee9ec70ccc7b14273825609ca93dc4d724f613ca964c29f24420a72963c33f0da14af619e8134a5730c341664c91866a32427b1cdcd026936966d28f63038a39b26d2c1db1b494ab62508422a543135c26c8a18a53f0d7434250dd80ea4372851c35d21454a761848a38a47348e4501526989ce11d239cd13b0539156600a800b01610fc639c84f4830b19ac0c28558841714b410583f0a4cb499473d92691d3118d631a84f4a4f749ec3e15293862e0c3414f528980b6201a940c01f016149fe0dd81d11cc949ae0b1926aa4ef1344370527586be3052938c4a1095610823f0c33d0fc149be42e842f10a949b61998134a4cb49947d683bb1f8549ae0b38228a4d30ee4742526587820f1c7cc525d896e12cc4e047b98f7219f292bc05d172549562db8028a4a712d42598aa2a437486c5005249a0b60e8c37e855305453d2e2a3854b053d399e9148a869cbf12d425989ac892f124c24b464f89ae193a6d4cda91cce071c0ee8e5e9ccf36a473481c31ce939667a58e67037639627a5c1d1038a3d2a923c4cf081548fe91f8a00a467058c919523f93c62b745065239949a30cc52b400d801a002c065523794462a141298a50a46b12dc25c84b315f548ce0b281f69ea73edc7e583c11d193d3697680049cb7153c1d147398e72051a6eac4d9258e051a652c0431949076672d8f531e9a07040ec8dd49ea7396c0f081cb1ba93d3672b81cd1e91396e72d8f4d037a07546ea4f4d9ece06fc73a4e5b9ea63d340e48e5aa43f487c504522f80e201cc6bf522b89da055a914ca53049e28f2913c4b71a0534562ec843d1a29125e24b8420a43f28041278a028ebf00ac3af48c191ae230418488eea4370c2450b5217896e12d42598c0ca42b110404251af85d20b7c5105109a17a44a4619423b86ce049c11d4ffd8a1213ac7fe85cb21013ff61119109061a1bc2700c54d0bc90b661a3902a850b0b6413380df050a3ff40df8e00850b099c19c80df1a5a42641424ffd86d603e47fe501b9722406c6154ffd9ffa34b211dcff10ece1dac0a1823b056d40961b191ae85871514812409981320b0a178c2f105ee09d2903d167240e14b26aac06b1aaa0212909c5550cdd483e2c886baa41b0074137923483030bec0c04d3582f634d28fdd1fb031e154436d5209803a005c065520786420084065520188360f828d0c5dd0cce1b6a84ec26706c6427234cc3510d313c861b28f20a1ab0dcc86a5155a34245528f9d265253e1b6a700c36509be03e47008146a3d71a3c08551e5869240aa144c32f0511477e19a86d2a047408c8ce45c78d02171a8ecc68108aa11ca8ebc6810d1617228e9d0412295171e34585c6a38311c434e51b58882121a8d8c0e3257546be39e87691a6108ce11986fea353081419b86fea347176461e4d3184ce0b6c69851a1802e03ba8cfc3db22bd467619d86d48a47148c2f4519986aa1cd288ac2db051140ae1b6911499af120c815479786e606741b584df0f2e335c1655193a04a16ac88551818c9a19ba1ccc353073130be1a98c2ea2fb0d4c195517b85ea0b2a0bec17d03f145de11385ab22e315442f0508f8672423c85e5167803e006406542b985b60ae28b2c72f16b140b68168b58a2a30d148a85153808e03a28a8c371043d1946328845704e942e616b90b8a1a30dbc1a290d09a230dac688514584e20b2a8a1c19d06e634fa89fc19d06e64082801c35f200538ee71d81f684e71b24139832aa273007400780b2a26f00740594cc99fe2203c66451338cb612f407192809e43136c790512ba17a407c3d8481986822062893c2e51b9a2d6240cc81310324004620511b82c605940fc511585e60e0a847c0e5211d443e01f80b2a217144430d481581fa205208fc0fb023d44262ed826097130e3c1c8903d1711176e26685daa1c707e487181fea2030dbc10f45db8bb6199c36c4223899a420c36e85cb0bb6088a39ac36d05e20e0a2e8c2670e6a174263ac37518e938b67168730a0030d0480050eb842a1daa871c043257120561b2867b102a1e32870c1a90485437e1049017045201242a5818ea1ab3fc44078cd1063e3322868c209203a204c39d8cc8a193151c33750c1898a2d6285ec339097e039409950bb898a039494950b986b20df280ec341098a1cbc7fa901c99930dac6644c3386c630ca80ec50d203a1b4a85bc72f02653e4e0ec8f92a13f01448f550018e5e3fd4800827f1ff1427608184dd057249fc0a350998eca1cf2848c36f0705423e8168288a10f202c3848b58a0fb003c00b80829aeb13141a08d750a1941ee0248047053941de696912915b91856345857a8c1f183c30a50698a6e05d282ec5ad0855413e150804d053d388e09c8e22a083005400580b4a07b008400980b08e230d94388872ca077137c1b58146969b0dac5a650358e6e1ed2803d0f1213534461be8ff31a59091e2738d10830f17b405e824681cf039c0c382a28af3162c2bc500399b61ba27fed27f056d3fbe14e8e1703193e8e2a885e29e4319ec3754e8384d219ac3318c269cd71b2c85d46118c22185c2964e63901e36843618363024e3fc44078b4d056602f43b582030491) (ReplayFast.packedGroup 6 0x18c64f83ad0fd92e0e0f281ef16ca42843bc8b83173a354c0318c9e973b26640348caa97072e740dc8b8304622e840348197055e375a5d0c323063a0b2c6a9810d075b119c1d64b8386460c745c14b9d9af601a46a54b9b9aae01a46de4b8385961fc25b2c7d703de07940f981b9074e36146af8dc7223e07cc0f281b903de1f5c1d38d5f1b8e05bc0f98e191b8e07946af81ef1b0a06e436486c7046e38442ba91ab2226345c154869d08e237ea3ffc6cb0d92058c1c785570a590e9e193831d16ca0e9c3ff823104862df46a98d4f0a6a2e9420d8d5696fb05bc6ee47ff96c61ffc6bd8d4b1aee14d45d28d7d083644846514b638ac2158c6a947ff8d961b1c3ff85750c3618748798db88fff1ffc71e82af0eba14d48898d9a8fff354c47f8d4e874f010c36586c902c60e3c2ab852d0ab615d41d38d4b0ffe358c2c380810c62355a1d3cb7d00d20e9c6c08d9121fa1f9c6c743a78ffe46ec1d38b631c0a18c440343a787aa43f41d38e251c6a100440386311be12df66e191bb21fa374a5b2d0731c652d8e6ff80811bc12d866e38da70776311a3e7c5350a6636ca030c56f0376018403bc7cf00ed2d3e1a486dc95df01bc02181e5010d2bb617c909095b710cc2dd8aee95ab2b5456385c115512b562df85bd155523fe29a83b921c91d762b185848ea70edc1fb853b075e00041cd474b948a28b412c8a8e8e8f03847168dc48e3f17c460a4703867e16f4577456d869e132494743a9a0661c0a117c3710de105ce07c909505b638c20b8c3db0eb900d6352856d02e200d40f68f72806b00d457641718d4a1a7c5be856d006a05c47d88fe11f9e2b6c0dc81f31eba00f490c87430ef23f142b7806900c2440c5b04171885a191a01ac035076a02b4352822f169d00d6911856d03720ed45be80ad0d3e1a9456a83a9008a07cc04080351d8e3ae47588ec51d6609f42a0821b02e21d0c3bc87bb21363aaa01ac0ad076a0ea402288ff07e602042b681f30d4a2df456a81b90e3e3d3c7ba8035043205cc3a3871d02ee465c764471f875223fc1f9856d03e601140dc83b516fa1a94042806b1da23d74283c035043205dc3a9871f0a0e1d2c92d4b619da2106c7ef475380c205dc38e875287531a940568b7d076a0ea256ac3b503da0ea61d48b4a8adb1a945be8ad50ada013c0228b4a969f3a6c7e283bf1f9d2d2e74d81191e2906f66a281c9037a3972323c6471f8915b62b68aed8d4a1f2e3e58fc495ab1a94056856d1f8a0ed48ab87cb9d360eec7d846479f620edc7e7456d876a022a151c02b05450e7e02d82a3838a01f209fc56f2189048e1fe80370c8e1f2a056c59925e615243528fb10d4a3a6c352903105460e7c2cc85450a96165c34f80ad02462fa45b192950bee468436d85db15da2f045f28b9b17c603940b680a10b7e3bac09f8eae824702b415185990a8a165c352856d16e246842ed8b4b02462d9a2b6c25f0545048e2df8fdc815b0a8c1cf85990a9215142a585970a5e1a9c34f86a50ada2d8456a80ad16ae048c16e8bbc815b2b54352869f0d4e165c2a585450a9216641cf82a30ada2d845a78b5f05ae3e0c7ca8f550b7616f40564b4f85461a9434f86a70b2e152c2a285490b320e7c2b6825f16c12b5615186a50d3e1a9c2cb854b0a8a15242cc839f0ada2d843448b6515aa2d3c5b94ad58d3e1a9c2cb854b0a8a15242cc82a30d4a0e7c2b68b610d1e2b5412f8b6a95ab1a9434f86a70b2e152c2a285490b320e7c151856d16c219c456a8b6584be2d5a56acad504ae097412f8b5516960d4486f4ad586be136c945825f10322b525b0cbc116c60b9c7c8456d8a5e15b45b08bdd16c609dc170812296c309a46598b9b0b7a3f72091cf831f2a3d542dd85bd007a048a2b6c25d04be15b45a542a3873e16642c9859716fa0a8c5b782e917cd0a8e35285491f624ba435282a315b740c474d42a38b32164c1cf8b6516fa1a9c34f854b15b64a4c151859700820b7c5c182e916c12e0e044806d00de35fa5bec6a70d4a3e4256dc5930b322b6c9748b5c95eb336c9454adb8d4a1a7c35385970a96164c2a285490b320e7c56d8b8315ea2fcc5be8b4f85c63e4257ac65b1fc12b6e94a85f723421b6c2ed8adb17de2f145ce8be716ca2fcc1cb816d1ead2b6e56d8b6f15ea2f2c5fd8ba117f20b8c072816d01423b9409f8eac95b72ea456d8b5d16fa2d3c5bb80e501420e5c781813f1d6d2ea65d482e317a63ec25d4cf7d1ea22f4c0b68bad072e2ea25e9cbd7072e2f4a5c1c39f0b32164c2cb86a70d4a2fd46028b8300f60ba470752f5953a10bc55452f38b2e022a978c34325260e0a31ac4d70c694bb621a8a94873f0e7c974c5990a96165c35386a501163e447ae81d51d350e7e352869f0d4e165c2a585930a8a15242cc92e925da14bc1cf505986320e0a1cfc3f31f623f841cf8fb10cb63d741f9803d02ea1d2c82c8a992062022c74d503187763f121cfcf5d1fc23e4401e921920620e7a976ca25145a16ec7ee52e98d3e15149718599145d444626391110a094b8e1a486daa5c303e41b18dd4a5bf132c0a051299b3a44a40a352dd96b244a4342481584ce205296dc4d7066a0d7c27a87c30f8a1f344078ff50e164a2c368837d0ce2195416a86b8a5b30d2467352d78902053a946c7b10cb64a32968c33902654b361b4864e992b))) (q (q (ReplayFast.packedGroup 6 0xf6c62940078ad615fc3eb90a1000e46121eec56b0ce20f641c482c100ae12842538dfb1b4611cc29a83dd0aa215546ff8e030c3e1694324857f0fb21f5c3c190a102ba1ef46ad86b9248a344a1eec5350582015c36584ab0d92128424c86c50d8e129c0b1852d07ba37fc62285e10df60fcc01b862723a20e6a1eec61f0b4a20844ed89c90ce634721ecc47b07b20f742b1854b00ae1b2c36481630b1e14b425084a70ce211cc43384691a2620c40e281db1ab641d46c0456388f60f641ee854b00ae1b2c36481630b1e14b470286a71b02076c41841c9839244d223dc3dd0ac6015c2a5840305821b2c19386c9063a058c2c389050a5a15cc122847b1ae5161e2c385730c4b07146b945878a960b0436586c902c62d422b1c0570a96100c719447b846e2d521eec05718b20f7465284a100ae152c2018d6c8817163c296440988120efc1dd8d9e881330fc1db8c34880715c492642c185820ed49168754874f015c2558499081a311420541e583ca30ec1dc8c3485830ed40f3c0570115062e02b840912c1062602b8327062a06240c785510459019e21c885480af015c6ee405b896e4b6a02bc06718b2015c02d81e71c39015e02d81b90d961b242b083c103160e3c2ab90bf07621b2c362910d0b0e187431890731bda015c710418b8782017402d81e30372062c6bb88ff00621f920c5c05d03722e4c0c58db30232045c66a90531a11062e0dc83c10ac20174160405b80ce06e41d3894700b630b40c58d4f1aa6356c20186a91add100e6ad86af1ad60f1c3f387d90fae40dc850899d0f7a333c68083cd809a48c20c5c05b1aa6016c0dc83a7128e019c6168d5b0aae062c6ab83cd080624c4635875f1ac5062e3578d6b0a660f0402e87ff00a218945d28d670fae1f742ba90a10e2a35bc3de807d1a0200b49188cce80b7251c1d3806700b60bec23d8c35031642c461f875d1885062e02d8067128e062c3eb8c3b00d2065a23dc05b00ce0e9c4a3818b0fae1de44cc8c1f037230ec0349103189e11ec2ba8c5521da309403887d9206e14d41dc874f1886033c3578c230802314a23dc06703721ffc5c98c3488030ee44ce42a38d961b1430e86310c5a30fc02b8c4a8317016c033818b186a155c4a3856303721b2c36282a3221a161c625861d0c6217842008c3e8547016c033818b186a0e9c4a3856303720ed415185810a66314c3578c42854718c43168c3f1262312a0c5c06700b6251c0dc88ff1875016e4a3818b05460f0402d847a8547370c0c587790fae251c2b183a703721abc3ef82a30fda0bec3ae47ed9b7a0f2492847df874e1abc0c587790fae251c2b187cf0372366c1e385848317251c1d3818b07920f1c1e08dc305f636f46cd875d911e10260288327062a1f7a151c5331ba5062e1d382a3128e062c204875d03161f5c8de8d9a8ebb251c0c584090fba1c54018839e88131f3c0dc875c85471b2436282952425062e02d89470ac60e9c0dc9103162a10246f6863103160a541498e2b19da14cc016858322f20e7a0c5c05b2206266465c85632312373c91d82a31916062c7108b470fae428409f80fd1a3e01c402d818b012a38848328b47019e1f746768715005a01f2204cb15128e26643ff81b90ac6016c8c483a70aea2d948c382a30fda2e0c5b187e708122e6c0c591b918f52e6e8dc8de88813155c36586c5052a05e47128c8f081217a25c1c9470372016c58a917f16c91fb602d82a3055232fc6f98c930c6201f40168cf30526062c7f28b470fae428409f846701fa1fb46914b658ffe15d44cc8cab1bae36f487686311a1a48ec038805b054601f463b802d012a496466c4b638c5a2d1a58ac7ff00a2418a3efd24b0fbe08b24a3c3a703e238721d3c067074e07fa3f6c07120cd0e9e2c883a68eab03fc6ee43a782c6152c3aa8d950d961b243ff852d1bba0c741918db907761fb416583a70b4225cc1578d72874f35bc0dc8327063a16742d083a7048a38bc11b89468fdb1a94704475580ce31621d8c3c100ba45fa1d6c02b005a318a1d3c6cb0d8e186c118816e83df0ff41cd41e587820f1c6cd4197a142461207fcdb907763162033c06701fe0ed49168ddd077236e207fc06701fe0ed4021909a81ff07cc0f28d5f03de361468b82ad063a0c9c0dc804300ce0ed46e3832305921eec8cb8243196208d458a87550f1615bc03491ac80cf07cc0338dc700ce07cc5b281e5237a357a033cb6521421de40f781b901fe019c0cb90c71a19065e2b191ff218e35ea033c1e501fe2d948508d0116c6354c03383ae81ff07945b181b916ca1de407f8197133206648c48231074e42840dc87792206462415481990462266425586c90942126436384a7075a1a742ba87f120bd0eb623383b10fe232aa1d3c2a903de0e9c3f88ca2874f06e45b2877921961fc465f419781fe07945b290a1075e354a07fcb83000206e40f281ef16ca0e9c3ec90370ef20eb40348b9d0fda065c11b8dcf0aea1ffc6cd841b01fe2e6c1f991cd2282372c63b822521ed065e0dc819705521fc23f6c3270d920c743638231048a065c2ba82a90d3a11c46e143ad83ca07bc5c181b903e62d941d387d9206e4284193831d075a09140368043010a15d43ff8d4f1aa6018c64f80010d961b243638163083648045cd8471239a1a7456f8d63004a154434143ad9aa6) (ReplayFast.packedGroup 6 0xf3436586c90d8a37fc6fd85e10b16166c482852c879b015c25584a10932129c5d58dff188a1bea0f3c13f02ee001c160805703ce15f41f08b6908b6380a0f3c13f02ee001c1d382c100ae11ec1e6845b16d224341f183e109de079a0bbc13f000e0e9c160805707ba106c23d83cd0a7e116c5b4890d09de38340f3817689df015c36586c90d8a058c6228551190614b42c685e088f7036402b83150932026c1fc814116ea038456b441b8ac2106c31885ae883704fc1ee8057079a116c51343dd8d5638745d58e2700ae311464b43dba17e49c21ecc5610c5643ca1e6c0571c4a311464741778582015c0bb8c451896017401885f9225d07be484840a827f04fc0c1c0071bed057601b81ee827f33ec00383a70d961b1409f83f707f205742a5818303ce1784319927083cf152c16080570d961b240b181e70a5a15cc2b88d63057b478c71041e7920a0f7c6ff418380ae152c16086cb0d92058c0bb8c45189600c42b48e210ae220c429641778a960b0436586c51836321c01885e10c6615a4645415d87f20fdc0ae817703ce060c6418c1b00ba306447f418380ae31146c48c4b022e447468d417780ae013400383e502ee41f4075417787f2015c026808300aa04e45c98c8282bb015c921800705821b140e682930aa2389415e818307c904fe67d8007074e015c48482c116ce013436586c902c6046c1f2854b0815046e25584a1174e020a06dd1c71a11001e1608057000e0f740ae811b02ee368c6c081dd1b023814299856123761f643eb90370ef24284200852f19c2310c06d8d5b209647f468940db80d21e1c0cd813f1a260aa423380da82ef046c0ae82c102ee0f6c1e68c590ac246ec3eb90a10a5e36e21e6c17707b60f741ec8d6082ef046c1ee83d91b2a05dc0e58d6109de35ca0bbc503000e0b0402b86c50d8e2dc45b98b6d096e193c1b58b0282bb001c1ec815d1bf638543508e1882bb057429a8db882bb0f7402b83cd0fae1de48508e0908f6363c6d9841b0a5e314c0bb8d210f7605746b5452f8ac22e3223dc0070d4238f21e6ce090ac20f74160847b0b0a0f7400383cd0d4236421e6c05703c2072c1e684ef0d423152277c05702b911ee1608d8f0b0a106e0f081cb18a611ec6b543dd800e38f43548e08879b479c61642bd96e22da432d8b568307010c1499154800f0f64003861d07ba0af41e68dfb03060f9a1e6c2bd07ba001c30e856b07b20b0435783db1b72106c6238c530a6a15fc3ec87d7206e428420087bd18460f34612441b800e36e41ec8e1d00ba15ac160853522fe160a15ec3dd000e18742b583d90582015c15e86af0836369c3e7857f0fae42843de8d0902ee158c61a441b8d5e15ac1608057083605dc27785350a5e0f342c38c530b061f5c85086e48b07187416081df0b051b962b585628b0f14d430e856b08b615fc3eb90a11846158e4948467244914be1608a9689df0f6420d86af0582385454b845b079a339220dc4a10ce2129c23e9224857b0f74003861d0ce20f6416080570942129c6fd84730306310c15e8d1308d2077c5b542bd9b46001c30e83d91bf60f740c18c430582015c0ef84a10ce2129c239856b0d8e43cc5b98b6b0fae19ec3bc912516be0af46ad43dd87b20f7433886ba87bb046c6dc800707b213bc29a861d0ad60b046ca83dd0afe1f5c85087bd08363582277c61d0ad60b0402b90f30fae42843de84ef1a0a05dc5c68c3089df0b042b5861d21e61f5c85087bd0a6a0f7420d8b8d18b1106e02b8177083511ee1ed8aee8837057468043dd80d21ff20c1c0431b4614d42b582c1011a380c2bf87d90fae40dc85084010f7a33849188d1282ef010c1ed82d0800f001c2b583d9058238747198db90a6a05dc713862d0afe1f5c850841b230a018c66141778a6a0b0402b86cb0d8a31142a885e11f46325c1f98213006e0e6c3c0871d02ee106c66140078236189c1ec80070a22046c2b586710582015c0c187cf0d6a15fc3ec9037039a38e46dc840119f50736026921c83070f6400385110236382433885ed0af615ac16080570d961b1492186af1b7233ec29a803b0afe1f643eb903721420e6c3de83f31a4e178403a8e2707fa325c0b88d6124ae31620aec04307b6469208dc3d91c39001e1ec86cb0d92058c1ee80070a5a0c840ae8e1d0d5e015c1ec81830026046a0aec05702c61b24365852d0026063c19083d902ba0734160862713460f6c62c41cd80ae11ec3138913039a0bbc0da8d7288f7015c1ec807903073584313891282bb015c009818f04ee0b046d38e150c9231b4672829302363584418411b87b60222003c551000e188c1ec86271c19001e1ec85550aa214bc2b582c100ae001c7068dab1c4a15fc3ec87d7206e428420087bd227a33a468d8cb5019e01c456f841508ce24a4625400787b20f742aa852f0ad60e2416080570b4a001c6d38db30afe19243ec87d70f0642840ae89a112221ef46a783db1a1249146b0400787b20f742aa8671085a0b0402b84a1094e001c23e80f50ce21b14363848309021ad46038c0516de2fec60182d5248a1b9425e84ef1ae6387471c87c7039a116c08d40078aaa14bc1ee83d90582015c70e85a50ad60e24363857f0fae42843f587bd227a001c37c86491a4232f4038847b0ce6301c0c18b8507b608c462981b3039a35aa23dcbff1252)) (q (ReplayFast.packedGroup 6 0x56e42a8341098a062c0ee815b090612144e389bf08a23714070815d8e621e9c22f415b831613140f3815b02b9079e0c584c503ce05763e2848302b9079e216838f0e5e3fd40bb41dd90c621540c584c502361f140ee848310da05760ae84f283bb12140c541cb86be0df20c5c42d03130e3c1f083e30307006c00985a1010505de2868af1013616dc20787c11359057626a886682b70d043978ff51a5614320a8c59f010504fe80f8af082371cbc7fa8d9d08b63fe206dc65501b23222052c38f1b6e36e427e900a813b0d1c81588d1212a25ca046c5110a36179203ecdef2275017607180df15b1015e5ad80e115a5014619f85bd096e1b4a021c5ab22161782016d039252a13240a8400789922d3a001c007005a378400180510aae4182016c0071bee062c001402b8682404c578400781b6377421686cb00060e3c364855707b6000c3ff85570056001c1518629188e15c462740078056001c16080570c6218a40168e211ace010c62280a5023500b600187ff0582015c2b88e0d1abe31140528c8280570b0400187ff005600b4003855b00ae01742b885751c1a357c62281c5011a42ca02ec05d00061ffc2ad82c100fa357c6b383af0f121e8457083f31ab60f4c82d407d800e000c2ab805712c20b0436586c902c607148f18e211c2205dc82d85d916dd00b62168183188d00ae160802d005630b462781c723c500ae0038057058201740ef809d247601f4015811b188a0af208dd1e31915027600380571ac6359c62287d318d500b62be800700061ffc02b82c10aea027402e81df005a358c622808d247900b6001805d0ffe15d4003802d00ba0b0408d839e805b15f400185570582015c016808d188a3f946748807039a362208dc2c1230d023600185570582015c01583ad039a023204ec0030ffe15d402b909f058230b462a81c700d2201c618829518a646fc3f34007885a000c3ff855b058212ac2508007013a036c623862b0a6230ec2108577185a071c8f740db885a000c02b805102350276001842d03061ffa046cc8318d6324c9448c6e808707146b34007800e01e421680030ffe02342b88042811b0fa40464007800e18ac02b81df013a28b2003c057000602743ff80430aea15dc04683d3000e0b043638dc71abe386431781c5170a2e0433d9112813b000c04685b721261fe2046d22d0005010e2169270800f000c91680030ff211fc02b8961095612642db842d082202bc0a740039bba0b0402b8007027e036c00181e71bca158429a808d1be2010c6f481ef013a31ec2f5815b0526337420090370fb218b42bf415b83ba35f204ec007074e04fc06d800303ce37940468df1008607bc6f485350ac20b0402b84ab0942057481b87d9031249841498d7d0396355c0ad809d1bd9062629a815d206e1f641fe8df10d8a337422d8ba3181a16f42bf40438582015c622855103be07740e38c3f1afa355c0219149039a06246f983d919b907be10980db000e000c0f38de50a6a0b046f481ef1bda169430f83cd18f60ff463f815c879b000c00381e71bca04fc02b804903be071c61f8d5700de020a0f7c003000e37a409f80db03ce379429a85610582015c0ef81dd038e18b461f8d7d1aae45242bb8df3248a343c2bf91070f7902360ef81dd187e02346be41e7800e49c400180070a9604fc02b86cb0d92058c2b8852d00261b2c3648571064212ac250842320d6355c0e28083187d000e06d813f000e0e9c16080570d9612ac36484a10d8e058c1e681ef0a9615c4190852d002647d41ee80030c36108c83581e71ac607140418c4a83cf0c7436383f7137634fc46b4003864e0c5430e822d03ce0fdc0018cc320d618948a68c5883cf079c8358d63038a453462543dd8d961b1431985e083df036c02b81ef07ee0fe423d8e0d188a320a0f7c007074e0b0402b840b07ba11ec70681e70c5e2fe40f783e488170f340038057081610a46228c83082a106c62e44298c3a0f3406d813f0582015c23d8e0d000632c48358d5f038a07bc62340038a76018c21b91db0f3e1e740018429206e428439087530186142c12685c288f70f3400384ab0942108c20dc13f00ae41ac20d81df03de30b220dc1c7027d105625584a1173d102e06d861d058238742b0853515f10f7636586c522e10f6613b8c8081b7036c1e6c00724e1036e1e6805701b6369c2a586c90d9615c48358d4f064204fc0e2841518690f3600381e789564ab206dc0071b3e04fc160856101b6329c0f3878b0fba0b040ee81df0c6235dc61a808d0f9e15fa06dc561000e367c09f82c100ae07740ef81c70c6235dc61a8d4f008601ac04691310f9e36d42bf87d721421ef406d41ef80d610520f3c063230904fe09f8db8830715c493841778b36244c205413f800e0e9c16080570d961b240b18177027e152c0c183f703de2d9a09fc177027e00ec00383a70582015c36281e70aaa0f342b083d91be2116c5bf8b750b7645ba1ecd1cd20520f621e6cde51c2a0fdc22d8b7483cf05dc29d813f0076001c1d383890582015c36586c90d8a1b1c0b181e7079a37941fb8b791212241c5bd839b16ee16e4296877d0c42156c3bc8e110df242fc2ba8d5f1c3219d489243cd83ce05dc00383a700ae060c1fb862b16ed079e0bb85b7000e19120bbc0071bee001c1d382c100ae058c0bb81e70aaa) (ReplayFast.packedGroup 6 0x133c057840c8313060c43683d90bda0e3c15c818903ba276c4d3899707c2168412f891a83bb1ff40c1886d03ba0f641c992a306d6205c39f8799028e03d493487f90d0a267a3fcc36b030621b40ee8149017a3fa41c9814701ea49a43fc898f253e27223fcc38f07c216841f1818310da07743f487f900360e441c7914d08191ff61ec838f11d6234446783e10b42097c45e4189830621b40ee82b907b206244d387a111a20dac9518c15102e12e439f809d11411fe60c1886d09ae0e4c46b836b028e03d49348685135d1fbe292851707220e3c81e840d081e1fb626685e28fd706cc60a836b10591f7e3ef88728fcb046476f47df886621723eec33518551f4e94f8ff325dd1f3e25b92e08f970d0c49147bd896206cc094900a857320b426c87bd09d6473c1b88e1b045e092c33882b906ce2124433909501f21a447f8848b20990ae627591cf045e19c408883710496386c3de882d09b20ae44a789451fe203ec1b187c309e2122c34847bd885a1eea15cc37118ea044415c47bb89d6006c1c88021215610823d0c873086a21523cfd2f508664bb23cec38f0f3a3a3c1dc83c11cf11e761c78f97075e3ee23c4c391071e18dc31992468ebf13ac3af47299b8a0384394478781f637523afd2af00360e44010875e8f0342341be477d87322e223afc607019610aa108c21111091d562cf80848e2f12dc25a89b682e7038c0b9453387b21d5442a42258252133c8054211823623ba0d9c4b9096a228a04bc6fb012e0e640d982110a2e004c67f819105fa1e02108c6fb012e46640d9c0210a4a0e6410881b3044a4794299422592560d5409486c5051a0892299c35502521b14012852904ea08961bf832a8367006c94a801309a224ac1cc80830a3e06cc1aa8025071e33fc0778141080e08946d487170d560f8a112c8f911f6094448940978df64a54268835502521b142928517004a14a42f285330282025c112875f205609d4195837f0f021df441847818036147c82480131c7637f23bec83d04aa21ca3afd29506aa13440a0822502521d341bf8dc08e9b33041c145338df64a5429285170bca24ac1aa8139004a004c077874d052e14ca37dc35509a21bec0a08025002633fc07745d58baa4a523aec0b50e39156e266855a8eab166c3f747538d8e45aa393d29f01f638c2390c2e506f91c7607781408ac70e441c785d90ac51c562eb92a88e27175c30246fb8026008496c80b50df3175c94a46e586aa050233ac2eb23c117ae1a185ea8c8f0d3c150462b84d20dd46f346258d5607f2310c6c50252134480545f9a02204ca2f5c26905d60a822e1c8a31166149428b8013071e008405c85e911160c242e0880b1f6a3b143cc83f909ed16e619a8d068b5f09a4175858d86da0b222bfc59b0c8915de450899b0142249a189c11b01c227020e0c36924f503ae0128013071e07048058129062636dc36e80eb19ee116c4e0811b11510706704838f1b72000c18a8323004a004c2bf845b0aee33ec077829f0006351c6ee838f1b72147c00d82ef0d620bec70e81b503822f1a2c3c35f0c9d15fe2bf8e088b0b0ed42c1cddd071e006c009808501fd15fe0018d47062a0c8c28f801b0aee259c14f82ef0d620bec70e890d036a07060e08d728aef000c6a38025002609dc14180ef19f515a61c883931c6e38e42574563899e02bc20941dd89a6135c26c84d503b9156e1c8838f2565142e41692a310fd12ae08d88b8830712ac21f838f07c6060c28540059336268c292851707220e4c4d285e10b76001471384ae8aaf006c00990cd00a514ce82c82268a631394282452f93760c2449f450b871e12ac27ec43f07c113be0018d3d1c1a388457f8c8689570f6442a448f8992132c23dc9a50236228221bc66f0d7910a621489b50b8224da214c5bb0b7a24b220dc26721751056413840b823621e2200c36f215d030e39380c287e3086c0304077843601da1ecc013076a006c04283d887bb13ac11743db8236228a1ecc38f0f950f4e949906c879b0db41c191e5068622cc3d88894875b13641b183f0874f131c969439f8b4a31fa0bbc4e318bd046e08d8177014b02941c88393073e0a8c27d84ff076e37646ee84ae873f38247038391071e0e4c323850109fa12ba052c38f014a10b432382bd871e13ec27f8db91b6e402a0bbc11b074e05dc1e283b7073e3a2a0bbc3a7057a05dc15e811b076a006c1d6914b079a0eec74b43cd857a3f021d7c3c71b0d0eb615e811b004a006c009838f004226fc1cb89b1081e16dc0f7cd4915e105de1c784f70f8a1cbc7fa81ef02ed0e9e15e838f1f560e3c7cf811b076a0e3c1df82c11d010e7e1da82c0827f04fc6ce42bd857a218a160c01b0026021215ec42d10da13dc3e2872f0f810ae64a288c51866092c4a7429386862bb20adc4c50ee22bc208dc11b10da056c14982a38a0613ec27f8df51bee402a149c15b052614047e742939c12381c271900a83cf1954644418b84ce0ae208dc15b09ee062c08d8855071e1f143978ff50a1a2bc404d85b71899062e0c581e70f8a07be3978ff50a1a0ff457841e782b613da0eec39311c21c4c47a411b82b613dc0c587c5023626b20c5c15b10aa02940c5844110da079c0ee88728317056c0c541e7887221720eec341098a2b6c61585bb091e1dc2052c18b0a0202920c5c38f1f55))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ba151c013004202d20f2c5250d8a145c2f4816f1c4d060e25b833f02ef1c1436940a5800249c2031c001082a05da002d27f1eb50006000886d05e2052c0028063000221b417884cb02520f6c8058183071e36e46ee8df7076e12144c3400580c6000443682f1099604a41ed900b000a112c0f2898680c70aec1af806307b6000443682f10996060c2f68503014a0a8c15e80eb0caa0e9c401880f07264a8c23f88d0874f0cd43678d030b6e0fdc25e83a713590f6e000886d09f6060a1e6c4bd08a2038c946406385e200044368183079a000443681830902121427d89cd134a000443682f1099604a4012801b00260e3c80581e511de042c04280fb00c50796002801b00260e3c31b808503c90f3627d862081d703ac2b442f1800221b417884c7000a11241d385d9071e0e4481e840c85e30f3420582f107b626da20ac503030510260e881bb03a639a2178c827079a000443681830a4a145c009838f004213fc27d80b3081217a47a6900b05e2028441b42f1871e0bc464383f718e5102e000886d08860012204c01b00a6402c18a83270006089a1e6c00110da060c27d84ff000a006c00980210d8a49cc80580b900a50e4e95186e909b62382189cf49038a395a178c1830a06060c63c8c7b09fe13ec80542c1804a004c010835509a233fc37c875c800317b415d800500022174305883d06d212d493d42bb800a1d7c43f4241937614bc49f89e115ba4a5445c4199868619d20cbc21b1d61000612083f3000a18741c8838f05821e2426782bb248e10347d58fc11fa606642b0853505163d6c62281b921e648143eb8001032d0b06002877d048200143af85ed0956135c16084b9182a13d418087c50e5e0c4c09942c1800a1d7c25584d7048217b445984b7182a13d41af83650f8a227c44d8ff511520bcc1e642bb887a00120f8ce8103e23a2a145c535007a074c9024241800a0e441c7842d0ab609049238414848300142ec85b7085a156c3af887f10f209044098ff5096e1b4c19f88368483135c00285ed25461ba41b4860b118907c61dc8e9c8313149428b87ed0bc905be21489d7127616fc4db413d91f224243bd891680cf08241bb86c70a4a145c01280130a520d142ab822d044e0cac2db85e107260bc462b818e800b019c3fc800480cf001403385030f7500162f68067027a001443f882d06d605bc436850b102e1cfc3cc84f70d0a1e84241886682df20b4012801b00260e3c27184c7074e121424085b710aa0214433810b01f600a4805806388123432002c51f0a4a186c09e80670722062403184e308460904002801b00261214042885510e62174218879c800b155c28f85170036004c00283b50b461ac404281f7000605ba002c485091e00120b7c4ff2015018e0c4813d0a3e149430d85ed00c621b429285170bc21f7c6fb8df509ee20840aa82090a2e004c1b78345070608a414581f1031d018e43687df00c501de1b5927a80c701dc0c485250a2e178428f861b027a0e3c7d58fc11fa63f5c29a806302de3dc2031c56104823b3c031862d223105be7e08231038e05ba03bc18910da149428b85e1027a0aec03b8199871e3eac7e083b91fa501de1da813d0a3e149430d823100ce145c1c785a30d4a06e47d58fc11fb23f5c1dd856b1d2e07b40f98f711eb601a403b8198857710d421789b483674b0495f41898a4a147c0c484e310da107c27384d30946124c30d813d00ce17b429285170576102c1a983550bca06cc36c86a10581102e36e86a11cbe0b0215dc6c50a4a147c28b8025003614a41b7834925521794104832b0706090c15d82f103690b0627987c31fe2203c20589db13760b042198fc0881749ec95187bc8583276c4cb89bb11ea274427c843308d23f62108c34f251d0626362855720161324310814e827b019c281841908f604f41da82c1089a0624112886d085a0e4427b87c309564b14108418980ce0e3c266900b171e20746248756827b21b420c842d027a13dc3f587c2827b11ec292851f0832186c2f68439027a10e4436842d0a4a145c27b87c30f8a203c7fa81890bc2102c09483472016208409d9016881712ac20584d70dd222c445188b3060230aa0c4c86d09ee1f0c407862110fe135c374830110c621b427b87c50e5e3714413413d88f621b420c842d0a3e149430d85ed09ee1f0c3e2880f1fea04f43108156827b21b40c4842d0a4a145c2f08157111e04a4805813b027a405c297842909ae1ba418086d288f710642f6847b10d9160e1da82c103c911ee36285250a2e160c2c2847b0872178420588070b85160e21687fd0872160c3ff47fd8d8a149428b85e1111507960f28b608fd70e444d392c511a11ef61af88ce83131ef43628716826b0cf410e813480cf1fac0c483d900cd1fae0c1886d05721ff40c485ed10fe060c436842d0fd512ae25589e08ffb0624216818310da0f642f685250a3e145c09487fd0c36106431087ff0bc22254805813b027a13dc80b8820912b060c43681890ffa106431085ed07b214943ff85170bc210b4445488f932649d44f0488b8e2e201c41084f5110b135c26c88f490431f0c3e2880f1fea2304951852f13c1201e0018327062a08a23ffc621085a10e411289a3134a269c18a83270006135c3818927015e089a3fec1830ff30ae4436439386920e0a0eec391071e) (ReplayFast.packedGroup 6 0xc40318ebb07ee3ada031c3fb07fa3e82018cfcd1d820fe47d7401384d23342000c00100c621b2000c013109e000415c887e800313b4000838506be206c0188879096e0cd4387927b0c9e1f143e686710aca3fd43858d030da616e41be86550c9216dc31185a50a720b5417282e910e61e0c42188310fee14f42ce867d014a18fc35c8467088e121a018c031104e135c00080cb10e6095c12e825f107a20dc4188067227e13dc42487c31fe2425441640cb86aa339c1604067885a1be40ee87de807b12e4387908d003500c6276801323210096197872080431394376401b8666072a009c0310026006c413811b073221e200dc013105a00f4439803100c621b41c8838f0252133c05781dd0ea6104c216887f0bbe0dac43c84b70cca1c7c41e40138026018c436885d096a00f43ef882d0062006c010818d019600940eb401380c621b442e84b5007a1f7c41680310036004c01080b3031a032c03381d78cca21fa0c6c06310da217425a803d0fbe21cc01880010722410c215883d09d60d9c38f887e83130dac967868481331f0c27b4025800200c404b820920860dbc094803d068a147c012801b0a521b1c3dd84eb216a0cac8058621013209d40c485a7036906262928517080a178201dc36d007505c6175906c82df135c5c8409d86d21c7a04bc36f204100f600d851f00620d14815803d20920004009809705fa1674321921503fd025e00d851f00620d14815803d2092018c43680010026020c04b814f0ac61be438b809d0c8636a42168903117a03e41d6409d8a3e1494018803d0a52145c1a28063029e481c00d902b004a0424436875f110a1be42b187170002166c93784f50f863fc404e83d9006a463c24340978036004c041851f00620d14815803d2092145c17c818f106214cc35880659a1610240ef8f5e807b00c41a2902b0002147c1b78209220231a2018c03d0062209a01ec0650f8a1cbc41b833d1b8a218a01dc2eb242100c601884d10df6149428b803b0bca4aa201dc0310c42134c031803d085a21b40eb84eb09ce121c1ec84f7134e23444cf87c306d603ec8b04031806200ec405879900cb018c436803d085a13da018c189006100ee29285170bd200c4031886d0ebe497401e842d1182136427a87c50e5e0904436925d085a136427a87c30722110404b92c48063018c436803d00620ae4032822510da10e401d84e7090e0f62032c17100c600f422683b50026008405a816f0a4a145c2f1851f004a006c1c781e505fa0bcc7628fb5031a020c0da8109006e3d8474f80650a8630720f2c36f068e0e0a04bc86d24ba134c27384f5090e1f141ec8ff5012d07861b5868483af10e401e4189887a00f20c1c2fd252105460f081d71cb904f684581cf03a606ec7b341238b361aea075c349043d025e493899b0612269201ec13d007a149428b8391071e03ac09187ef248e178c1a4801b071e24ac04b9101229a0f8c35583e4827b215409e83d901d600f4031886d0a4a145c1c8838f0fde1e842678347248e1e743ac85e2827b00f407581230036452a091c391071e10340c4840e81d703ac01e800100260e3c01080b10b1103ae01e8031044a134c1c8838f248e16dc96c806310da20dc0c18878810f12dc279403d80c621b4075926f01d6006c009838f027a05447dd8fa5007a021c0f2403d85fa0e3c09e81511f4a3eec01e80eb024607b40f24123827a05447c6838f1f4a0a2c7ad8543037200047ea8fbb1ede01a415191030ea2415492d81231d790a8e1c7813d02a23e947dd80eb03c90a2e09e81511f760e3c7d2803d01d6247c0f2ce91077621520a8c0eb007a149428b85e50bd21bec0a883d90692000435584970db905460098021017215dc75f403d8a4a145c0a8803d0bc9054609e80eb071e3eec7d28fd10772215209ec5b7000219042db8001027a05ba091d0f7084903ae2928517024617940758001027a149428b85e502a105c641b887304a220f20a8c16f1fad048e01e8123002603ac28b859f031a3d6c009802101724b9475f413d892e4aa2091c06310da1d7c07583b50002149428b8013071e008437d85e9016a05441f2859f031a3d6c09e81d11d2638fc73c8e910a76048a0a8c0130036054401e413d827a135c48d40eb8002109405e8391084213ac269806310da1f7c41681710df61c5c075417180c6053a075cb9509e60dac3e289e11fea14ba01ec0010c8500c600092710d8a1b1c03180eb00620f64436803d007710b421c8927134a00ec4d3403d8d8a03ac29285170bc600f401883d900020a8c0b784ee81d7110421e803107b21b144d28927007a149428b85e90546266c2e082ba814b217443c85c1106d00f618a84a1063a126407586ad070500ee26b8703134500c6250849900621aac075403183ca029436285250a2e00c421e85e2806307941f980a509320e441c78413007a160c1f9800300020e3c0188daf1a5e369c30f821b126e111c49340318006000401d80311b9e34cc30f855d051500ee29d80031c2234e43118a9904360e7a018c01b0ac214ec001862d051600c490281b903be05c46144031800600c401d8c29233e332a01ec00300020e3c6e58e211a7a36ac706862703a6159c01e8543077248120f2c1e50002149436285170bd218f418a831d0d620e0a15dc38f1b56372c0008e0d0772)) (q (ReplayFast.packedGroup 6 0x8c0b482c8884f0044011816902c63572164c2c9059747ac165439f8d2e0e7a211c19d20d9107e56a8a3d148a16ec52344198832393c79481191db9106620c8e45022e3bda20cc115022639c220ac2490396090a209c36f06860e0a207c8811a7e22d2205c015001602ca03fc4e700fd10264d48146880b177c61e43fd8d8212f43b64247848e109407a85ed19a503ce07986f087f7135415c43db8bbe30e21ecc65512550c8695d83210d090ec6343866106220e7a1d6d18b08c10e9e1af8024874b139411743a1866617e400d439f89d21bb21cac32f098a449a1c9c4d1252a24ac1688e00872310fc8b4438f9c62051a1c2c3971e050cf627284c90de203cc37943279b9a3712191c0fb1b150c863d3873c8623184c306813085e3127487342d38a360bbc134851d0a2206d2168c353185e468481c85cd026103ce2ba90390b5603ca160c6890ec10af62b89182857712142cd86b2857312cc27942b18b3a190a145c4df051502ae1d080ab08190a8e2868af1013616dc24d428b86d63fc44078b4d0dd202f42f6842684d7114426a846a84170c8c362831500060a7433740018002082a130c0011ff9090600091d684470004111423d80023a0a112c0010c21083e000860e83d300042fe41e580020e520eec0010d25031e00080c683af000410741d3800233ba0e8c00104c1073e00087848397000440241c9800217220dac001184d06b600085fe83470004341419b800219b20c6c001217d05de00086de81e700040794131800214b2013c001004d04b61a1874c821f13a434386ec81ff12dc26b8176814712f4946409f808a0e92044d1d5059a06ba040c04f21e9016616f8d1080af01bc0f6916c806b06ec0e88c2c805f00d470e802f0d62382202ac47d0d5211d201ace09005e1aa46ee803518b20f040018d4700ae14dc1d890e4806b38f402b802f00b2466c6ee8d7300da00bc02b80031a8e00d402a8db92296325c8f8925e80ab01b40018d470a6e43f471c87e70e9e1f64067905500aa33ea01acddd077200d46dc40599c7a37740018d47064e0c54250831d0646129c693847d08d201646b982d30f7e0ad41dc83bd1b7237dc04082291c4e086c5cc40599bba00bc0f4806f16d602241dc80451b71015e00181d31a8d01560018d4701461abc71c4035808a426a017cd95006a316402c8e1d00aa37740018d470a6e075401783c121ca1f647049055025901560018d4700b2387429b805700aa365401a8c5903aa38f42af8ddd0782439408b81190fae349c67d90a1019e043c49440599c1201643528e3c80b3000402b80551b2a000c6a3803518b2075401786cb0646129c3558e3924321d0c3bc81c91ae605942b990f90369015e6ee800100ae059401a8d950006351c36583270d920c5419180591c3a15cc29685470a9215147a58e3901fe389c114827d04362e2a02ccd95006a316404f8058825b06340ba409f8ac2000c6a38537006a31641e080551b2a075487281190fae33ec85080cf129624a202bc2a91b2a000c6a3803518b20754017831d064635cc09682ca80ab36540018d47006a31640ea802f00aa0aa402b809f1ae604b66ee91250ea2415490c8e391c121a7c0c690691c39027e02a8d950006351c01a8c5903aa00bc36586c9034606b46ee8321013e38741e092e6813f36540018d47006a31640ea83150646151c2a48f4b1c7203fc13e8b5680af0c7419182cb00ea0b3202acd95006a316402a807500b101566ee8d730ade015471e8d950006351c01a8c5903aa00bc36486c71c121a8471c92190e861de452791ff1a4e01c42388cc30d3a08f42ba8e3280ab35cc02a8d950006351c01a8c5903aa00bc15790cb0ea2415490c8e391bba015c8894059822e349a02bcff701fd00d66ca80031a8e0c9c250831d0646129c0e7805700d601bc0368cc3048635cc6ee8d27059208d415680351c7a11f42348bb080af000c6a38d95039e0c5418e84990646382402c812d013e1a9435582cb059a0a7c0f682d122da00fc67d814100ad04b60018d4704fa1aac71c409f80b238240018d471b2a073c18a83230d5638e414f809f22da1fec67d91631b71027e00086a51c7a1b2c19184a703da43e438c8d7280b3000470480031a8e36540e786c9062a1b1c1918e1d025a37742b0818d02621a8404f8bc7053e37dc6dc8631077a01640228bcb12be35cc2bc86450d3a171c87f418d8006351c13e86a11c7104c60008e1d1c1204b46ee85610006351c6ca81cf062a0c8c350809f178e0a7c6fb8db90c620ef40228bcb12be19143c290fe825b387470480031a8e36540e78315063a0e0c1918e3d0d6a43f46dc8131059a04b40018d4704ee09ec67d804121ad04c687e8db90006351c0e783270d920c54362813119f601040c682770cde03bc2a680cf1c4e08a4693821b05620b945cb418d800604b46a341318006351c0e7827b025b2f1c6ee409f8006351c29b81cf013e41543ec858111fe18b46dc80811c4d027e0018d47212e457c67d403580062d4c5d78035036d01660018d470a6e1b243638ddd00d2027c71985750336016415491c11a4d046e17287d28197038409840bf800208b41148095208902960008373041209a4802826b025a0c9483d8027245e438202ec31f06220a7202bc05d00ad019e00080bf00a5018e00790ee8063) (ReplayFast.packedGroup 6 0xd2140c16702c6106c14080828837059c0b18349044e014a1c0c333098604ca193c5f119a50c563f1895c85230d2c148430585da108a148c16902c60a7c06d829c850f139495742798ee63fc44078186847310a41829132846f136484a421b9bbe0df210ac333064d061e5a681872545065e74d8f4702263c52078c053029a03c410d82ed108a20cc029884b042a19540cb88750b721dcc3ba8ff11fea4b1c24490951051065e02980f10436085414882970022007c0cb421b80a600d40aa421581e20bec01a82f505aa014c41f884502ae099c49588752266217a0cbc4d1028202d46738082827b0ddc06ec16502ce0372078d2332236014c0088019010a167c04140b989a21b92041c84b106609744374053832e02e417c8053061a05a40b1829f0022006404180f10d560e0441740f181720be40b28163027a20ba05cc8290172014c1b8887a817302e4029836f01e2065c419824d105d065e17e847a81e324741b6836f12862504361812701f203c40acc73b207503c61b6836f12860b6c133833706ae1d8c14386fe8173014c1b7836d06e20d5c05c80f1127227744b588ed12fe086c4aa40f181e2014c1b7836d06e20d5c3608197024e13640ac896f127a260c4ac833b040a099c37f873b212905660cb805306de05644a0836d06de250c00c8023021203e416d837f1e5d0566078819709b212dc029836d06ae056400c8023042a1b9c95186490aca17cc41f8659021208dc40f87b70f0e1ee211bc165046e03e4791421d847208dc7644215832e014c1b68d411089065e463865b11b103c601a805306de0db41b8835712662754471897d12a2086c4b440b98caa24ac008801f00a60c3436e84cd017212c401180f106de0db41b88357042a065c4b7898311e225644dc88b513860cdc1338127040a499c05080e50e5a31843b5419780460044078821d118e256c4b188910142065c95e421d8d860cdc10e88d311b2232c461888124ce099c1028dd0843b0cdc3618127043a22944a68977135608142e8421d824e0cdc3618163043a250c4ba8897040a499c05080e50e5a09e4751421d824e0cdc361816304ce086c4468949217a0394050872d21d63a8a10dc267024e1b0c8d4873b1a590856029836d06e224f449088bf124a24bc44490bd032f35e4396405380a6087417e8197016223da0cbc053032e00d410e82fd05e60854058c16502c602c210ac6bf0d8a1b1c0b188fd122a24644878901067612dc1338365182e351c10a821b0ed6387a10ec053062a0e0a0cbc053062a248a058cd730376351a029c16702d202c41a480528163106c0588939068e22241a18921225624ba058c41b068e02c42178163043a065a217c0112501106e0b3816900a7014c195438182ca058c72c40b1805240641a38343104621d441f84c5210e2bc2029c0110032007c09480b100a50c4e0b38169068a49ac92a832a8597177c1a9926a856b0bf4671423385e6059400c802302d20db4165842e83b304bc0a64035907e008c00882b5029603a40ec801904660b541bf82fd07020bcc041882301be00d448a890b0836240201ac16502ce05a40b192eb065600d4665423380460044074801908f6020c24788a5110e08cc189448f8022006423d808301be20bc189c16502c60b9c18981bb1ddd11ee0b280110032058c71d911a88e3131496e444788963192217c16502d2163215ac2b510bd079e06f81e6879f138c1e7442784ce44ca15ac4270022008c07785190a560764337883f109621d432d842f056a23c4222c35f08510ad60b28ef30032008c160810911963b8407e82b511ba1a1c78b442f86ba10a621487b0884f038c41f423381c2038c44841d98466140c24280110032021442f851922ae008c077816502c610bc4af838501c2224449584270d5e1aac0ec88fc885f140c24280110032021428c915701c60e144284427890a004400c808502ca058c49586af0c490e161c284271e160f1477f442787760efc78043859c8639041db8e44846708cc94a8355107e1324008802301de0504060885f099245a4203839101c621641c28850846720fc008802301d2109c42f86c502ce05a40728cdf029a0d24195836d06fe08cc422442780460044074883f114a038c362816702d2337c0a6834906560db41bf8233112d0abe222850485030d4c113427b81ea40ea119c42704660abc01180190212231c07c8f2e84670abc0118011084e03a413d842f088e22741198d95203108ce13381650032008c0b1835706de0dc40848881111a22d409380f91a5a1b0c76b8f1f1e361cec1408232888f10bc157802304f605940b3801902d236541958447116a0ddc0848881111a03e478f8195110e095c88d859d115d111e1978d11110110be06f80230022109c07482af1df910a640682c98e160092157c023003204240118011084e03a413d816502ce05a4164842906560d5c16d82df12ba0dbc1b88941118e25bc07c84df1a5a3b5439f82af102e08dc3754429999e0ab466342c985b6109c217889084f7004400c80230252109c07482c9021210a413d88c7112203e4662842f81c2259213dc02300320b240848d9302ca058c217827b19fa0ab4694442f999a0ab46624429804600641648109002204a421380e91196225c4ad80df198a03ec66f92d712f50b2618d81650032))) (q (q (ReplayFast.packedGroup 6 0x1e6a0a0c35505a6139494a892b0a9a1b1426581290a1219841d7833d05a20c4c257845901a6050464282828a4b0e1c1c585248a5f13742499085253d14b6165852b8862214a0adc3870716056a169c37705a514a60ae88da8a4b0cd4260852485970b2c4154527899214120aec387071a12fc0ae45258b761dc4615415d81c205746e44521882a1ebc235451f898a0e1c1c680e102ba1f0228ec4850ded14660a588828a2f21340bb887c8a170d5416944ef8d0a26346e488aa89570e1c1c586230c520ffa165c2cb09920ff62428390859710fc16584ab090a21dc28b88650d82049c1c6838b09ba03ec1fe89c5114e13143b784910e5a0d8c160850a87fb1374093838d07160ff427745178d82132c0a5850509a613944e289cf132a12f407d835d092112ae165848510ee1b04093838d0716137c25580fb137a12f43b7872d0f8222ac26583908957137c1b5848510ee1b0425584908597121443b86c109c2141424a84b124d203d4165836b09be1242165c485059613842828fe9017a125493480f521ce132c43b89c5116e1f04347872d130a3fc41b1814285971384165450b91321f044bc4491824e0e341c584910e82051a123c247017a0524628873f0ce2205c6d0843f229e35a227cc33525dd13be3d78492895712c41c842cb887e0e44088869b092a0b2a157c4c7055d128e2dd8af082b716ec0ad44a181c2117a24cc4dd09261ed43a081e089270e341c480fb08d5123e32a800688cb0d0c861446388c6122c232448d84120c3c1378229202e0124013424586e606741228279063e0b543cb43c7878e3ecc1dd8fc6878f0f1c1e08f9e88f73fc4407842288eb09a4323442f82f206da214cb591a9a062a20ac38b071a1db2207c43b20ad0f5e1b990a681471ec4051880b091a1e6415c407d808a0f5c87a4047808e01f2011c3710692133401143df89c610ec8c643b18762037c0718af287632b940708bc8875f04c42f285e10cc24a0a141c5ab20b905d6141874902e90c4e2a685ad026100460088312804700440114035802200d2188c01106210b4600882d0872700441c9433d80220ec2169c01106790b1600882d2814b004405240bf802202fa000c0110001098600882608483004412042238022088a09ec011027908960088224841f004410741e9802207a20f2c01103c9020e0088082818f004406340f3802203ca0e8c01103a1073e00881ce839300440e441678022059a0d6c0110359068e00881a2833700440cd4177802205da098c0110261009e008802681e30b1436e40538b6e32b2008c05301e2004412c884a8753132c1e740f1905e0ea4078405380a60ea61098010837f03e40cac1951e4506ce95f81b3075e3f4a0dec1bd1ed23d540df8e7686f71384240874486eb03d47094315866a0162189c3490445023e26686e080bf190c2d586448013017c047800885973fa43f88474858741c41e742918a063f02140c35524ed08f61d492ca846b3be40898e7284670dcc18f8271082904f6177813c84171b2410540ab899e02aa08dc32f0235032e25f80ca843b0b6c40a41dd8c660b0a0e9c041238d06d61a2909082e30db40b8405787be015a0b4c2ef0c55059e1b981b482cb04ac9064163869a388a09ec373047900060f4800081e70bbc0e940dd86c634c2041c37503b900d61a48371004703cc844401f86e2092a00cc78109e5004641985270a4205940118011068a49ac2db8029006a00642eb861b1072459c10e8ed3046a3dda00cc34524d6006400f8233029620e44228875105216dc07c836110d212dc26c81470e7620fc7fa833b0da5007e1a2816702c6089c00c80af02d2058c00f82f90e7100d60b381690d8e0dc4195401990ea059c0b18345044e026c93585b707a2208a008c83302ce058c008926b1fd60d4c1a883150fc6264409e889c8023008c419884b01060d5c06e85b70bae176441c8165002200640b1825310ea2164417833509821b4c01a880d0e160df416a808503ed020e04180dd9072095c43740b18d8a45f2041c5b70bae176442c802902ce05a4041832b06a21f8a041c6c7005e0a0441c803584a621d441783350982167c369911b101a0b546204023804620cc0b38163006a04bc04180b11322037439b880d15e216dc7f5895d027b44ac4c440dd898a059c0b1850d16b2026c806895c816308c4189802f076a05940588b7d1ae5020e3628313010500d641980350d8a0c4c1654035906605940b38163006a0dbc04b8313068a1b1c40382270a4e14640b2860b0bc202bc20740359096008e419816702c60de401a82d506f60374165882306a249ac11385b7015e21d401188030a4e14642f0813d05aa0ba416f847b1232240486a88ba81bb00d416a8379025e020c06e829110e903761bc82e50629020e0b183530e26020a01ad17306f2149c28c816702c60b2c411835124d6089c05785e101ba149c28c83790596208c1a8926b02ce058c11380af0bc204f42db8373085200d419a8874885323b446988cb0b7213046488774806b059497782790eea26e44ee8ff50982477a011c0110032008c0b48163003e1b3c8ef8655096e130414f8035136109e613c92ee88471f545a6441b89863d8a1adc2d704ce0a22189c36f06250b2e20d815485030d7c1ad89588107004400f828101060b2c059441b8ada) (ReplayFast.packedGroup 6 0x29a440c86e90bda0b7480e9001061a006c664877285bb0dac39d8775169a0df405e82d704920dcc53d421793ee0a14545833306d61b0c0938259026a28a47f8880f030e067453d8ca905662bc410b876a85970ccc26f836b06960b2c80e8a2910261cec3ba86e720760df433880f505aa0b748fc8a7a850b27dc2098abd08b227dc53480eb14520d24815828514f503ae1b780ea88b327dc2098abd06922bb220dd1c91571104e1b7834121a2290409a8e6314f60bcc86a4135898a1cb4401813515e110161b784df041210146648aa50f861fa21c6c36f041230f466485b71c3d0e2e25b833b06de137c1048cc90f86200c27a86d3085a16dc305864087131cb41c3d0bd155d0b2e1a58209228605e48078a7b0c0a026c2db83d1157a177c55281011516081e17b84128203130c1b5841b0e2249b2048c23106ba097c12e8a291482450c1048a7b012229a40bc900f013604041a5860513ee16dc20d802b154a177c55e410184ba2904104825f145208c48a18a7b012229a480784df015e2a9402c9095066a3fc455e87c3040e1fa455c409189be1b0c1ae8127065e099c80192ef081217bc3b981011fe21dac0488b4c840f49cc55d825714ae097c514914314f60164197856d14d10246048820683630d440d88abd0df20a061698abb04ae295a0d8c28114d20b0453d810d01f20b7c79782fb145204442848a5703620652140c3350d820d741608a7b05ae099c97787731fe21d9c07c82b7028608ec0c980bd256e48e211cc14b1571021e39d88130fa240ec33880f50075008e0118087025e11720aec3331a0d008e0ae82cb010e12e41c6838b004621dc360812523ba135423a415d810e008c43b83870a3e2712011c4590046021c16584b9024a0e341c4838b1bb64772011c2cb004613dc3e287a510c20b2c11c80868047134c011828102ba235222cc38710f9081e1038722867b154c1d14281810e0b2c25c848f0712376a130c68f007508e6070828081a71a2c340813081830ccc08184dd081102d61728238809f0d54027871b018202e200ec4eb09a21b14094826112564a5428482d10cc2199c189833d095e116400e800f01a602d405c4475803e21921ead2d902a9021e0438387859620ac36183d5091d0a061c3838d0966117a027c04f24424a1414043d589662182060c0c10501056e26883d482830d6400c4087904a056c23a8877028221ac043882a891f0e341c5812709b2477223ac87d12564a542a6833d10c911be300810e810f1364043445d8282055a043c12707160e3436084b70eda1f14043415b82b6218220ac4eb00450f56275803482d31abc36e415b8596056c1c3838902d2365c0ad816908ce05041c483d5090e36fa1eac15b02d212cc26d838907aa13cc1c3838d07121f0c3e287ad0f4a11ac089845e87ab36fc1ea8c36860f0bbc23a41698966136c361838d071647720aec14111ca10cc64e88e882b7056c0a08387071a0e240ae88ad09aa12cc1fd87c30f8a1eb43d2846b08be117407e80d901c6195444c88930bd6055a0aec307082a23cc25e8141071a0e2447284d502ba0fec46487c30f5a11ac07a80fd02d2233220ac141070e0e341c489d313be135425982b90f861f143d687a508d6117c07a80fd01c626040b4896c860f0b2c43e84b309aa0e1c1c6838912564a5432a854d08ba1e8c3d6846b01fa020c46642cb828221aa0adc141071a0e2c09384dd01f6124c3da87070e82051c1838793096621aa0a0c15b0596052c23781410a3222ac24c88b6828311bc0a0841511e505060a084bf024a123c1c3838d07161b0c3b787a309411056247846f02b6273c07d8414891f11bc0ad848f09be13744e7448f88de056c46f84db11e511be165814b08dd10560a084bf024a0b2c1c3838d071211ac20a87af0d821e944ef848f08b905060a0898b0956052c43e846f90560e94338817702b60e3423789cb01f61a441b3811112ad11be0ad8865074a19c426e86c1024e0e341c4838b01f611bc3d7876d098a2092255c15b137a126446d415b8902056a248d14b22be02e2165c1411099056e0a0884d02960b2c0ad887108863f3a0adc2cb0956209409284c302b60fcc1c3838d071621dc248882b12a61b0c26f85b70f210b2e41284ab09860b2c295842d09c20e1c1c688710a0a327424a886110fa20ac07088110f46117a255c6f710b512460a082cb10b6209428b852b02b621da20ac38d071214821d7c2690f2d05061d7814087ff13241e7414182820de4161414190e20ffc43e882b059600bc1af814110b60a2c3b9825d004a20d4420856d069621dc2dc84f904ae211c16a80a510750ffe0a0885b0876131c1d7853082830ffc0a083af09ca110c28284cb0fc50ea627286070886125c282415d870e0e343d8865b215905060a0887110c212ac1d484bb071a0e1c361838b082a049c26f876f0f46117432a845f0eda1cec396835f075e12441bc815d01f213bc071889911261a3c17786b687530ebc1d444ab938a12ac0ae88b68957132c0a089d9075e0f3a20ac52911050ffe0a08870875f1204415852f10c90b261d18e5b0aa61b620a0c141097621820a0c1410d860e2c1c6882b09be049c3b78795082a204c25592a2828314b429288770fc614b4415835d0c3a0fcc2b692950b6e05041c3838b12e2271425d83ff0592)) (q (ReplayFast.packedGroup 6 0x3a6c0e28f728387070c73242f18906139c17840ef87de139c34c84cf068a0bf41c18319063a112c28f80ee8acf04e420c456187d20f8c05683aa85e30bc42b08425093a08b63458566808708b402184248acf16c430d4565960e2c0404e8b048ac71e7c20c4561892a49a48738fe90d1e1fc2069c0d30d75157e113855b03991576904800d01dd156e1168551044d155e7b881c51d2d150e32690c88a7b06a4083915c8a77129c328832a88ab11543288cb7026114e613380df222906c617d81b0873f184c1cf453787c201141f445358a3e031a299c66b0b261af2298d0f101750d661af8359165105f62cc817c8a5f0fbc21e84208a5b0124867452b93e22a5c85e8a628a530cd419989fa8a4b27c454b8a6322562a7a290ca511542027454e451f8256395228cc23f13ea037c53343b387661a6228bce71038a3d9215fc4d9057d0ece26780af07de0eca287c4d10d160b42277c5b9150512e650787b1140912ae2db86550a7a46ba250c02514dd016e1af833500b610b40294499892a47da051cab714e2038c5658ab7014629c2249c4b709662ad2206d09f07cd0ece20683b30821123e7898f45022a3e3a14bc6b3052e1aea147c003051d115e24a84570e3912362c78597026111d6345847888e7115423b43c781c6028a0f8c3c703e1117602080b8834f069c2bd40a781de009c05380b888b31154329444b86a234d2213c32f21710ebe05383ae830b139c934914708e500060e480010b26061220dc6090b69071e7ed81c71ee5005e16d84268017005c00580ee882704547a344059bd6472a0e8d1a103a10fae37c8156875f02a4013420f8cfe083a1d0c5dd0b9a04c21c6c2f50cd230821c5c16b07d50e262ce86b4866f14e432f87f3066d008e364906e8013008c00443878046143a19bc0230f6d0c7e2428de285c70d1481542dd897a196c8ce42d7889615fa165c6630cd607a2159c36301f20a8e0709128850b140c7d8428186c2062a13cc2df18b5021e1758086849b02bc81742458bb2424a11cc179201e04e40964217807643740b841e5839212320dfc4d10e2906c62ce842f0d750406275810082b3409484a4153a3420406378867f03c9006e00d8a1080a712dc07f805324f503ae2e080fe8037006c0ac8ab8803704040758153003605dc0d88a8a82030404545815301d60d4c00d841b24e60a020b6c50905a1040600d80eb02ee053a075c01b02da2a2c0758abb04ae0402075c0eb09b22ae40a9801b088640fc303867f0a12072400085930c7505b607584d91572054c00d811114ae0e941b882c122a20a9c53d86ef037e28a2075cabd02a6006c0ac8ab901d606c40a58a8a81d703ac55d89f7068205b439d872f1fea30ac1518aa482db006c160909514f503ae075814c82b3006c0808159157605b412b8a8a82db47240a9835102b22aec00d837104aa0e0c17e8a2882b303ac8e7415382a6295c088801a82a7054c545824f1481054e520801b01d62aec12881018222295a075cc9d003502461b586c3024e3fc440782b30ed5021e1a182690f92021a00dcabf0036295c1b586c3024e11ec0488a6902022904127824d151628a40a98abd06921cd453d8267235203ac0ac410182022a2c00d8a57157e11ec3b9809114d20dac0124101812229a400d8a57157e11ec396816d157a085c55d85f10201085e2eb9295070e27da0b6c09114d2006c52b8abf08f6054e40187b1155d024600d8a57157e11ec39684df01222904128824f15762a2c0a98abd25b22a9456e8cff13ed054e3e1813513ee052c55c82b9155d024600d8a57157e02446788abb04ae17c4545810199a603ae8f280ea8123006c52b8abf157a024455d82570be22a2c669819901d703e453d40918036295c55f847b10061dcc1b5809113ee345455284c101d62a2c19a825306fa477c6818a2905aa3262075cabf0036295c23d87c309be052c2798ab881230d2c00d8a57157e11ec401872d0a1a36745788ff9013603642db8655045a33ac18f8a290542094c17c8a8a80372afc04881531482006c55d825d04b62a2c0758a2880370404534815314820cdc00d816d15160964514824514f60b5c13c81a1033505b65348a4106aa03ac51491f302da479453d810d01f23c720a9c10114d2006c37c8abb0596101411c410199fe006a048cabf157a024452081530036085c545825914520cfc080824589be0dac17a82450f2e17b418f86e90c32205c05e873f1699085e1a38a692056424453d82d504ce44cc557415385262a2c12c81531451061e13482ed0f2d054e1498a8b067e0bec1d7810081232af455f801b02a629a419d818715760a14545821701220b5c53d428584120dbc664880318562a941c6814b096e2ae20c3cabd157e054c534833b0036061c5458101042f08241b5837322863324514877305c60df20c3c38b0471054e1498a8b066a006c09480f30203016453d401b93ee0a14545833300362af40a98a69042e290412c810114522a941c48ff1101e061c0d0819d14f6398c186822285972a2c048825f05ae28a48a18a7a842f006c55e815314d20a1454589f707322a942618aaf01ca42f41d0872d05aa0b5c10b415380362af4142815282030dac3f08add0142040416a872d042f435453d41538ada054a00dc9f7050a2a2c19984df06d6085c52082090596) (ReplayFast.packedGroup 6 0x5ca075c33f0b821b0456e80a10e5a1ccc6ba876b0eb60882064c48301910336573817315d502360468a5324a60234066813b04a22aa2066c08d239e3274556808d09ae13cc3e1831d14190326347834a81330c7404c408d896a02340d384330626084c064830510161e641928a1481930c4c04684b5019229741848ff5019a280a064c3130426023425a91cf01923274162880b0f320c9450c40c98626069c216808d096a0da407580c9142d03ae19f80ea86970bcc091432589b213ca189c1a7086610b425a91cf000228cc5228c9d14920da40648a00860b2b1c1848a44834f023400091cf003e13dc3e28ff50f863fc495082c5243642540d38a370ef62a02162cacb061229220d3c36d05e640ac1878cd0832316ec2df8b10811b473c04681910002472467f92950336173c02a8603034e162c30a91e5035d069e0cd868b0b16060c0d38490850703d405e85ed231d06a63308130811b06443cf8191053213b427b87c50e5e0004226808d096a02dc1418ebf060a027415f408d89ce4a540468fe703510a0e05b82c51d7d0646141844103210a0e24184e723b2473c1a486c509da381c000814f19fe134494a892b011a06a41898283095e00348698456863b203c7f884e7258a40ec3e884a506e90c164fc8add14890bc61288a488147028c4f442c5873a27a215fc9fd0142292214cc01f239d03061b180c0851f0ce429c427185320a3a0a9c4eb02a508b61b6846484370d741ac41ff8002006a0f2c2090c3107361b98304838f0dcc16241c58aa646020ddc333043506de1ae84088353066c1c940a5869602920cfc1bb0a0d0646241859b07c214dc1d5818f8a9e191209dc0011479014e19a805281ab0b941978018819b136485240c9972a49ec05e81c4815316ec8ef4009819a0022051cadd146501ce6c6866b026101560c8804d009202e201fc03f08b900160fc91ed03fd000627691cf000200141a2836f070608248808555029d00168e782e300aa473c276814f037e485c8e780010c16025c104836f068a0e0c276814f033e31a42b98643085a06fc20d92a10526070c00284f480ab473c17191cf000213b402a814f0192139c392834506de0e0c10482f9220214ec03980a3012e31a489885110a3611f42f080d50161028e8e7925300020d141b7838305f213b40a7811125421c94104861703ca028c00284f280e70dbc1048345205e201c11480a9027606a4730818e80ab000427391cf09da1c941a2836f0706082482184010c2e0dbc17c91010a76491402a40678412019a021c02904e20c92002c7c30f8a33247fa80728003010c8e78005033213b411683450f96363417c83170632053c65991a31b6207a46c681af0002162c30a404389da053c00291cf037e124c02192a1014606dc27987c30f8a3fd423d8072838b17b421241c3814e28620dbca5d14aa0f1c52540738972285a021d1cf193a00160218005035e0b8c8e7406580d61092002d1cf068a40ac2768043036e01cc1cc91a1000a01940a7850f1a6e31f2032c4e7239e0d1402184ed036e01cc1cc91a1000a120c8ec8065029e36a42c2929480cb473c1a28043036e01cc1cc91a1000a40ac032400589da022c3cf844d000a070c17c81cd23f6012405c85191de207147224073a39e007c1a2902b09da1c94021849300e6022c0e3838306ae356469b82f118fa10b4338855f0c6a029a0e3c4e7008601cc045848323b241f48e784ed0e4a06dc1a2902b05f20dfc13a8cb7091a071a039c1b700e6120c18e406589060d1417c837f08aa103403240738926473c00f81b709ce010c1a284ed057e0fbc21b8383029e36a40de83570766152c2168403085602f40394437a39e007c15f831d09260be435880651b0648b421b842d00f6148221bc3b30366149215fc4ed0f3e11342ab41b7a39e007c0218a27096628b450e8a3101df17c40e040a7a5c22a0a039c2bf0abd010e276814f239e13b411680ef239e0bf40219209001a13b411681b709a2029c168859100e506de02184ed239e08b42ae82fd068a1cd421b8483036d10de3f884ed1aaa10da021c043239e0d1439a84ed05fa335c0a784830a1e06da116c3450a2e053a021c043239e0d1417e8383063213b40a7823901dd010e276844d239e0d1439a801f05fa0e0c18d804309ce401c7f4849d084a08b423e4043a39e0d1417e8383063213b40a7844b0472007c95083570f3e113492984f10f863fc42af814701ea159c273804308ae143c23e455f942a280c04e8a18875f2b1c50b92a5159509ce21a8ab283c71a548a2419f8e1a08240f1819f0fea18141d782730391155634c80af0abd0796362929509a20792296c62d1fad145e17b9059047110760a88e9c83cb03c41d041a989ce107429a406783520794033832a885f08241a2842e84e316dc5c341e584e206ac0f24437889a158a084d0f108160422217d02f0a5a08a20edc5730b45070e28b81db038506de2d086bb085e1aec35e84370aaa06da084d1370211115635384548b0b1734246458387c2160c1f444558b2e163c87384a908a9160e02292408b032d2c7c8407380e601ac0ff457784120d1493c902e8ad7152c2d140d182560342115d263045515a60bc8c71201d147e27384830b361104321864523b2180c0e441afa54e49f40d792ab1a3110de8968436863b)))) (q (q (q (ReplayFast.packedGroup 6 0x6d402180b101e2052c14683a1044a025c13881a104ea003c89c8576860310fc23f83e2854b152c152422189021a1c23c40218d0e00820adc2db04422d62066c0cd060233fc0ad430180322aac00c8305011a006c0a08a77096e028c3e6870b0b722a1a0add22b02830a7406680e786e21f2a066c29d09da0334073815b02a9039e046801b09aa0c1400c814106022efc5ea8bc3096e0cd40734301803629dc18e84270eee1e641834141811a006c182829d0032043419483251e8e29dc16d8f2f0d520f72073c0e702810336182808d021a006419884d5065203b47718301019a2b32198cbdf166a2f4409d8c0a82eb15040ba432981fa03ec5904325977e2c743e78bd4863b2fb45f88bc3079a2faa183d21701450c1663a829c8603037c0708bce85db327414e42c589ae0d9433d82c50916193a14ed25305390b163c680fd07050a7614e8019155909ae22880a30f8a1e9422f87c70e561f0c3d692cd0ce219dc908838701ea1e2c1358b8d02390a7600c808d0036083450641c399e2070a140cab7236229c2110c0df1c59073607e867b2011070e1a786690bee0bbc13485cf0b8a1bd40d18388834f196c8d841958e7e205c79040d584ae2b1a051c4d509e5006601e801880b703f4140401980b6023405180190036065467f84b501aa006a0cac4b509aa13cc3e2872f065102a64fa8add147d0066051805b0442006467f91c8813b03f407d8a06803312d426a84f30f8a3fd490d80190686327425a84d509e61f147fa8305013a02a4175909081ab135427987c51fea0c92051c05b0146473c00c808d0036056c25a84d509e61f147fa921b193a044404e40a380b612d4046801b016e135427987c30f8a1cbc3d2835915ba03b428c89f519f23aa467a84510efe117a02dc05b096a028c53992e11411028e00c8111014502a626a84b50f0e4b841808adb1501028e02d8019011a006c25a84d509e61f0c7f88371021a48e40e39151140e27fc37780fd0329027626a84b50f0e071c1808a5d15b6296a02dcc75003100f61bc91ce803302340e180190079014e13482ed02f20a744d98b48807b006c25a84d509e61f0c7f8929f1431006602981c3096a0064110870f007a016c67f839280b712d438787c51fea161c338805b049e0c2412c809d039a33fc517409d99fe297202dc4b5041a280201ec4b50e1e1f1439785870cf600f451b8add13d900f625a870f0f8a1cbc2c38671007a093c56e80a304b207344f2403d896a1c3c3e2831d13cd00660e184b5011a006400d820d0b0e19ec503401980321b1402981c3096a023400d820d19e200f40949005096a016c04e8433071a159204ec38d1609016e129825f163100f625a870f0f8a1cbc362803d071a0b1406c838113c900f6129825f05d200f40d38ae28033014c0e1835f09ae12d4046801b0b0e1c3c33d87c51fea016c5408335244e1b4c255801880b7006c25a820d142e09a438787c51fea0d7c10684d7066a489c00c865505aa0ba45a489fe80a7070c1af8379096a0234276805300b6006c2c3927b0cf617b453080a907d629b4219809d04be292c89f8a1e81530d7c93d85ed0b0e19c426b8a350662093c00c8a4b04b20b541eb8a1e80b70d7c26b84b501a9014e0e184b5011a1c3c3e6870b074e014c53784b50e1e1f3438583a70f8a3fd42c3867106be135c27680a9066a1b4400c865505aa0ba435b86b516ba16842434053838612d4046870f0f9a1c2c1d3835f09ae13b4250833500320ba450f859d00a646d402d41c383860c1c549411f81b2047a194ca3915ba27ba183c4b5011a070c00d820d14110b16334830683870ca40e1808d2392006c26a84b5073a29c467f870505890e760e1808d2392006c26a84b509e61f143d28ff5058a24ac32a91b1156d070e25a82e303850ca68e4808d096a006c106832909ae13cc00d892b0caa1f143d28cff140a46c450743938f861f144078ff50f1a28dc1848a80870719ec236416f94fe05bc526437f96360f345914329896a135c046801b09e61f147fa820d2436023400d84b5041a006c25a84d709e61f0c407878d05c6281a18eca3f0f4a1cbc25a845101c2032c96a829f87ea117a138d043012e10bc0d583a08443023400d420d86d61e1a0e3c3670f0d04f60798329034d041621a84f681cf0b9418e40278d1e0dcc094834d05de071c1348d8d044214f47358131020a04f470b80e7004e0a7c106827084f30d7413c408d89da02340aa431d85be2efa046c31d003e0234556431d811a283404684d715460c7415c43758f660142066c0cd15ed0aae15586fe86630cc41978a3486b3279c5ac8a348533153c2a992e282d32c3c2e08b40811b0a640464121803e0552046c12102d202342198a14811b05a40908a190002023425a84d709ea1f147fa872f142a48fc500921b06b20974504435986aa0d2e880825b13fd0c7618e87c2824305a409092a103bf0ae4507412182d24724000808d0f8e1cac3e28ff509da486c1aa8cff033624ac0aa9091141e28142c586af22020b540718fdb13fe077c0904169896a136427991c9011a13b40b48154864b4a74548416989b21f0c7f890950f8a3fd44078001068e42448158a83146e40ec3e8830901ea19c4540847909a205a2189c9e301422802033c00300cd088617791f8834f0bbc052413b89b2) (ReplayFast.packedGroup 6 0x2a4c1168aca809b01342168001053a133c0288acb15921b1421a83ef154202ac06381650035031e0008ab700ff24ac32a807e809b01340008a83143204ec55b404d809a0634000829d00a22a4c56581ff00360154008824905e606ac51880d3011606f2026c4f70f8a1e940c6800115960c141ec828080070dcc1a881290412008c34c80af044e156c001804d01a2031a033c20906e6008c0d6820906e6008c81081ab00ce0724114408d80a2182c00d83650119041612b8a88819b0f1c0008ab680ff038c0a04051a39203340288a05141e033403f83c7142e0414116921e820b13b40df8154819b041403f80cd02c60dac0b6801b06d6124c13a416d89261e1a0b1c001156e2b2c02883c714e1041606681a300ff0004950807f142a280c50c8b9102e2205a03fc18d00fe0c1c0b1801b0002297c1b5927b020a193a0b1c307000208da03fc163019a05b400d807f03160d9c96681c1020b2e546ea80ef8ce20a0a03fc36709b22e4440b873f0f32052405e80ef0966006c03f8105152d05b60b1816d041a062e2598ab282db17c40b64163819a0004538816315960f1c55b41638002062c00d830509ce0fbc00084cd239e2adc1a486c509b2000407182b902c61f144fe87a5025212bc22784610caa1b720c5c36700020c143c3414189660fec22883ac823f0f1c51f40a384ba28fa000d1cf0222000420a80cc8027007c00d400180a20004009801f04d6006a000c1410316000400d915104e20f3425b91510282283c11e81c7014627a450e87c70d320b9c395811e84e3000400d823d09aa285c52e89fb145e03ec1b3869905ce0a320c5cc9d003e006c0c583cd096e09c450784b7038e028c1ba8a3284e328540e38a5a84d7281453784b7038d0926008859105fa0db434681a5040a45ec0fd806d04de00fc84d80d3021508e62ac914a845f01b4085418b803e006c50b8a5d06ce03ec342873d09d631d43b4822f150219c40c5420b861e4ae2102c2cd059e0c3c0d282228107385c04141df85ee08e20d3c4bf1b7505d625e81a680a309dc0284039807205d20b1c33902c5034e1a480110bb6420c2e5858f01a5075696c82990745058e25980e509b2058c27941cf814228da075c205024a03aa063c225018e09220a8c151083a39da0a8c1511f263d520a8c1d502a23d7a054c0a9154502e682080b8834713b41ea418da39e09dc149805082e31e640ef416f80c63fba0b2c07f09ce0fbc29a4163a16e1f12087c3bf1f85029e1398a9681231454288869c80eb1f9472840518122473c1a184670026033417c827100a20d9c07d8685038e3fc424587c30d2213dc338842d021e0db413480a7007605c42f58e1700ea48d4105810b031a48240b28424821f03ec1b381c709161a4433884b3096e033413883dd182235445f04051819a473c009809105f20d0c23384ed02de09a402887350556053c2678c8d02c63fbc10b81cf0535014663a826906da033413882f90686119c17680a3021e1f0c3e287c9101e01440c68ad11a762b3a0c6c26905f232cc1b6834302521a6465b81a3042d014605187c51fea0d640c68b4300a22c4a0c6c0a30f8a3fd43e1880f1a76239c587826b258d05be06691cf0026024413882f909da039c1a9818d02de0aae3e583192346053a0b7c4b701461f147fa8467021a13b41558b0916524b1c96686550ce205ba155c4b701461f0c3d687c50d8213541b082c501fa2cfc58990091a4a3cbc102833f05550d4e59382c5168906360c682ed06a50d6659d80511619063659282c5168505be35a86b70b36121a053c0d906ce135423381c701f6122c1c7869105aa19c490890dd20d900661f980188123006c1ac91cf0026024404692d900260d9c273843d09262e5405e85e681230e0c249801f09da0e0c046872500020d9c26c8b9509e6375405e87c301ea01fc407802f075e06341ad80a7040a0cfc048816e870709c4046435ba5c228da1acd1cf00260d6c1ac43818b3a1af21adc08d06b609c417681c10bda0d96273852e86b7007c50c4359811a09c400f82ed06b203bc50a435996860d4e0778a18821f2d040778b4480e73634343846f021e17ec03981310b261aca176c4b709662cf2146c0d9071d08b696c82ec8027292c8e7828d1406050400984b725c208b211bc20d14bd08b626c84b709e61f0c7f88a5f06d6193c81d867101ea00ec526401389b209c417c8bbb045a3fc411b8bb306da004a146c28d096e280c9708c7514990a360a08a03003e09c45dc828d0f863fc411b8c75176509d693d8caf172908b63e18274811302242d7418d817a08b401d85af0d2a35c486d85b303190d3e1a2873480a7014c3ed40d38906034a0dec1bd1c9636a2198c66b06210c964fc831d8f822aca135c369096e49ec2f992cd0ce6195432b928701b209aa183c4b314a90c162598ab6851b0fec5db427585722eda138c4cd042107462a68522839b15d409841a989b607320d0c8130e76108a0cacd2d21320d6a0b6c0fb19a501561aa84d1253201520b0c3410cb642f480f8e0a82a746841a9850902a605b418b8161210206a436d4161892a17341d086d703a2194a0afc15f02c21daa06dc195186501760bc900f0ad2036c02e40f199361b42058ce5b20f2191204bc6070561010e023812c801f001c4a9854d06921324362836f0412)) (q (ReplayFast.packedGroup 6 0xbd40d2803e83234a548f28157095a0636366818d02a247940aa418d831a24ac003814c831f110c0a8418d8cc2199c0f4418b89020b0a04bc503031213949578379012e48da0c4c1eb022229420c2d1e514e9029691692c8805f282c00d802f066a18743e9811b05aa405481380a514c505f633391c482f718c47f1408984d20db404441738c92169433c833682e342f480f82dc8173130c3d2872f1b8a03842288303053e1db2005c5d5001602e201fc1f703f200fc3aa416fa05a0a3a0a8c1550006053c2688211002f005c0a7410f9ea6043c0a88e84827f04fc1948bde82db165475441699ef63e141dd8e7082cb3c0408a8f3282c73e442098f1482bf1674045414184ae004a004c341028200220acc4e30902149a004c4df0d8600220a8c3bd1d31043e1e4810e828f16ec0f7414189be406a09fc32901f22cd2078c151245a07c2066c48105e61a3c35d849908ee127c35b854709524602029c4dd04f100b61af8af4802728540098053003600b408d8a8e805b014c00d84dd002603340168ac9074a19c40ac82c114fd00b6029801b005a2b1c009836b01e211c44fc40f182960332029c0cd00a62a3c0af80f114fe03e41b18053151e00b45638013019a131406f8429225219c426f83a5159103c60298a8f019a00b4563801309021a3c179814b0d6e079c4fc4053805a2b1c00980b5156500b60788a8f002603340a6812906aa04fc00d892b0cc21204559802d0caa199c07180531592065453f868f02c61cf45a68141028e02f4119416381e205341aa813f0036004c54780cd1256195455980e300a62b240ca8a7f0d1e1204333866102520b943b2828904ca051e362814106e6075c19581ab041245ec3a54141819a2a3c2648a5b0fb6094c1688a2d05ea483a029c0f1029a03341aa813f003624ac0168661151e0b4c52d8053126904fe0788a8f0236004a078c0cd02be03340bb8ac909be0d240098ab3217a1cb47f89095205629fa029c39f0741004e53680cd0026014c07a80fb0036020e240915a802729fc04180cd00262b242408d8d00421a1c07882fb028e04fa078c013159203c45164013819a15b45638013062a2a3a078c013151e4ad41298a5a810703342b68ac700262a3c19a801b09ba03ec029827914fd014e0098a8f05de014a009c08300262b241b584df019a03c40a0815f829627e20a0c0cd0ada2b1c89480e1156503c607c80fb14fe098400d408381ea004c564903b0e761cbc066856d158e052c192405381062b2481d8ff10ee61cec7fa87a5019a0de42b680f1158e006c0a084f913f20ba41a68a2d1566061c25e805281e30de413480cd0ada2b1c0a0833509f227e41748027145a2acc3ed84bd01e1020e16080cc80272854066814b13f205dc56383430222296c1b3801314fe1a6c13482eb0036137407d912901b2020a009ca15019a052c4fc8177158e004c39d872f063905262408d8d00421a1c35d81478d6e151c18840139866004a0a0d173151e021c53f8d51003605041b584df019a1cec39f8ff5102e3fe437386550ce20be424086b6828334b453f413f85f61aea004c1250b76002209dc5b701dd012623f843f0091049e17280e30e4d047e1b682f3068609a410b9211043e05ba047c5b7014e033401a85bd00060d2404741018876131c202849a81ff131c8e5407580ea3caa07bc191161616f459c40ab82d22cda01ac41f12a6030c05385bf0199005e05980010156005c00180bf006a025426f8172806b134401a84d302e5005e00080ab002e02fa077c2db04ce196c81140d58a92063a019c5bb027d00261a084a3027e0f4440180331fe2057c0a380090291034e26e80fb054500060008a7c81a3000452c40cd80022b02063c0011519030e0008aa6817f000455840b38002284a055c00114d5029e0008a4281330004515409580022b12033c0011535012626f82468053120437b4023804644fc024809906a2019a011c02906e60d441048129004644fc0ce82f502fa0892014c02900cf0d140a640498c1644fa014c1e5012a082405380290452012405940298b6e174c0148066814f44fc0f2819d041202542059139219e443c05f817b22ea15140fd4099841245dc80b40938d921b2c098408d890a0e442cb810106e241c2028c05100ed01fe26482d080ef0ddc9274051841e4ac2026c30d23d100f62a581f30b4500667f8827a8023035452e4003958600068e48001000606345028a6706d612cc3c38dd5172a01dc063864e8003000c0c6800114e1000e01e800300220f1c50740038022013425b80510006000414e820d0036182c1b24011809a473c1a38003045a023410e902b1501000e8e7804d00020a740288003078e0cec55980ff0b6e16f4126811e8007000c0268001053a133c09483ef002200bc03f801b09ce3fec00c40038006473c1a38051142a0d2c5004019803212cc5598a97086a026200cc36b024e135c361801900a208c48ee8dd524f62e542d4809307da03dc061407f809a01fc10681890966029a008c001053a0fbc02684cf00a210e405580110036059424184a70d8a061450b4011a39e0134000829d00a2087403f820d01f612cc24990e919a629e400886710bda06ac2c7857a80ff283c03f8a1680070134000829d00a207fc1ed8003043a2a02063c0ef00350136066804d0002) (ReplayFast.packedGroup 6 0x76061801d0242030c265801f07fa00a200fc12109d2120406184cb04960c6c16080730d0e0ed4110914f003e43c40e285432136499200fc12104960c5c0108481058201cc00f86870d6e1acc22c83110b320bfa061c01f029901ce0398000811b48b4016407382921a1c24080c3052e0234010824b063201cc95a801f05f6031c15e8feb0fb5030e343848100e6092c18b830d0042363406480c3011a15c42d1866b0549032617d8148818f0bec14a86b3011a15c42b540c386621aca05fc68108e502ce06780b3017e052c22940bf890a02fc37b843f071502fe05f86bc816702cc0a580c30d1e018c05d40c3829614c2059c0b3017f0be40a580ec8167147405984850d6e05ac2d081d3060102ce03180cf021a052c10b80e88157138424082af07fa10fc24a80b324d2439c34790f10ac1029e07b80aa811f131c0004075814e023c03a40b3a1ce49a43478d3720e216842c182b480d301a413140a7846a01d202dc05b00510266261816e812b10c4014408f822a045c723407b870a00a2033c54f2151016e0b492c31cda0efc7bc403f80f600a201dc3e9021e00a2016c3e5036600a200bd2650051000e1cb8028800305540a780b30006006c0908095002e0004175836d069a1a3c013906d0076034407a810720761cfc40b92a50026087c0648099011620040788028800702cc2338017000202fc63a809506d60c8c33882e3023d0006000802d0036000c3da8741186602ca016c121007d000e02d867100060f7401f4003805a000c00080c7066a0b7c3e980b280b7000407e80bf20121374059403f812a016c0168003000202cc05f84bd1aa2006c07c8d2d19a61cec2f68ff5007e029c19f8309258e1b4c061865506ca023a01fc14f01660004696873f102e354400d8017017e0be401f829301a22e4400987cb1a2a147c18c80c3005249240ef8397013206bc0458da480b702540168003018e0cd401f800104f202ca01fc4df016500b60a78cff002f05540a782d9002d00a60168029150900be2ec8449222100a601f8029005e14aa01fc03f0ada019a01fc029005e27c454f87c1152d00a60148a6300ce15b4033872d1fe200fc02d8a0a812f05e4978403f94161cb47f8801b003e00fc53a8d2d154100fe0cc801f00ce00a43968ff1019a2f32014c72d1fe2019c014803f0036016e61981e100b500fe39887a7007e2ccc0148b2f02ea2cb202dca7505822a8201fc0290e621e9c3968ff100ce00bc4f880070caa00fc59781a7165900fe033817715420d24017802d207603d40f091b3030a0db417982230d1a05f41028b6a8053016c53a8067007e00bc4f883390e6e20343988765003e00a41478655000e025c5988b2b18562cca04bc0670e621d9401789f1051e1954003929b06720b6c133872d0ece3fc4384812501f20d8c696823b056e0c2c0a18bb50326080c05e836f048500a6014806680b7019c01f84810dee1204179868f0d761adc2a3836d04ee00bc4f880df00b6076c240802f0e6a0d142ca80b701da3a9a02dc4810d1e1aec35b854703c600bc01681850cdd00fe04b805b00ce0b04550801b007e1cc43d3872d1fe205d40f08b2c812f09dc01780ed00ce063402d82e306f612042ca80b71d4d00fe02d806704ee1cb47f8803f012e300434d8b331812033681d80f509c2033204bc05b007e1cb47f88067058230240f08b32807f09dc01780ed00ce063493992d9007d016e39687671fe2019c53a80970016016c5998d2d1811025e01789f114ea099c16d90bb012d016e1d28287003e19c400d80dd00b62c5a04bcc9d0e5a3fc45fe8d2d1659017689c9152805f019c0a58a85005b00b40179026805b019c01682c114ea01744f88333012e120400d8159152d025e033802d07522a7202ec02d00ce132c0098097079d00be033802d050e0622016caa1005a2a7c01780b5152d00be02e801300ce0de40c58a0b0dc600bc033409b8202103a02ec25f144605b40b989f11416063c0c8872d0ee6200c12e90a3153e28ec16a850d1b3a3fe404d827f00b906461458066831f09741cc8a3a82e705b4033843b07663ffa0b6c02d0c3a0d7c54f8a95066a30ac4069027202a1c2c011837d05be29d202ec05d14c500b60b6806680570b7c1af8335072a085401581bb005a05cc801416d94160d7c0b6832f05ca0df43b9880f1fe2137c34287d1036e006c33880f5090211e20c2c9f10ada063c5f28bc917ee001c2618184831f27c40b6814d097e001c0c2c65502de06120c6c14b076105f60be836b00362a1434280070e76195454b87a50296069c4f8417d80ce0ba400d811b031900be550836b00361a1407d873f102e063416a82df05d229d40be802f19a61f442f686710026288c2ce82b10a061aea0c6c36b0d0a3fc43b984f902fb2a7c0b6c56d14c5056607e82df0e8d055e24b83ce82a30e8c72d817c80ab0c4c506403f816e05b2005c03f0d9a002c0c7403f831a0ac4366800b02a200fc2428055009e07540a64055807e063402a814d12561aac32140558d9a002c0a8803f090a0564939856d000e4b64355814b011606cc07680b7021a46cc1d885951d4100fe366800b07fe0542005c00b09920f3c01f818d0016066c2c585030c8500fe8f2814c801747940ab81910bae002c053809904b2031a005c1c30322175c005819b00aa))) (q (q (ReplayFast.packedGroup 6 0x22c0fc811d033a03ec5018a17140a2864500836901d5014e2ce808b00f500fe179803f0d7a022c31c807a80a3002c0108001090a166c16b85b700a20bcc17181d10d79014653c8a6102e22a0201fc2fd070100860288021007e002c0978a0f156e2ad41b180f91a5a137c894873b0a321cbc01780a8807f004c01080510056130c5078ab706c6002455a8d2d003e1cec8b28a66806b29c40b08aca80430144097802b0002014c00f80e1004200d40178293002601941b0805900e62b2c518834101a60b8401f80ab003501ce1b0800904aa28ba02cc033142d00d617c82a9000202dc02c82e1006a03e407e80550036120475a403585f200ac01a9249000601ca01ac01f05f2000402180350a263cb40598efa80e73bd42988f2480b3032c4ff402181c2014c00f82f9068601441548001025e00ac1038021005e087c05b83170086029400180051d4a0afc02a80f70141001688b800480870be42428533021d00162ce915f000a060c82485f50af100860288053003e081c03282f9068604bc0098059004205e433580430455019652f8a0301ee297202cc2f104a2280407b8a4680a7014401584c300b2014c032865b142e03e40ad4065813200aa02cc12f01da08fc000802b09920ff40a8812280a7281453780f714e10146154812f005600040bb83a5003a006c073805100a6285c50292970cb60394500915113fe0a9c076817505ce03f43518ed680a7283c028c051003a006c1b180e70056130c96e8a6680a3007400d836301a6039c00e801b000205dc8848a6e805701445568a0d0056137400e801a805700040158a8700a22ab40bb8aab021227cc50682c100a629da028c07714ca007c555805114ee00ac5438a0d09be04244f9805385662a8a028c07714ca00ac543810913e6021c506402b80ee2994015801f155500ae506805109be014c4f9885700b200ac53b405980a2014c4f98a0d00ee29941778059197604f40d08a5280b3014c4f98a0d00a201dc53282ef147a48a486a813480a3000455682c1155a29dc02989f300ca004c03b8a65141a000400f801d1556006c12e84dd020628f412b80c100e6294c16a80d919420142029ca0d0002016455682c100a629da02cc07714ca007c5558335000228341ae837900b229dc13482ef01063fc44078cd10d0a4a8c1b9801b14a6062c2f88012810701dc532801f1556283419a805914ee2a8c25e82ef04d20de43b9880309f21b441748655144a061c5a48e6680ef020c53b8267016a2aac0008077000e1954551810905b6423c4f94083816a2aac8f28077816a2aac5068001150e0cbc0a08077155a137c02c811b036e29dc00d80f5010501de5068a87016a2aac0a080010582007453b801b01e24274529867100ed02d60a58a87016a2a8a0a5c001029627cc8958aa282832a1c172801f14c9014e0a08aab066a0074029801a82830004285837714a603c6000824f147a49cc0a04065993a076200acf89002a3a2c08c80011f8a3c3c28186fd02b23f0200acf8901163f1400a8f0f022a3cf484d804500ca3e7a00acfc5011601048af86fd232e00540378f9f1d9a44ec7b68eb91f12000407885031f8e3f040f983f9033e3d62078cfc50002037414840658002140c7e080dd1f8e07cc0f680f1154602541fb83f900263f2475c863300ca452a078c0010a063f0406e8fc71f12000c078814b13e603847878125a22e457a078ca8705be0b9435286ab14ee0f4c532404780be011a065ca21143627945129077146103260e789ec81432aac4fd80a1148d02e62218000806f12fc070845109b6049407d836b03c24b7419183210e761cf4339872f0f4a1cac38380cb08be047423580b90a7e00dc06480f10e0219720bac01b021a03b428c809d1dc105be0b7817482d305a4749414982923eaa0c2c063213505f60648fc482f73e8474680c91f6d05d60ba8fa482d305a47d341759f76032474841738c5e05be0b780c3019e39f20b7cf9b01d23a1a0b6ce49019a390a0b4c0c901d23ef20acc1590186033c74041599d1603a47cf413781c206a481a813681bf2bec06f815797b20384574415580be14cc023414f9f163dec0638f8482873a6c0a180d11fb5052674b80c91f810516317817a82873f042818fc48247000c78441219cfe030c744411f9f523efc0648e94811b023410040698ade01a2084c14b000103de26f82b2809b013415040478d7a1aec07b8642805f0be43e5831719660d14000814b021e00bc27f8503014a0424023811f0c86048433181cb005a3254045412185f20d1400080a50a060084045802c823f1aac352858b0542413c0e4804d9bf209b2023c317009a191402386ab054104262ec91ca805f000414982e303620be43e5831719660c641a2814b021e022c08f804d014a00bc084411f8362022c2ec811f0242490c084822682431af431c863302ad047e15080750cc6047c08641098212011c03a411f848236640e4410f888e121418f82d70b5603dc091403f807e1ca2083c341067e279a080c4e3000103de32581cc817b3fc40a280bd081d03c61da839a80530f2c01440e9878a00a206ec3c3005103461e08028819f0efc01440cd877a00a2064c3bb0051031e1dc802881870edc0144097879200a2044c2eb011100d62db803480e70d74894402185ee025a00fc56d0001) (ReplayFast.packedGroup 6 0x1aac0298037000e02fc065892b003603ec5078029000604fc59c82cf0416003c1e68057250e2c72014c02f00a6032c00d80fb141e1aac49580390d4a00dc00380bf005204fc59c84bd007900a600386a50196006c02580d901f6283c22880fd0d5624ac2be80bf097600f4593845f0f521e9c3c7880900521f740af8a7e8097012c2348f79022a3bfa025cf81022a3c1a01ec4510afa0b3c105803d08be1ea43c7802900ae07b4037914d01e100a602d80e9022e11a4014403d81b20454078920300b500e600280cb003603ec504402f80a600b600380bf018e001c05f805302c1001e05f8053000e027c83c86fd005e025a003c053017e001c0ba800d808a0562003c0bf000a448c87a804b029a013c34c807f03ba0392002c005006e014c05f8109000e025c01680ed244248b497840078d56001c0028053017e003c04190f520f2048c025800d01ca0fbc21081b50c164362002c0bf011604240928005025a07cc02f4005819602fc084812500ee022c0dc803700a600f435586a500fa07cc003801b000a00e407d80fd06fd00e604680931e823b747998f5b00723d0a049c51901863b62046c5191db501360b78f3c807b02fc08481250116014c01e806f03f248b4026403d810a011401e407b8032123a02fc03700a602fc0c090a90242053c08a80cd00be03740618f3a80ef066405f810901160db401b8053236e07b40378085008a0136076803d8a32048201bc0cb017e06140298113005f032c03180bf21ea033a002c0bf00a600dc2ce8005005e00f4026820102420354854404d806e0014017803d00a6167405f922d024100f60268156805f014c15883430f960c5c16582a0800b02fc0768199040e00bc002403780a602fc01b803d222e457c046403d817e032c00d8053007a29bc0cc80e7025a081c0868179091e01dc00c403d84ee03b40268f13003227ec55a8a17217a02f439640378196006c35586a507ba034c01b827701da013477e803d1e31013613b80e301bd00de2c8859901261a941ee86ab0136020c02980cb003602fc03d803706864bc43e5817f03e60c5c18d804d054204c46fc84af0b6216b40b4403797b22ba458f803717b501ee91692f114dd00f605f827704fa09fc076803d245a3bb201ec59100a602fc03d803d1dce3d6c0618ee880f7014c05f807a822702fc00740d395fa304c607803716810136827804c819b04840b2811502e1030606980c10151025e0668096819f48b4029818303fa018c08682c721f61ad2066c0cd0832044c08c80cf1e4d033604b817d0832045472980cd1c99025e08f80971e1a033c7884097823e05dc04b8f0a8307061c8ca817482c3060c06180dd1f8d031e7d580c71fa504860908160830f41fc0164175831205d40c380cf1d3906267e98fc101a23a5a0c3c0cd02e905f67388e6f019a39d20a7c17d029d060e7d58f9f019a3eca063c0c71f8105f60be80c301ba3e1a0becf7f019a3de20bdc00913c505b604780b52395048609080cd01ba3bfa090cf0d01863c1208fc16d1c8903a608f812101d2033c7ce417781a2033472241759f8e025c74541739f6205f474d416f9e6e030c7a2416982e605a4311816e82c3058478841719e62033479a41619e16031c78040398c92116c01c415b80063e820acd197024505460bd81511cf6030c742415182f6033c0748f988297095c5014149818e3f6a056c547015a1ada021c0431f423e640668fac8087010c7db80c71f95010e06180dd1f850006021800081ff03fc00040bd817a0002087c10f0001050e0a18000828f470c00040b381660002055c0ab000105161bd800082830abc00040498092000209ec527000104d6142800082670c7c0004123881e000208ec7450001046e223800082070f3c00040f98576000207bc3910001001e003800081e34b7c00040eb8dee0002072c49b0001034e27080008197120400040c188fe000205fc485000102d621d80008153141400040a58a02000204dc4ff000102662658000812b13240004087828a14b47e9408389f6000203fc3df000101de00083ef0876138c04d9193084101ce21f800080cb0004265916880bf3ccc79c80c71e7d016627e800080a7140c0004019803200aa028c3e7002d00fe1fe8000806b41440004031866a0d7c1be90030eea12246484021888215fa00cc0950025003e0ac8148801300c40098021000200ac261803f001229e4530833901ca04cc0b08a070e5a2a047f8817706922a0c0f0903b003603d400c800f220228dc12d8a20803300042408a4d04a211d403f8a36801300ac0188013007e0bcc097851923ca000416084c300b2014c01a805106d6006c00484e109021a3c53786b70d764b442a3866f0e5a006405f4053956e2ad41b5800880a300d41b58009006d00fe1a1902b003e00c40098021005629e40a38a8080630084000812f0056002c01882f9005e010c3e58199140e02dc064924906ae29e454080d30006006c2408eb68063002c010812f00561464028803114f2298454080030cb6118c3d58737218100c60288001025e146407682e3007e014c01884430c8900c605b9079017200c401540538a0602c40298644807f000409785190056130c815832d02661cc439582e305e60b0402880ed0016396c0e8803f0902140c00d805300be17a4016855100f2)) (q (ReplayFast.packedGroup 6 0x3fc4507903b00e603d400340118002003400980a302a6002a006c00b012a00e4015800501ee012c0018fb080170de40ec80010016003419a8013007200ac3ee88031fe22034385800106f2004c50789f506ba4a7c0128d07003600bc533802714f1003655a800b8002004c01c802b0016372439b880d0fba1cbc3ba825d02ba097c0068a468017002c0008013007200ac4fd87dd101a1c2c294825f04ba341c12b89e513ce27b401189e88017002c00b801d002a0004009803900561f74406870b066a0974683825f140200440a540158002004c01c802b0fba200c7f8929f002a006200ec0170252285c00c801d002b005400d401d8002004c0938e2901f609745378a81064e291c0798a5c80330004002803900560064001801d026a056a00ec039001d002e0108099000a31d400e8a810036043416f80fd1e5600fc005402198ea0004009803900561f74406870b0b72095c0888a4c802f000401c802b00262b2c3ee880d0e16097c12e82571462292452f802309dd004601c89ff0046281a006c0111502008c51740018202015c0028000801300241798031001202ac005400980120034010800502c6040400280170d7a00340a0816b00b1005e0068009002e0086055810c802f00dc002800d0166168401d400d8212003488b8009208e001a006c0050012001c80385808013005c006800503320424004400d801a1a3c00286bb03da008200bc0050212005c0cc808b0011005e055800d800a03ac002802d006a000605c800d0002167402680b1002d00b60168005021202dc20581b5069e02248a6805d00e900d60168035069e00dc002803b821236b46a14035805a0014084803b007a006c28980411d8200d405340418082015201ec1090079010601a801a807700b401bc00502c500b601b8005005a06142c0402d800a01cc0a3800500e2042c90481b50076010401682070b4206748718ce28083001401b858080770404038810b241209bc06b812b000a03ac031818500760eac0278417014a12bc36486cb02cd00ee00280ad0d7a154c028403780c6042405d403581f601a2018c10d00360274034402da0fa08ba007c00b000a41e419e86bc801b0004045800e80170014005802d0076010c022808500da0032017c10514a900b6002800b005a00c401a402d800a002c2168142801700b400280eb001500b600291591d3500561b58048800f0054006800700a600d200ac00d00a6019404581f502c6019404581f30082465c8d3800d000e01940298fc5026a3d747b98ed100c20fc410982191fba017c761400d800e0194034808b037200340f981ed03ea00bc8af806b006e00540164037a2be01ac7e08fab1eb63dc47678061042608640238ebe802b00547cf8f6b1d9615bc15680c501f6016a00ac0c31eb23db400a8ecd07e6067c8828eb8805f0194045800d03ea001c034848f005a045478780c31e1100b67c480c31f05003601b800780ca01dc037800d011607d4033802d000d003603b802f1f9e003400c406f80ca0114042806f011601e403e81f8801b0034032407980ca003482d407780ca02d404f4065800a019474d8fdb01a23f12032c06502e501a60028f4680cb02040cb405f880e474a023c139047100be023802f013e003a017c00f017204042f3806b232e0114017400f8172017c007808f020214bc1f786330822482c07f400f80ca02e40074065a0f2017e05c80050075016e034912480af001408e404f87c60542026c08b0b3a001404f80428097025416440478002001405c804302be054201ec01f01d900c602291970246027a010c36d1fda40aa005c079000a41e40b9400981da1602000cc670002002c0ec800880170bcc01081330a9a043a004c0050882002403289ee8013166c005800508820024010811b0b6e17b401e89fb13ea00c422282d502aa27aa004c005001227f201ec005001302640814001888200f40a280c1096202640a6800b00020024010851913d627ec4f689f50b6e0cec077403d807a166c00580050882006c02380650202047405484b1009629cc5498a9113de2a241a081368097190c00485ed00ae27f2023c01b009e024433884410b36011c10d800b0096008408d85b70bda00c40268a18808f001416a8046809f03e432a803d009e0014220801b00b6040483880a880b7166c00584410212190c01085ed0b6e015c6ba8a8101b6285a02bc9e301b627b2027c03d0016013c00d8acb150628645498c3302121cec6b289fc809f03e432a800b00362b2c5418a1909ba0cd484a873b1fea00842db86d5097a2ada026c323156d00f601e800508820192025cacb1502354450b403d807a002c0a68245001200040bd802113fa27ec4f689eb1a5a16dc39d8ff505ba27d201ec039001600ac050814d019213040838009000200844f589f50a3204ea01cc00501d500d67e281491f6100a609e8005800a1ac401480bf00a600da014c053000a02fc358802902ea00b60338644805300a402980bf000a1ac40ba40298052014c00286b1017e019c01b402980a600143588007810e004a002c053000a00b4355800712560532003c02d0052001c0b6807f006a00140ee80af029900de0b080c6805f452c01a4029800e02fc01b8053009a02fc0038053001e00bc0148053006e02fc045859d024a01ea014c02f0d4a) (q (ReplayFast.packedGroup 1 0xe40158009000e2a24009812f01c200cc5488095003e00fc01c80050056000c076800f1e05001e080800b003e00a40068a6700222adc1af80250ee6) (ReplayFast.packedGroup 0 0x9000e2a2400089ef013200fc00c40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30379 : (runProg 6 (evenMask 217) (s30379,get4 s30379 0) p30379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h64 h72 h76 h79 h80 h99 h103 h106 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u88 88),(R (R (R Z4769 u8 8) u72 72) u79 79),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1962,Z5777,Z1962,Z1962⟩,⟨Z2818,(R Z6638 u44 44),Z2818,Z2818⟩⟩,⟨⟨Z183,(R Z4122 u79 79),Z183,Z183⟩,⟨Z1324,(R (R Z4847 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u124 Z2274 124),Z6078,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3028 124),(R (R Z6847 u64 64) u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z529,Z4266,Z529,Z529⟩,⟨(R u29 Z1468 29),(R Z5194 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2476 80),Z6244,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3326,Z7249,Z3326,Z3326⟩⟩,⟨⟨Z924,Z4507,Z924,Z924⟩,⟨(R u80 Z1644 80),Z5404,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2650 u60 60),(R Z6508 u44 44),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3635,Z7695,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3958,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1120,(R (R Z4787 u8 8) u72 72),Z1120,Z1120⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5962,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2843,Z6676,Z2843,Z2843⟩⟩,⟨⟨Z267,Z4152,Z267,Z267⟩,⟨Z1356,(R (R Z4867 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u109 Z2320 109),Z6126,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3081 124),Z6901,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4318,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1494 93),(R Z5249 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),Z6284,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3382,(R Z7323 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z969,Z4573,Z969,Z969⟩,⟨Z1751,Z5469,Z1751,Z1751⟩,⟨(R u124 Z2674 124),(R Z6542 u44 44),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3691,(R Z7741 u44 44),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3999 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,(R (R Z4807 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u103 Z2062 103),(R Z6002 u44 44),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6754,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4196 u79 79),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1396,(R (R Z4894 u8 8) u72 72),Z1396,Z1396⟩,⟨(R u45 Z2337 45),(R (R Z6166 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7017 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z722,Z4370,Z722,Z722⟩,⟨(R u29 Z1510 29),(R Z5308 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2531 49),Z6390,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,Z7374,Z3467,Z3467⟩⟩,⟨⟨Z993,(R Z4668 u106 106),Z993,Z993⟩,⟨Z1828,Z5598,Z1828,Z1828⟩,⟨Z2754,(R (R Z6574 u44 44) u99 99),Z2754,Z2754⟩,⟨Z3756,(R (R (R Z7775 u64 64) u99 99) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1223 24),(R (R Z4826 u8 8) u72 72),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z2159 u44 44),Z6035,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z2973 124),Z6808,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4232 u79 79),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1421 12),Z5106,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2409 109),(R Z6208 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3209,Z7185,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4432,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),Z5359,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),Z6430,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3547,(R (R Z7560 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z1009,Z4732,Z1009,Z1009⟩,⟨(R Z1865 u99 99),(R Z5691 u106 106),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2781,(R Z6604 u44 44),Z2781,Z2781⟩,⟨Z3810,(R (R (R Z7831 u44 44) u64 64) u128 128),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4773 u8 8) u72 72) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,Z5788,Z1969,Z1969⟩,⟨Z2822,(R (R (R Z6652 u44 44) u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R Z191 u76 76),Z4130,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1330,(R (R (R Z4852 u8 8) u72 72) u106 106),Z1330,Z1330⟩,⟨(R u45 Z2297 45),Z6086,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3032 124),(R Z6854 u99 99),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4280,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1477 29),(R Z5210 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2494 49),Z6256,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3337,(R (R Z7256 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z930,(R Z4526 u106 106),Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5422,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2654 u60 60),Z6516,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3645,(R (R (R Z7704 u64 64) u99 99) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3982 u8 8) u72 72) u79 79),Z35,Z35⟩,⟨(R Z1143 u88 88),(R (R Z4793 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5976,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u24 Z2850 24),Z6690,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z290,(R Z4164 u106 106),Z290,Z290⟩,⟨Z1360,(R (R Z4872 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u109 Z2324 109),(R Z6134 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3088 124),(R (R Z6916 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4333,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),(R Z5257 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2518 113),Z6350,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3433,Z7345,Z3433,Z3433⟩⟩,⟨⟨Z979,(R Z4593 u106 106),Z979,Z979⟩,⟨(R Z1762 u106 106),Z5477,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2693 49),Z6550,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3712,Z7746,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4004 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1198 u88 88),(R (R Z4812 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2070,Z6010,Z2070,Z2070⟩,⟨(R u49 Z2895 49),Z6758,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4203 u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1407,(R (R Z4900 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u109 Z2358 109),Z6178,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7106 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4386,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1530 93),Z5314,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2551 113),Z6406,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3493,Z7490,Z3493,Z3493⟩⟩,⟨⟨Z997,Z4680,Z997,Z997⟩,⟨Z1837,(R Z5610 u106 106),Z1837,Z1837⟩,⟨Z2764,(R Z6582 u99 99),Z2764,Z2764⟩,⟨Z3762,(R (R (R Z7790 u64 64) u99 99) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4030 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z6050,Z2209,Z2209⟩,⟨(R u124 Z2985 124),Z6812,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4239 u79 79),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1430 12),Z5125,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2420 109),Z6216,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3235 u64 64),(R Z7206 u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4450,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5375 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),Z6438,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3575,(R (R Z7587 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z1023,(R (R Z4754 u8 8) u72 72),Z1023,Z1023⟩,⟨(R Z1869 u99 99),Z5715,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2785,Z6612,Z2785,Z2785⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,(R (R (R Z4778 u8 8) u72 72) u79 79),Z1091,Z1091⟩,⟨Z1974,(R Z5852 u106 106),Z1974,Z1974⟩,⟨(R u103 Z2829 103),Z6660,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u1 Z206 1),Z4138,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1346,(R (R Z4857 u8 8) u72 72),Z1346,Z1346⟩,⟨(R u45 Z2312 45),Z6094,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3037,Z6858,Z3037,Z3037⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4297,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1486 93),(R Z5220 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R Z6266 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,Z7266,Z3352,Z3352⟩⟩,⟨⟨Z934,Z4546,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5439,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2663 124),Z6528,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3661,(R (R (R Z7717 u44 44) u64 64) u128 128),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3988 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R (R Z4798 u8 8) u72 72),Z1148,Z1148⟩,⟨Z2042,Z5988,Z2042,Z2042⟩,⟨(R u24 Z2859 24),(R (R Z6698 u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z294 u72 72),Z4176,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1370,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1370,Z1370⟩,⟨Z2329,Z6148,Z2329,Z2329⟩,⟨(R u124 Z3098 124),(R (R Z6958 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4348,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5273 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),(R Z6366 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3454,(R Z7353 u99 99),Z3454,Z3454⟩⟩,⟨⟨Z984,Z4602,Z984,Z984⟩,⟨Z1789,Z5526,Z1789,Z1789⟩,⟨(R u113 Z2719 113),Z6558,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3719,(R (R (R Z7753 u44 44) u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4010 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1205 24),(R (R Z4816 u8 8) u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u45 Z2084 45),Z6018,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),(R Z6772 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4216 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R Z5072 u79 79),Z1411,Z1411⟩,⟨(R u109 Z2365 109),Z6190,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3181 u64 64),(R (R (R Z7157 u44 44) u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4402,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1534 93),Z5325,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),(R Z6414 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3500,(R Z7515 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u24 Z1001 24),Z4692,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1857,Z5619,Z1857,Z1857⟩,⟨Z2772,(R Z6590 u99 99),Z2772,Z2772⟩,⟨Z3767,Z7803,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4035 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1293 93),(R (R Z4837 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,Z6062,Z2225,Z2225⟩,⟨Z2999,Z6831,Z2999,Z2999⟩⟩,⟨⟨(R Z510 u106 106),(R Z4250 u79 79),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1444,Z5148,Z1444,Z1444⟩,⟨(R (R Z2457 u16 16) u44 44),Z6226,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3260 u128 128),Z7219,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z905,Z4467,Z905,Z905⟩,⟨(R u93 Z1583 93),Z5380,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2602 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3613,(R (R Z7611 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z1030,(R (R Z4758 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5723,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2796,Z6620,Z2796,Z2796⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1107 24),(R (R (R Z4783 u8 8) u72 72) u79 79),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2011 103),Z5954,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2833 103),Z6668,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4143,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,(R (R Z4862 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u109 Z2316 109),Z6106,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,(R Z6863 u44 44),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z579 12),Z4310,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1490 93),(R Z5231 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),Z6274,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3372,(R (R Z7291 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z959,Z4553,Z959,Z959⟩,⟨Z1734,Z5448,Z1734,Z1734⟩,⟨(R u124 Z2669 124),(R Z6534 u99 99),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3677,(R (R Z7734 u44 44) u99 99),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3994 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1158 24),(R (R Z4802 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2057 103),(R Z5994 u99 99),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2878,(R (R Z6708 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z298,Z4188,Z298,Z298⟩,⟨Z1383,(R (R Z4889 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u45 Z2333 45),Z6156,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3102 124),(R (R (R Z7008 u64 64) u99 99) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4362,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),(R Z5283 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),Z6380,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3460,(R Z7362 u99 99),Z3460,Z3460⟩⟩,⟨⟨Z989,Z4618,Z989,Z989⟩,⟨Z1821,Z5575,Z1821,Z1821⟩,⟨Z2736,(R (R Z6568 u64 64) u128 128),Z2736,Z2736⟩,⟨Z3735,(R Z7770 u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4014 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1212 24),(R (R Z4821 u8 8) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2133 u106 106),(R (R Z6028 u64 64) u128 128),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2964,(R Z6799 u44 44),Z2964,Z2964⟩⟩,⟨⟨Z459,(R (R Z4226 u79 79) u106 106),Z459,Z459⟩,⟨Z1415,(R Z5081 u106 106),Z1415,Z1415⟩,⟨(R u45 Z2386 45),(R Z6200 u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3205 u128 128),Z7178,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z830,Z4418,Z830,Z830⟩,⟨(R u29 Z1554 29),Z5343,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2574,(R Z6422 u44 44),Z2574,Z2574⟩,⟨Z3519,(R (R (R Z7538 u64 64) u99 99) u128 128),Z3519,Z3519⟩⟩,⟨⟨Z1005,Z4719,Z1005,Z1005⟩,⟨Z1861,(R Z5636 u106 106),Z1861,Z1861⟩,⟨Z2776,(R (R (R Z6598 u64 64) u99 99) u128 128),Z2776,Z2776⟩,⟨Z3794,(R (R Z7817 u64 64) u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4044 u8 8) u72 72),Z141,Z141⟩,⟨Z1316,(R (R (R Z4842 u8 8) u72 72) u106 106),Z1316,Z1316⟩,⟨(R Z2239 u99 99),Z6070,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3017,Z6840,Z3017,Z3017⟩⟩,⟨⟨(R u12 Z518 12),Z4256,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u124 Z1452 124),Z5161,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6231 u64 64) u128 128),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3318,(R Z7241 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z920,(R Z4487 u106 106),Z920,Z920⟩,⟨Z1606,Z5388,Z1606,Z1606⟩,⟨(R u113 Z2616 113),(R Z6498 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3619,(R Z7688 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z4764 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1937,Z5757,Z1937,Z1937⟩,⟨(R Z2810 u39 39),(R Z6630 u44 44),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1042,(R (R (R Z4770 u8 8) u72 72) u79 79),Z1042,Z1042⟩,⟨Z1963,Z5779,Z1963,Z1963⟩,⟨(R u103 Z2819 103),(R Z6644 u44 44),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4123 u79 79),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1327,(R (R Z4848 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u124 Z2276 124),Z6080,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3029 124),(R Z6848 u99 99),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z531,Z4268,Z531,Z531⟩,⟨(R u29 Z1472 29),(R Z5198 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u80 Z2479 80),Z6250,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3328,(R Z7250 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z926,Z4510,Z926,Z926⟩,⟨(R (R Z1654 u88 88) u128 128),Z5413,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2651,Z6510,Z2651,Z2651⟩,⟨Z3639,(R (R Z7696 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3978 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1131,(R (R Z4789 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5964,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u24 Z2844 24),Z6678,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z268 u8 8),Z4156,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1357,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1357,Z1357⟩,⟨(R u109 Z2321 109),Z6128,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3082 124),Z6903,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z618,Z4319,Z618,Z618⟩,⟨(R u93 Z1495 93),(R (R Z5251 u79 79) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z6288,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3384,(R (R Z7331 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z970,Z4576,Z970,Z970⟩,⟨(R Z1759 u106 106),(R Z5474 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2677,(R Z6544 u44 44),Z2677,Z2677⟩,⟨Z3707,Z7742,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4000 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1195 u88 88),(R (R Z4808 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2064 103),(R Z6004 u44 44),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6755 u99 99),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4198 u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1401,(R (R Z4896 u8 8) u72 72),Z1401,Z1401⟩,⟨(R u45 Z2338 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7021 u44 44) u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z745 u16 16),Z4374,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5309 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z6394,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,Z7375,Z3488,Z3488⟩⟩,⟨⟨(R u24 Z994 24),(R Z4670 u106 106),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1830,Z5599,Z1830,Z1830⟩,⟨Z2757,(R (R Z6576 u44 44) u99 99),Z2757,Z2757⟩,⟨Z3758,(R (R Z7776 u44 44) u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z4828 u8 8) u72 72),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z2160 u44 44),Z6036,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 Z2976 124),(R Z6809 u99 99),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4234 u79 79),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1424,Z5111,Z1424,Z1424⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6210,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3211,(R (R Z7187 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4434,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5363,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3564,Z7578,Z3564,Z3564⟩⟩,⟨⟨Z1017,(R (R (R Z4751 u8 8) u72 72) u79 79),Z1017,Z1017⟩,⟨(R Z1866 u99 99),Z5708,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2782,Z6606,Z2782,Z2782⟩,⟨Z3811,(R (R Z7836 u64 64) u128 128),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4774 u8 8) u72 72) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,(R Z5796 u106 106),Z1971,Z1971⟩,⟨(R u103 Z2823 103),Z6654,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4132,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1335,(R (R Z4853 u8 8) u72 72),Z1335,Z1335⟩,⟨(R u45 Z2298 45),Z6088,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3033 124),(R (R (R Z6855 u64 64) u99 99) u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4286 u106 106),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1483 29),(R Z5213 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2495 49),(R Z6258 u99 99),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3339,(R Z7257 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z931,(R Z4527 u106 106),Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5433,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2659 124),Z6518,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3649,Z7706,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3983 u8 8) u72 72) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1144 u88 88),(R (R Z4794 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5978,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2852,Z6692,Z2852,Z2852⟩⟩,⟨⟨Z291,Z4167,Z291,Z291⟩,⟨Z1364,(R (R Z4874 u8 8) u72 72),Z1364,Z1364⟩,⟨(R u109 Z2325 109),(R Z6136 u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3092 124),(R (R Z6931 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4334,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5268 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),Z6358,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3434,(R Z7346 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z980,(R Z4594 u106 106),Z980,Z980⟩,⟨(R Z1763 u106 106),Z5479,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2708 113),Z6552,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3715,(R (R Z7747 u64 64) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4006 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1199 u88 88),(R (R Z4813 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2073,Z6012,Z2073,Z2073⟩,⟨(R u113 Z2921 113),Z6766,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4206 u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1408,(R (R Z4903 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u109 Z2359 109),Z6180,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7136 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z819 80),Z4388,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1531 93),Z5317,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),Z6408,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,(R Z7494 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z998,Z4687,Z998,Z998⟩,⟨(R Z1842 u44 44),Z5613,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2768,(R Z6584 u99 99),Z2768,Z2768⟩,⟨Z3763,(R Z7797 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4031 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2211 u44 44),Z6052,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z2987 124),(R (R Z6817 u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4240 u79 79),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1440,Z5129,Z1440,Z1440⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6218,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3237,Z7210,Z3237,Z3237⟩⟩,⟨⟨Z883,Z4462,Z883,Z883⟩,⟨(R u29 Z1569 29),Z5376,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2589 49),Z6440,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3589,(R (R Z7596 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z1024,(R (R Z4755 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1870,(R Z5718 u106 106),Z1870,Z1870⟩,⟨Z2786,Z6614,Z2786,Z2786⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R (R (R Z4779 u8 8) u72 72) u79 79),Z1095,Z1095⟩,⟨Z1975,Z5871,Z1975,Z1975⟩,⟨(R u103 Z2830 103),Z6662,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u1 Z207 1),Z4139,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1347,(R (R Z4858 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u109 Z2313 109),Z6096,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,Z6859,Z3038,Z3038⟩⟩,⟨⟨(R u12 Z567 12),Z4300,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1487 93),(R Z5221 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),(R Z6268 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3353,(R (R Z7271 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z936,Z4548,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5441,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2665 124),(R (R Z6530 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3670,(R (R Z7722 u64 64) u128 128),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3990 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1149 24),(R (R Z4799 u8 8) u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2044,Z5990,Z2044,Z2044⟩,⟨Z2867,(R (R Z6700 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z295 u72 72),Z4184,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1376,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1376,Z1376⟩,⟨(R u45 Z2330 45),Z6150,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z6970 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4350,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5275 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),(R Z6368 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,Z7354,Z3455,Z3455⟩⟩,⟨⟨Z985,Z4604,Z985,Z985⟩,⟨(R Z1791 u39 39),Z5530,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2720 113),Z6560,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3722,(R (R Z7758 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4011 u8 8) u72 72),Z87,Z87⟩,⟨(R u24 Z1206 24),(R (R Z4817 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u45 Z2090 45),Z6020,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2942,Z6773,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z441 65),(R Z4218 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z5075,Z1412,Z1412⟩,⟨Z2382,Z6194,Z2382,Z2382⟩,⟨(R Z3182 u64 64),(R (R Z7169 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4408,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1535 93),Z5328,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),(R Z6416 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3501,Z7516,Z3501,Z3501⟩⟩,⟨⟨(R u24 Z1002 24),Z4703,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1858,Z5621,Z1858,Z1858⟩,⟨Z2773,(R Z6592 u99 99),Z2773,Z2773⟩,⟨Z3771,(R (R Z7807 u64 64) u128 128),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4036 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1299 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2236 u99 99),Z6064,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3011,(R Z6832 u44 44),Z3011,Z3011⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4251 u79 79),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u124 Z1446 124),(R Z5150 u106 106),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6228,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3261 u128 128),Z7224,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z906,Z4476,Z906,Z906⟩,⟨(R u93 Z1590 93),Z5381,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,(R (R (R Z7617 u44 44) u64 64) u128 128),Z3614,Z3614⟩⟩,⟨⟨Z1031,(R (R Z4759 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1924,(R Z5734 u106 106),Z1924,Z1924⟩,⟨Z2802,Z6624,Z2802,Z2802⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3894 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1108 24),(R (R Z4784 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2013 103),Z5956,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2835,(R (R Z6670 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨Z247,Z4144,Z247,Z247⟩,⟨Z1353,(R (R Z4863 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u109 Z2317 109),Z6114,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,(R (R (R Z6868 u44 44) u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4312,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1491 93),(R Z5235 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),Z6276,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3373,Z7309,Z3373,Z3373⟩⟩,⟨⟨Z960,Z4556,Z960,Z960⟩,⟨Z1735,Z5454,Z1735,Z1735⟩,⟨(R u124 Z2671 124),(R Z6536 u99 99),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3679,(R Z7736 u99 99),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3995 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1160,(R (R Z4803 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u103 Z2058 103),(R Z5996 u99 99),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2887 u128 128),(R (R Z6710 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4190 u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1388,(R (R Z4890 u8 8) u72 72),Z1388,Z1388⟩,⟨(R u45 Z2334 45),Z6158,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7009 u44 44),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u80 Z712 80),Z4364,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1507 29),(R (R Z5294 u79 79) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),Z6382,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,(R Z7364 u99 99),Z3462,Z3462⟩⟩,⟨⟨(R u24 Z990 24),Z4620,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1822,Z5586,Z1822,Z1822⟩,⟨Z2748,(R Z6570 u99 99),Z2748,Z2748⟩,⟨Z3737,(R Z7771 u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4015 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1214 24),(R (R Z4822 u8 8) u72 72),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2156,Z6030,Z2156,Z2156⟩,⟨Z2965,Z6800,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4227 u79 79) u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1416 12),Z5084,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2394 45),Z6202,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3206 u128 128),(R Z7179 u99 99),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4422,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5345 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,(R Z6424 u44 44),Z2575,Z2575⟩,⟨Z3531,(R (R Z7545 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u24 Z1006 24),Z4720,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1862,Z5652,Z1862,Z1862⟩,⟨Z2777,(R (R (R Z6599 u64 64) u99 99) u128 128),Z2777,Z2777⟩,⟨Z3795,(R (R (R Z7822 u44 44) u64 64) u128 128),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4046 u8 8) u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1321,(R (R Z4843 u8 8) u72 72),Z1321,Z1321⟩,⟨(R Z2240 u99 99),Z6072,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3018,(R Z6841 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z519 12),Z4260,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u124 Z1454 124),(R Z5176 u106 106),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u80 Z2468 80),(R (R Z6232 u64 64) u128 128),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3319,Z7243,Z3319,Z3319⟩⟩,⟨⟨Z921,Z4490,Z921,Z921⟩,⟨(R u24 Z1617 24),Z5389,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2626 u99 99),(R Z6500 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3620,Z7689,Z3620,Z3620⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z4766 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1940,(R Z5770 u106 106),Z1940,Z1940⟩,⟨Z2815,(R Z6632 u44 44),Z2815,Z2815⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z4771 u8 8) u72 72) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1964,Z5784,Z1964,Z1964⟩,⟨Z2820,(R Z6648 u44 44),Z2820,Z2820⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4124 u79 79),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1328,(R (R Z4849 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u124 Z2285 124),Z6082,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3030 124),(R (R Z6849 u44 44) u99 99),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z554,Z4276,Z554,Z554⟩,⟨(R u29 Z1473 29),(R Z5204 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2482 u128 128),Z6252,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3331,Z7251,Z3331,Z3331⟩⟩,⟨⟨Z927,Z4511,Z927,Z927⟩,⟨Z1659,Z5414,Z1659,Z1659⟩,⟨(R Z2652 u60 60),Z6512,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3641,(R Z7697 u99 99),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3979 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,(R (R Z4790 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5968,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2846,Z6680,Z2846,Z2846⟩⟩,⟨⟨(R Z270 u8 8),(R Z4162 u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1358,(R (R Z4870 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u109 Z2322 109),Z6130,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3086 124),Z6907,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4322,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R Z5254 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),(R (R Z6289 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,Z7343,Z3385,Z3385⟩⟩,⟨⟨Z971,Z4584,Z971,Z971⟩,⟨(R Z1760 u106 106),Z5475,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2682 49),Z6546,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3708,Z7743,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4002 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1196 u88 88),(R (R Z4809 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2067,Z6006,Z2067,Z2067⟩,⟨(R (R Z2892 u88 88) u128 128),Z6756,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4200 u79 79),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1404,(R (R Z4897 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u45 Z2339 45),Z6170,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7030 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4376,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5312 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3489,(R (R Z7376 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u24 Z995 24),(R Z4671 u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1831,Z5604,Z1831,Z1831⟩,⟨Z2762,(R Z6578 u99 99),Z2762,Z2762⟩,⟨Z3759,(R (R (R (R Z7781 u44 44) u64 64) u99 99) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4027 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1254,(R (R Z4829 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2162 u44 44),Z6038,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2979,Z6810,Z2979,Z2979⟩⟩,⟨⟨Z478,(R Z4235 u79 79),Z478,Z478⟩,⟨(R u12 Z1425 12),Z5117,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2411 109),Z6212,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3228,Z7204,Z3228,Z3228⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4442 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z5369,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),Z6434,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3566,Z7580,Z3566,Z3566⟩⟩,⟨⟨Z1018,(R (R Z4752 u8 8) u72 72),Z1018,Z1018⟩,⟨(R Z1867 u99 99),(R Z5710 u106 106),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2783,Z6608,Z2783,Z2783⟩,⟨Z3813,(R (R Z7848 u64 64) u128 128),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4775 u8 8) u72 72) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,(R Z5800 u106 106),Z1972,Z1972⟩,⟨(R u103 Z2827 103),Z6656,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4134,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1337,(R (R Z4854 u8 8) u72 72),Z1337,Z1337⟩,⟨(R u45 Z2302 45),Z6090,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3034 124),(R Z6856 u44 44),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4288 u106 106),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1484 93),(R (R Z5215 u79 79) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2498 49),(R Z6260 u99 99),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3341,(R Z7259 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z932,Z4531,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5434,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2660,Z6522,Z2660,Z2660⟩,⟨Z3651,Z7707,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3984 u8 8) u72 72) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1145 u88 88),(R (R Z4795 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2030,Z5980,Z2030,Z2030⟩,⟨(R u24 Z2853 24),Z6694,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z292,Z4171,Z292,Z292⟩,⟨Z1368,(R (R Z4875 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u109 Z2326 109),Z6138,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3093 124),Z6948,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4336,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R (R Z5270 u79 79) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2521 113),Z6362,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3451,Z7348,Z3451,Z3451⟩⟩,⟨⟨Z982,(R Z4596 u106 106),Z982,Z982⟩,⟨(R Z1786 u39 39),(R Z5490 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2713 113),Z6554,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3716,(R Z7748 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4007 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1202 24),(R (R Z4814 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2082 u72 72),Z6014,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2927 113),(R Z6770 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4207 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,(R Z5064 u79 79),Z1409,Z1409⟩,⟨(R u109 Z2363 109),Z6182,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,(R (R (R Z7144 u64 64) u99 99) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4394 u106 106),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1532 93),Z5318,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),Z6410,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,Z7495,Z3496,Z3496⟩⟩,⟨⟨Z999,Z4688,Z999,Z999⟩,⟨Z1855,Z5616,Z1855,Z1855⟩,⟨Z2769,(R Z6586 u99 99),Z2769,Z2769⟩,⟨Z3764,(R Z7798 u44 44),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4032 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),(R (R Z4834 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2212 u44 44),Z6058,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2990,Z6829,Z2990,Z2990⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4246 u79 79),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1441,Z5138,Z1441,Z1441⟩,⟨Z2435,Z6220,Z2435,Z2435⟩,⟨(R Z3258 u128 128),(R (R Z7214 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z894,Z4463,Z894,Z894⟩,⟨(R u93 Z1580 93),Z5377,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),Z6442,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3591,(R (R (R Z7604 u64 64) u99 99) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z1025,(R (R Z4756 u8 8) u72 72),Z1025,Z1025⟩,⟨(R Z1894 u39 39),Z5719,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2787,Z6616,Z2787,Z2787⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1096 24),(R (R (R Z4780 u8 8) u72 72) u79 79),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1976,Z5875,Z1976,Z1976⟩,⟨Z2831,Z6664,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z221 65),Z4140,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,(R (R Z4859 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u109 Z2314 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,Z6861,Z3041,Z3041⟩⟩,⟨⟨(R u12 Z568 12),Z4306,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1488 93),(R Z5223 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),Z6270,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,(R (R (R Z7277 u44 44) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z941,Z4551,Z941,Z941⟩,⟨Z1712,Z5442,Z1712,Z1712⟩,⟨Z2667,(R (R Z6532 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3671,(R (R Z7726 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3991 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1154 24),(R (R Z4800 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2047,Z5992,Z2047,Z2047⟩,⟨Z2869,Z6704,Z2869,Z2869⟩⟩,⟨⟨(R Z296 u72 72),Z4186,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1380,(R (R (R Z4887 u8 8) u72 72) u106 106),Z1380,Z1380⟩,⟨(R u45 Z2331 45),Z6152,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6985 u44 44),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4354,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5279 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),(R Z6374 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3456,Z7356,Z3456,Z3456⟩⟩,⟨⟨Z986,Z4608,Z986,Z986⟩,⟨Z1818,Z5550,Z1818,Z1818⟩,⟨Z2731,Z6564,Z2731,Z2731⟩,⟨Z3724,(R (R Z7762 u64 64) u128 128),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4012 u8 8) u72 72),Z88,Z88⟩,⟨(R u24 Z1208 24),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 Z2121 109),Z6024,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z6793,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),(R Z4219 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z5078,Z1413,Z1413⟩,⟨(R u45 Z2383 45),Z6196,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3183,Z7175,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4414,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1536 93),Z5330,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2557 113),Z6418,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3505,(R (R Z7521 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z1003,Z4706,Z1003,Z1003⟩,⟨Z1859,Z5623,Z1859,Z1859⟩,⟨Z2774,(R Z6594 u99 99),Z2774,Z2774⟩,⟨Z3773,Z7808,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4042 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,(R (R Z4839 u8 8) u72 72),Z1304,Z1304⟩,⟨(R Z2237 u99 99),(R Z6066 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3012,Z6833,Z3012,Z3012⟩⟩,⟨⟨Z512,(R Z4252 u79 79),Z512,Z512⟩,⟨(R u124 Z1448 124),Z5153,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6229 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3263,Z7238,Z3263,Z3263⟩⟩,⟨⟨Z907,Z4478,Z907,Z907⟩,⟨(R u93 Z1592 93),(R Z5383 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2612 113),Z6494,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3615,(R (R Z7626 u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨Z1035,(R (R (R Z4761 u8 8) u72 72) u106 106),Z1035,Z1035⟩,⟨Z1931,Z5748,Z1931,Z1931⟩,⟨Z2805,(R (R Z6626 u64 64) u128 128),Z2805,Z2805⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3922,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1111 24),(R (R Z4785 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2019 103),Z5958,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2840,(R (R Z6672 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z255,Z4146,Z255,Z255⟩,⟨Z1354,(R (R Z4864 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u109 Z2318 109),Z6118,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,(R (R Z6873 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4314,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1492 93),(R Z5238 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),Z6278,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3375,(R (R Z7319 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z967,(R Z4564 u106 106),Z967,Z967⟩,⟨Z1736,Z5460,Z1736,Z1736⟩,⟨(R u124 Z2672 124),Z6538,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3689,(R Z7739 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3996 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,(R (R Z4804 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u103 Z2059 103),Z5998,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6712 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z300,(R Z4192 u79 79),Z300,Z300⟩,⟨Z1394,(R (R Z4892 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u45 Z2335 45),Z6160,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7011,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u80 Z713 80),Z4366,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1508 29),(R (R Z5296 u79 79) u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),Z6384,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3463,(R (R (R Z7369 u64 64) u99 99) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z991,(R Z4651 u106 106),Z991,Z991⟩,⟨Z1824,Z5588,Z1824,Z1824⟩,⟨Z2749,(R Z6572 u99 99),Z2749,Z2749⟩,⟨Z3738,(R Z7772 u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4016 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1216 24),(R (R Z4824 u8 8) u72 72),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2157 u44 44),Z6032,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2968 u60 60),(R (R Z6805 u64 64) u128 128),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z466,(R Z4230 u79 79),Z466,Z466⟩,⟨Z1418,Z5089,Z1418,Z1418⟩,⟨(R u45 Z2395 45),Z6204,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3207 u128 128),Z7180,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4426,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z5348,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),Z6426,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3545,(R (R (R Z7551 u44 44) u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R u24 Z1007 24),Z4730,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1863,Z5653,Z1863,Z1863⟩,⟨Z2778,(R (R (R Z6600 u64 64) u99 99) u128 128),Z2778,Z2778⟩,⟨Z3799,(R (R (R Z7826 u44 44) u64 64) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4047 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1322,(R (R Z4844 u8 8) u72 72),Z1322,Z1322⟩,⟨(R Z2241 u99 99),(R Z6074 u44 44),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3023 u60 60),Z6843,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4262,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u124 Z1457 124),Z5188,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u80 Z2470 80),Z6238,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3320,(R (R Z7247 u64 64) u128 128),Z3320,Z3320⟩⟩,⟨⟨Z922,Z4494,Z922,Z922⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5399 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2628,Z6504,Z2628,Z2628⟩,⟨Z3632,(R Z7690 u44 44),Z3632,Z3632⟩⟩,⟨⟨Z1039,(R (R Z4767 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1943,(R Z5773 u106 106),Z1943,Z1943⟩,⟨(R u103 Z2816 103),(R Z6634 u44 44),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1065,(R (R (R Z4772 u8 8) u72 72) u79 79),Z1065,Z1065⟩,⟨Z1966,Z5785,Z1966,Z1966⟩,⟨(R u103 Z2821 103),(R (R (R Z6650 u44 44) u64 64) u128 128),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z190 u72 72),Z4126,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1329,(R (R Z4850 u8 8) u72 72),Z1329,Z1329⟩,⟨(R (R Z2290 u76 76) u106 106),Z6084,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u124 Z3031 124),(R Z6851 u99 99),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z558,Z4277,Z558,Z558⟩,⟨(R u29 Z1476 29),(R Z5207 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2490 49),Z6254,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,Z7255,Z3333,Z3333⟩⟩,⟨⟨Z929,Z4516,Z929,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5418,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2653 u60 60),Z6514,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3642,(R Z7699 u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3980 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z4792 u8 8) u72 72) u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2027 103),Z5974,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u24 Z2847 24),(R (R Z6688 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z281,(R Z4163 u106 106),Z281,Z281⟩,⟨Z1359,(R (R Z4871 u8 8) u72 72),Z1359,Z1359⟩,⟨(R u109 Z2323 109),Z6132,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3087 124),(R Z6910 u44 44),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4332,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),(R Z5256 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3390,(R Z7344 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z972,Z4588,Z972,Z972⟩,⟨Z1761,Z5476,Z1761,Z1761⟩,⟨(R u49 Z2687 49),Z6548,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3710,Z7744,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4003 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1197 u88 88),(R (R Z4811 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2068,Z6008,Z2068,Z2068⟩,⟨Z2893,(R Z6757 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R u103 Z342 103),(R Z4202 u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1406,(R (R Z4899 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u109 Z2357 109),Z6172,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7035 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4384,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1529 93),Z5313,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3491,(R (R (R Z7382 u44 44) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u24 Z996 24),Z4676,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1834,Z5608,Z1834,Z1834⟩,⟨Z2763,(R Z6580 u99 99),Z2763,Z2763⟩,⟨Z3760,(R (R (R Z7786 u64 64) u99 99) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4028 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨(R u124 Z2983 124),(R Z6811 u44 44),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z502,(R Z4237 u79 79),Z502,Z502⟩,⟨(R u12 Z1427 12),Z5118,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6214,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3234 u64 64),Z7205,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4444 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),Z5373,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),Z6436,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3572,Z7582,Z3572,Z3572⟩⟩,⟨⟨Z1019,(R (R Z4753 u8 8) u72 72),Z1019,Z1019⟩,⟨(R Z1868 u99 99),Z5713,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2784,Z6610,Z2784,Z2784⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R (R (R (R Z4777 u8 8) u72 72) u79 79) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,(R Z5848 u106 106),Z1973,Z1973⟩,⟨Z2828,Z6658,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z195 1),Z4136,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,(R (R Z4855 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u45 Z2303 45),Z6092,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3035 124),Z6857,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4294,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5218 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),Z6264,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,(R (R (R Z7264 u64 64) u99 99) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z933,Z4540,Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2662 124),Z6524,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3656,(R (R Z7711 u64 64) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3986 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),(R (R Z4797 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2041,Z5986,Z2041,Z2041⟩,⟨(R u24 Z2856 24),Z6696,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z293,Z4174,Z293,Z293⟩,⟨Z1369,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1369,Z1369⟩,⟨(R u109 Z2328 109),Z6146,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3094 124),Z6954,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z671,(R Z4342 u106 106),Z671,Z671⟩,⟨(R u29 Z1501 29),(R Z5271 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,Z6364,Z2522,Z2522⟩,⟨Z3452,(R (R Z7352 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z983,Z4600,Z983,Z983⟩,⟨(R Z1788 u39 39),Z5522,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2714 113),Z6556,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3718,(R Z7749 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4008 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1203 24),(R (R Z4815 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2083,Z6016,Z2083,Z2083⟩,⟨(R u113 Z2928 113),Z6771,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4212 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,(R Z5069 u79 79),Z1410,Z1410⟩,⟨(R u109 Z2364 109),Z6184,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3180 u64 64),(R (R Z7151 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4400,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1533 93),Z5323,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),Z6412,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3498,(R (R Z7500 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u24 Z1000 24),Z4691,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1856,(R Z5618 u106 106),Z1856,Z1856⟩,⟨Z2771,(R Z6588 u99 99),Z2771,Z2771⟩,⟨Z3765,(R (R (R Z7802 u44 44) u64 64) u128 128),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4034 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),(R (R Z4836 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2215,Z6060,Z2215,Z2215⟩,⟨(R Z2997 u106 106),(R Z6830 u99 99),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4248 u79 79),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u124 Z1443 124),Z5139,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6222,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3259 u128 128),Z7216,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z904,Z4466,Z904,Z904⟩,⟨(R u93 Z1581 93),Z5378,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),Z6444,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3595,Z7607,Z3595,Z3595⟩⟩,⟨⟨Z1029,(R (R Z4757 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5721,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2789,Z6618,Z2789,Z2789⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1099 24),(R (R (R Z4782 u8 8) u72 72) u79 79),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2007 103),(R (R Z5950 u64 64) u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2832 103),Z6666,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z226 65),Z4142,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1349,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1349,Z1349⟩,⟨(R u109 Z2315 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,(R (R Z6862 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z573 12),Z4308,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1489 93),(R Z5225 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),Z6272,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,Z7290,Z3359,Z3359⟩⟩,⟨⟨Z958,Z4552,Z958,Z958⟩,⟨Z1723,Z5443,Z1723,Z1723⟩,⟨(R u124 Z2668 124),(R Z6533 u99 99),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3675,(R Z7733 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3992 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1155 24),(R (R Z4801 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5993 u99 99),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2872,(R (R Z6706 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R Z297 u72 72),Z4187,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1381,(R (R (R Z4888 u8 8) u72 72) u106 106),Z1381,Z1381⟩,⟨(R u45 Z2332 45),Z6154,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6994 u44 44),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z696,Z4356,Z696,Z696⟩,⟨(R u29 Z1505 29),(R Z5281 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z6378,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3458,(R (R Z7361 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z988,Z4616,Z988,Z988⟩,⟨Z1819,(R Z5570 u106 106),Z1819,Z1819⟩,⟨Z2734,(R (R Z6566 u64 64) u128 128),Z2734,Z2734⟩,⟨Z3733,(R (R Z7769 u44 44) u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4013 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1210 24),(R (R Z4820 u8 8) u72 72),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2122 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2963,Z6795,Z2963,Z2963⟩⟩,⟨⟨(R u65 Z447 65),(R Z4220 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,Z5079,Z1414,Z1414⟩,⟨(R u45 Z2385 45),(R Z6198 u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3201,Z7177,Z3201,Z3201⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4415,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1553,Z5342,Z1553,Z1553⟩,⟨(R u113 Z2558 113),Z6420,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3506,(R Z7524 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z1004,Z4716,Z1004,Z1004⟩,⟨Z1860,(R Z5634 u106 106),Z1860,Z1860⟩,⟨Z2775,(R Z6596 u99 99),Z2775,Z2775⟩,⟨Z3793,(R (R Z7811 u64 64) u128 128),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4043 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1307,(R (R Z4840 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2238,(R Z6068 u99 99),Z2238,Z2238⟩,⟨Z3016,(R (R Z6838 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z517 12),Z4254,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1450,(R Z5158 u106 106),Z1450,Z1450⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6230 u64 64) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3317,Z7240,Z3317,Z3317⟩⟩,⟨⟨Z908,(R Z4486 u106 106),Z908,Z908⟩,⟨(R u93 Z1594 93),Z5386,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2614 113),Z6496,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3618,(R (R Z7629 u64 64) u128 128),Z3618,Z3618⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z4762 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1936,(R Z5754 u106 106),Z1936,Z1936⟩,⟨Z2809,(R (R Z6628 u64 64) u128 128),Z2809,Z2809⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3927,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R (R Z4786 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u103 Z2023 103),Z5960,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2841,Z6674,Z2841,Z2841⟩⟩,⟨⟨Z256,Z4148,Z256,Z256⟩,⟨Z1355,(R (R Z4866 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u109 Z2319 109),Z6120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3080 124),(R (R Z6877 u64 64) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4316,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1493 93),(R Z5245 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),Z6280,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3378,Z7321,Z3378,Z3378⟩⟩,⟨⟨Z968,Z4568,Z968,Z968⟩,⟨Z1737,Z5464,Z1737,Z1737⟩,⟨Z2673,Z6540,Z2673,Z2673⟩,⟨Z3690,(R (R (R Z7740 u64 64) u99 99) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3998 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1186,(R (R (R Z4806 u8 8) u72 72) u106 106),Z1186,Z1186⟩,⟨(R u103 Z2061 103),Z6000,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2889 u88 88),Z6723,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4194 u79 79),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1395,(R (R Z4893 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u45 Z2336 45),Z6164,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3105,(R (R Z7015 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z714,Z4368,Z714,Z714⟩,⟨(R u29 Z1509 29),(R (R Z5297 u79 79) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),Z6386,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,Z7371,Z3465,Z3465⟩⟩,⟨⟨Z992,(R Z4656 u106 106),Z992,Z992⟩,⟨Z1825,Z5589,Z1825,Z1825⟩,⟨Z2750,(R (R Z6573 u44 44) u99 99),Z2750,Z2750⟩,⟨Z3741,(R Z7774 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1219 24),(R (R Z4825 u8 8) u72 72),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2158 u44 44),Z6034,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2970 u60 60),Z6807,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4231 u79 79),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1419 12),Z5093,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2398 45),(R Z6206 u44 44),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3208 u128 128),(R Z7181 u44 44),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4430,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1557 29),Z5353,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2577 49),Z6428,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3546,(R (R Z7556 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u24 Z1008 24),Z4731,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1864,Z5674,Z1864,Z1864⟩,⟨Z2780,(R Z6602 u44 44),Z2780,Z2780⟩,⟨Z3800,(R (R (R Z7829 u44 44) u64 64) u128 128),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4048 u8 8) u72 72),Z177,Z177⟩,⟨Z1323,(R (R Z4845 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2273,(R Z6076 u44 44),Z2273,Z2273⟩,⟨(R u124 Z3026 124),Z6846,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z525,Z4265,Z525,Z525⟩,⟨(R Z1460 u76 76),(R Z5193 u79 79),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u80 Z2474 80),Z6242,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3321,(R Z7248 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z923,Z4506,Z923,Z923⟩,⟨(R u80 Z1638 80),(R Z5401 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2649 u60 60),(R Z6506 u44 44),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3633,Z7691,Z3633,Z3633⟩⟩,⟨⟨(R Z1040 u88 88),(R (R (R Z4768 u8 8) u72 72) u79 79),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1945,Z5775,Z1945,Z1945⟩,⟨Z2817,(R Z6636 u44 44),Z2817,Z2817⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30379 ok30379)
