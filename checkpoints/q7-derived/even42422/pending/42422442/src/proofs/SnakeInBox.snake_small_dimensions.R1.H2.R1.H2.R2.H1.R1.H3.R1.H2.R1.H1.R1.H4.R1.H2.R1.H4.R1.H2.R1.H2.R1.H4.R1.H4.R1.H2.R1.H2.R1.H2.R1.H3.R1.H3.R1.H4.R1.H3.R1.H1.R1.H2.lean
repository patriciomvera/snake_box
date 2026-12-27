import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s31504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 7822338307344378200092) (lf 11611234443) (lf 11611234443)) (node (lf 12101532530700077006856) (lf 96762392346651) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 132507057873069) (lf 891795194960723990) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268778629) (lf 900809545872900120) (lf 10268778629) (lf 10268778629)) (node (lf 62126769446959) (lf 131955623329876) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 6051171642093026263048) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587504) (lf 9003074047650059616292) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46732801187861) (lf 1080971124496269356) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986125593821334) (lf 9371900852629469298742) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810587) (lf 9445624753240890982408) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106334) (lf 130849266335800) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990878240020267148) (lf 7084324427007554584600) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 1130533258238197772) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 7305649324896429572116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227943))) (node (node (node (lf 1335435) (lf 3244397) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307602444) (lf 139649520484396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 138001997414456) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324271) (lf 747687701855387684) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887797121270128132100) (lf 1080953531236483100) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 9445399573259522048008) (lf 14295802005) (lf 14295802005)) (node (lf 16443547829) (lf 1153012772662345766) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822122132367603810436) (lf 954868685058244672) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499739) (lf 8265096220299510841420) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 675616913677795340) (lf 6241820749) (lf 6241820749)) (node (lf 14167680482237615964224) (lf 1107993268392165444) (lf 14167680482237615964224) (lf 14167680482237615964224))) (node (node (lf 1368227) (lf 8264961083723387158552) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 1130531059751780372) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 7305793440084505690132) (lf 16443547845) (lf 16443547845)) (lf 3211577))) (node (node (node (lf 10000375941) (lf 3228023) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 117659824472116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 1062957274601717828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718383) (lf 9076590807967389319204) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 13422362659) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 8264961095818015064110) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 9445471630853560107016) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 1062946276330897456) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 1080976071694614604) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 137997836550152) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 792710505600253964) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 1108013059601662032) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952352403462) (lf 100066027552796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 1130531060825522212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 8560027923010472411158) (lf 15638257863) (lf 15638257863)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 123158187999296) (lf 131403519221903) (lf 131403519221903)) (node (lf 130856783528134) (lf 138004547862608) (lf 130856783528134) (lf 130856783528134)) (node (lf 70926083956785) (lf 891802891542118436) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 9530605704) (lf 15033983072) (lf 9530605704) (lf 9530605704)) (node (lf 1499191) (lf 9371810779537410097204) (lf 1499191) (lf 1499191)) (node (lf 1843401) (lf 891787497708126216) (lf 1843401) (lf 1843401)) (node (lf 2089211) (lf 9445777897618454413360) (lf 2089211) (lf 2089211))) (node (node (lf 31337759285257) (lf 7526974227183351070744) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 698139315498287116) (lf 12953559221) (lf 12953559221)) (node (lf 942115) (lf 738668409583337486) (lf 942115) (lf 942115)) (lf 3244303)) (node (node (lf 3825524745) (lf 8264925057125391384604) (lf 3825524745) (lf 3825524745)) (node (lf 13490512007) (lf 1044926383417786406) (lf 13490512007) (lf 13490512007)) (node (lf 1080992019110461640) (lf 882787994900561942) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342673)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 8633859947400709554314) (lf 8855446047466539712540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012103) (lf 1130531061630828592) (lf 15638012103) (lf 15638012103)) (node (lf 132507057627309) (lf 9002902903167637831702) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 900803497552822404) (lf 1080953530968047640) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7583834161) (lf 139652339056726) (lf 7583834161) (lf 7583834161)) (node (lf 14430134419) (lf 9445372551661757775880) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 7231916401692590342182) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 864790095440904244) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655861) (lf 8855355995265201438784) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 1152996279988125704) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 1153049056546455608) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4362313753) (lf 7084333434206809341976) (lf 4362313753) (lf 4362313753)) (node (lf 1581121) (lf 1130494775464869902) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 9445471637450629873684) (lf 7047258181) (lf 7047258181)) (lf 3391789))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 109962840309806) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 138004279394360) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194347) (lf 8560036937906308562980) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049483) (lf 11678277678) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 7527172396562072010796) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 675614716265152520) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975260759) (lf 1044926379995037734) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822230220957885309060) (lf 1080969474624847936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 352283) (lf 9372026969911710318676) (lf 352283) (lf 352283)) (node (lf 6241755165) (lf 6125057699778824273932) (lf 6241755165) (lf 6241755165)) (node (lf 141304358904033) (lf 9445777908613570691140) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 3557138469) (lf 8855301930079440338968) (lf 3557138469) (lf 3557138469)) (node (lf 565315) (lf 1130511268676403222) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 891794095449096212) (lf 1892455) (lf 1892455)) (lf 3473723))) (node (node (node (lf 13221666949) (lf 3342711) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349415) (lf 105565330604086) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 1130537660042870852) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946257) (lf 90165322645540) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 148437156880390) (lf 13691543628) (lf 148437156880390) (lf 148437156880390)) (node (lf 93089501971846011145191444) (lf 8265006131814288850990) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150857) (lf 747672310303211528) (lf 14430150857) (lf 14430150857)) (node (lf 140204310192311) (lf 882802289357127728) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386017198226) (lf 1080981571400237142) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2056347) (lf 891787497707888648) (lf 2056347) (lf 2056347)) (node (lf 2089183) (lf 1062926485121794060) (lf 2089183) (lf 2089183)) (node (lf 3482023) (lf 1108015258624950352) (lf 3482023) (lf 3482023))) (node (node (lf 819750800901554310) (lf 116558702215196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747289221) (lf 1107975678689460260) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 747680005273993238) (lf 16040911015) (lf 16040911015)) (lf 3293511))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 7010555477762724118670) (lf 116561655005256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130856783495310) (lf 1130533264412213352) (lf 130856783495310) (lf 130856783495310)) (node (lf 111225898279994892218925104) (lf 9002902910864219226148) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11812307080) (lf 16107724912) (lf 11812307080) (lf 11812307080)) (node (lf 65424633258023) (lf 8265060178308352278580) (lf 65424633258023) (lf 65424633258023)) (node (lf 778333) (lf 1071931485487300616) (lf 778333) (lf 778333)) (node (lf 1711438234930479196) (lf 9445804919216218685488) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 10268893333) (lf 95667712540696) (lf 10268893333) (lf 10268893333)) (node (lf 12685058205) (lf 792718755963994124) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 1044913185855307790) (lf 1990885) (lf 1990885)) (lf 3277079)) (node (node (lf 3288637449) (lf 7379508363183486566428) (lf 3288637449) (lf 3288637449)) (node (lf 8486466154191170060422) (lf 1071947981182058534) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 1062931982679736342) (lf 15906726091) (lf 15906726091)) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3260771) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 100067101294636) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 1071953478740197424) (lf 13490495625) (lf 13490495625)) (node (lf 8855504637150434525356) (lf 1062931982679932950) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476770955) (lf 13087506460) (lf 11476770955) (lf 11476770955)) (node (lf 12953460911) (lf 6715398563727063498796) (lf 12953460911) (lf 12953460911)) (node (lf 64327135043605) (lf 6493920521460625080328) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 9002803832771928522790) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525703317) (lf 1008905279020490804) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655833) (lf 9371900858127027437632) (lf 3825655833) (lf 3825655833)) (node (lf 2056395) (lf 8781713103371979554824) (lf 2056395) (lf 2056395)) (node (lf 8658083905) (lf 891820483728162884) (lf 8658083905) (lf 8658083905))) (node (node (lf 158333969596440) (lf 7084360455804573614104) (lf 158333969596440) (lf 158333969596440)) (node (lf 70922862534705) (lf 1130531059349127182) (lf 70922862534705) (lf 70922862534705)) (node (lf 6778560549) (lf 7305703368091958116372) (lf 6778560549) (lf 6778560549)) (lf 3457327))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 130304812916909) (lf 123156980039726) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 891820483057057819) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058031) (lf 792723698129174564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13758472325) (lf 12080144436) (lf 13758472325) (lf 13758472325)) (node (lf 16308953267) (lf 9371864818334892130348) (lf 16308953267) (lf 16308953267)) (node (lf 12617996332616565440534) (lf 9002686722688942260232) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13798732086116386390070) (lf 9445777892120896274470) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 47832446984211) (lf 918844288233209928) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548459) (lf 698136016694919176) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 7305649320498383061004) (lf 15101304989) (lf 15101304989)) (node (lf 17248952513) (lf 1062958370958999622) (lf 17248952513) (lf 17248952513))) (node (node (lf 125906229502117) (lf 8855355973274968883224) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 792723697592205339) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 8707908119275567382548) (lf 7047274535) (lf 7047274535)) (lf 3506497))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 91276186993368266130636814) (lf 117659958689846) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990904631520952460) (lf 1130531063107223622) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913457) (lf 1107975676205924388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171591) (lf 14227767363) (lf 1171591) (lf 1171591)) (node (lf 93091568025198314593222676) (lf 8855401021365870575662) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1843415) (lf 792708304966385672) (lf 1843415) (lf 1843415)) (node (lf 17249001705) (lf 9445624775231123537968) (lf 17249001705) (lf 17249001705))) (node (node (lf 1677910037) (lf 1144037463741677664) (lf 1677910037) (lf 1677910037)) (node (lf 4362575917) (lf 1130531058946473992) (lf 4362575917) (lf 4362575917)) (node (lf 12987084341976450695248) (lf 6051198666989325418510) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3211529) (lf 9076861061328427384936) (lf 3211529) (lf 3211529))) (node (node (lf 8486322024707295297670) (lf 139648446742556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 1130500274633703462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 9445480645749396258838) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375437))) (node (node (node (lf 13355901063) (lf 10939990040) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715618958) (lf 139651399532616) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 1130538761970434152) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 1071946878650286116) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013707411) (lf 810742501865848876) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 8855446060660679245876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 8560172030501967134728) (lf 778315) (lf 778315)) (node (lf 1711431637323710524) (lf 1044942872669356088) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 237595) (lf 109961363914776) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 891789696731144204) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 675621311724306452) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 7046733833) (lf 8264961085922410414108) (lf 7046733833) (lf 7046733833)) (node (lf 40136939708425) (lf 1153059504457252902) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 7305793441184017317910) (lf 1941613) (lf 1941613)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 116559775957036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 1153059505128341552) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 9076843001849941131286) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888523) (lf 918841536836894748) (lf 24740957888523) (lf 24740957888523)) (node (lf 132504104607917) (lf 9371729710346070769708) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308438262509764628) (lf 666607517010395144) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13724904574675183108148) (lf 91264834273318) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626117) (lf 1080963977066709046) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543129) (lf 9371954901322555981888) (lf 4362543129) (lf 4362543129)) (node (lf 6510321749) (lf 9445804897225986129928) (lf 6510321749) (lf 6510321749)) (node (lf 8657969249) (lf 9445624786226239815748) (lf 8657969249) (lf 8657969249))) (node (node (lf 303139) (lf 8264952076524132401176) (lf 303139) (lf 303139)) (node (lf 141300197744817) (lf 747682760227078164) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241445) (lf 81369229623316) (lf 15638241445) (lf 15638241445)) (lf 3522869))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 105565196386356) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344237589254090412032012) (lf 107762542051396) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718443) (lf 8560081973902582349860) (lf 17114718443) (lf 17114718443))) (node (node (lf 95118293049477) (lf 12885426211) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638579237) (lf 9371954890327439704108) (lf 31339638579237) (lf 31339638579237)) (node (lf 14967038151) (lf 738665109437841416) (lf 14967038151) (lf 14967038151)) (node (lf 16577880247) (lf 882802288551723056) (lf 16577880247) (lf 16577880247))) (node (node (lf 118207768879251) (lf 954875284275494988) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564843) (lf 1130494775062216712) (lf 1564843) (lf 1564843)) (node (lf 1008927826794610844) (lf 9076536751577721241612) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3187075) (lf 9445777909713082318918) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682161262724) (lf 9372026936926361485336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 137999715598372) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 738672806019235862) (lf 7986798631) (lf 7986798631)) (lf 3195205))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (node (lf 105015240155303) (lf 109964048269376) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062970472097415308) (lf 1153059506604736582) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722695729) (lf 8560172045895129923620) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11879440525) (lf 14362894422) (lf 11879440525) (lf 11879440525)) (node (lf 1098981675319574676) (lf 7527091336166825705524) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843413) (lf 8560081958509419560968) (lf 1843413) (lf 1843413)) (node (lf 2105589) (lf 1153018270220681264) (lf 2105589) (lf 2105589))) (node (node (lf 3825410071) (lf 6346382606463792283672) (lf 3825410071) (lf 3825410071)) (node (lf 499765) (lf 1130537656016338952) (lf 499765) (lf 499765)) (node (lf 843877) (lf 6493992582353198022670) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 9445804952201567518828) (lf 3244301) (lf 3244301))) (node (node (lf 7046750245) (lf 7379481341585722294300) (lf 7046750245) (lf 7046750245)) (node (lf 98531217821732469624815622) (lf 1130511269750145062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145191) (lf 8560081966206000955414) (lf 16175145191) (lf 16175145191)) (lf 3490125))) (node (node (node (lf 9740205143286557491204) (lf 810731500307120152) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737416622125) (lf 131955086458956) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271052884082760) (lf 1130538762238869612) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507057856689) (lf 8707908128071660404772) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220629) (lf 954857689941966892) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 9371810780636921724982) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 891787498379329544) (lf 1827037) (lf 1827037)) (node (lf 14093889002893308969022) (lf 108857020432440) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 137998105182220) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 6125057704176870785044) (lf 1925315) (lf 1925315)) (lf 3178785)) (node (node (lf 7046897673) (lf 7822284264148849655836) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874309) (lf 882802294390292528) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693613) (lf 8781532967083465801750) (lf 7315693613) (lf 7315693613)) (lf 3440987))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 15772000427) (lf 8265060165114212745244) (lf 15772000427) (lf 15772000427)) (node (lf 13490512069) (lf 96767425773616) (lf 13490512069) (lf 13490512069)) (node (lf 130307900154029) (lf 8560181045397803286550) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13490004101) (lf 918823944382414872) (lf 13490004101) (lf 13490004101)) (node (lf 4362477613) (lf 139652204838996) (lf 4362477613) (lf 4362477613)) (node (lf 16309199059) (lf 639585917635510280) (lf 16309199059) (lf 16309199059)) (node (lf 1153054011731837104) (lf 9076861023945032040484) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 86321931657363) (lf 864786796906020910) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989974220062870) (lf 9371954895824997842998) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827027) (lf 1044909887320621064) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106302) (lf 140746078945336) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990895282651873428) (lf 7527046284777389129752) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 1071941932861472780) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 738671708118220820) (lf 1876069) (lf 1876069)) (lf 3260711))) (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 98967723868206) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925323) (lf 10402529336) (lf 1925323) (lf 1925323)) (node (lf 69826438291503) (lf 7231871364596804927524) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537246859) (lf 11544059948) (lf 10537246859) (lf 10537246859)) (node (lf 3691421747) (lf 8855247897879028072492) (lf 3691421747) (lf 3691421747)) (node (lf 16443416725) (lf 675614714654539784) (lf 16443416725) (lf 16443416725)) (node (lf 16443416757) (lf 882796791798988838) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309074) (lf 963875884313002048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516147) (lf 8855446073854818779212) (lf 516147) (lf 516147)) (node (lf 761941) (lf 7231799293808627335180) (lf 761941) (lf 761941)) (node (lf 17249067249) (lf 1153029265336959044) (lf 17249067249) (lf 17249067249))) (node (node (lf 1400995) (lf 9371765728147973521432) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151792) (lf 1062934734143586324) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547813) (lf 882786896194338836) (lf 16443547813) (lf 16443547813)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 123157382692916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 1130533261996294212) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372026984762366017710) (lf 9445525689442251440164) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 148435076464646) (lf 13423108168) (lf 148435076464646) (lf 148435076464646)) (node (lf 64325255864357) (lf 8855256906177794457646) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 6494001586253917896712) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 1071953475719856176) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145159) (lf 1080976073842098252) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056371) (lf 882780298318929928) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 1062926485121597452) (lf 17114603743) (lf 17114603743)) (node (lf 3326211) (lf 1153049056546455632) (lf 3326211) (lf 3326211))) (node (node (lf 100617059360903) (lf 105563585773596) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 1062939682415673380) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 8781388851895389683734) (lf 15638257831) (lf 15638257831)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 131954281152576) (lf 131403384971431) (lf 131403384971431)) (node (lf 122059348295822) (lf 138004682096720) (lf 122059348295822) (lf 122059348295822)) (node (lf 111225898279995991999184944) (lf 8560181053094384680996) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 96766553849992) (lf 16107044899) (lf 96766553849992) (lf 96766553849992)) (node (lf 31339772698647) (lf 7527172400960118521908) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843353) (lf 74772159856648) (lf 1843353) (lf 1843353)) (node (lf 2056435) (lf 8781713125362212110384) (lf 2056435) (lf 2056435))) (node (node (lf 3825410057) (lf 8264843990133075312664) (lf 3825410057) (lf 3825410057)) (node (lf 12953559213) (lf 738675560435449868) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 8560027918612425900046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260687)) (node (node (lf 7046897703) (lf 8855220867485170778140) (lf 7046897703) (lf 7046897703)) (node (lf 15503909063) (lf 1130531060959739942) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 891795194289520662) (lf 1925227) (lf 1925227)) (lf 3375445)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 9371954881531346681884) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 1062946276330831899) (lf 13490512009) (lf 13490512009)) (node (lf 130307497500845) (lf 9076689879462610255894) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1006739467) (lf 1143997876691820568) (lf 1006739467) (lf 1006739467)) (node (lf 106114751783085) (lf 131956428636256) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309182611) (lf 5534689829625983565832) (lf 16309182611) (lf 16309182611)) (node (lf 7986896947) (lf 792724799251415078) (lf 7986896947) (lf 7986896947))) (node (node (lf 117108525670547) (lf 900818892459933748) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813337) (lf 9371864829330008408128) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 8707908112678497615880) (lf 1728715) (lf 1728715)) (node (lf 2105473) (lf 1108015258624950328) (lf 2105473) (lf 2105473))) (node (node (lf 6509797401) (lf 7527055291976643887128) (lf 6509797401) (lf 6509797401)) (node (lf 4362592313) (lf 85221681070094) (lf 4362592313) (lf 4362592313)) (node (lf 7315693637) (lf 747678905762365460) (lf 7315693637) (lf 7315693637)) (lf 3457325))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 103915728511141) (lf 112161863598126) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921869) (lf 129752774836280) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090799) (lf 8707610890496253411364) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479093899) (lf 11677491246) (lf 112710479093899) (lf 112710479093899)) (node (lf 12148170899) (lf 7822338316140471222316) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 8559964864919107715080) (lf 1761367) (lf 1761367)) (node (lf 69826975162455) (lf 1062940778772955174) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1237015) (lf 1144019869408149568) (lf 1237015) (lf 1237015)) (node (lf 11584834534455200006170) (lf 9372026976508780085344) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761885) (lf 6493992581253686394892) (lf 761885) (lf 761885)) (node (lf 141304358904001) (lf 9076861041537218084932) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6778363941) (lf 9371810764144247308312) (lf 6778363941) (lf 6778363941)) (node (lf 581699) (lf 1130531059885998102) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 8560181044298291658772) (lf 7449944167) (lf 7449944167)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 109963377180726) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 1153059506470518852) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946225) (lf 1044925280483213348) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222795) (lf 13690830915) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 8265060175009817395246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761493) (lf 8560036922513145774088) (lf 1761493) (lf 1761493)) (node (lf 9372058511608756486326) (lf 9445615768031868780592) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870386017198214) (lf 1080987066810892384) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150015983770) (lf 1130512367248523272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 9445777877827245113356) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 1153051255569743952) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652258) (lf 117658213859356) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172896167502018) (lf 1153011674963247140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781959) (lf 7231871356900223533078) (lf 16577781959) (lf 16577781959)) (lf 3342663))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715651750) (lf 117661166649416) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978770662473870) (lf 1071984265065775208) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192107241) (lf 9445624768634053771300) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 17046683683) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 8855355988668131672116) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 1152996279987929096) (lf 761931) (lf 761931)) (node (lf 1711438234930479164) (lf 9445840948013237714992) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 10268893321) (lf 98966247473176) (lf 10268893321) (lf 10268893321)) (node (lf 12684992669) (lf 1130500272888872972) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1062927584633421838) (lf 1876163) (lf 1876163)) (lf 3326231)) (node (node (lf 7046832165) (lf 7527082315773431414812) (lf 7046832165) (lf 7046832165)) (node (lf 1646665) (lf 1098969578946330662) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 1071939182068695062) (lf 15906726059) (lf 15906726059)) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 105564659515436) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 1098975076504469552) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218401956012) (lf 1153003976569520150) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 11476787339) (lf 810737553593761820) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607919) (lf 7527055302971760164908) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308438262509879364) (lf 666607515399782408) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007157) (lf 9076590809066900946982) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 1080962877555081268) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 8265105220901695832128) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 9003074032256896827400) (lf 1663131) (lf 1663131)) (node (lf 70927023743073) (lf 8560181070686570725444) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 158336117080088) (lf 7379508360984463310872) (lf 158336117080088) (lf 158336117080088)) (node (lf 8657575993) (lf 1062934733740933134) (lf 8657575993) (lf 8657575993)) (node (lf 15906709733) (lf 792714903646765076) (lf 15906709733) (lf 15906709733)) (lf 3326259))) (node (node (node (lf 4630618117) (lf 3178869) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 131953073193006) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 891820488761327684) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114734831) (lf 7231916400593078714404) (lf 17114734831) (lf 17114734831))) (node (node (lf 11611119757) (lf 13087703092) (lf 11611119757) (lf 11611119757)) (node (lf 16308920467) (lf 8265096202707324796972) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248672278) (lf 9445408580458776805384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13798700558169410289718) (lf 9003074048749571244070) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10256632912558071889926) (lf 954873083104755784) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548443) (lf 1130481580922486792) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 738667310071709708) (lf 14832804045) (lf 14832804045)) (node (lf 17248821441) (lf 1098987168514834502) (lf 17248821441) (lf 17248821441))) (node (node (lf 810742502000967812) (lf 8265096191712208519192) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630403) (lf 792723704772952100) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 9076861015148939018260) (lf 7986864231) (lf 7986864231)) (lf 3522881))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122169894) (lf 123157516910646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 1130533262130511942) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 70926084202577) (lf 1153011673150717988) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1433743) (lf 14228676692) (lf 1433743) (lf 1433743)) (node (lf 99517816152213) (lf 8855446057362144362542) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101255833) (lf 7231916385199915925512) (lf 15101255833) (lf 15101255833)) (node (lf 2105591) (lf 1044931877553176624) (lf 2105591) (lf 2105591))) (node (node (lf 13745439023113) (lf 1144046257687216240) (lf 13745439023113) (lf 13745439023113)) (node (lf 532541) (lf 1062934733338279944) (lf 532541) (lf 532541)) (node (lf 17248821471) (lf 6051207674188580175886) (lf 17248821471) (lf 17248821471)) (node (lf 3326217) (lf 9445795942803289505896) (lf 3326217) (lf 3326217))) (node (node (lf 3288653861) (lf 7527046286976412385308) (lf 3288653861) (lf 3288653861)) (node (lf 8412670172895966150788) (lf 91269867438118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 792716001547780118) (lf 1908841) (lf 1908841)) (lf 3391821))) (node (node (node (lf 13356032135) (lf 10201096216) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 116561923440716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 1153059508886437992) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 1098968476817162276) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 864785697394393132) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 9371954894725486215220) (lf 100617327796375) (lf 100617327796375)) (node (lf 778267) (lf 8707745983091911983112) (lf 778267) (lf 778267)) (node (lf 2089087) (lf 1062957271447273528) (lf 2089087) (lf 2089087))) (node (node (lf 1286299) (lf 112160387203096) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 891797947766325260) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 675621313334919188) (lf 1892547) (lf 1892547)) (lf 3440925)) (node (node (lf 3825606665) (lf 9371765730346996776988) (lf 3825606665) (lf 3825606665)) (node (lf 57729796874311) (lf 96767425577008) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584194637) (lf 882787995705966614) (lf 7584194637) (lf 7584194637)) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 90673421184014633310388236) (lf 117659287601196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12175328511995280900106) (lf 107762541953080) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129856929839) (lf 9445777883324803252246) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 42334217805837) (lf 954852741669879836) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 7084360466799689891884) (lf 16174686381) (lf 16174686381)) (node (lf 14295916741) (lf 8559955857719852957704) (lf 14295916741) (lf 14295916741)) (node (lf 16443662549) (lf 1044926379994841126) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670533) (lf 900825489529700416) (lf 117108525670533) (lf 117108525670533)) (node (lf 11511056563710617616408) (lf 9372026958916594040896) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510321741) (lf 6051171644292049518604) (lf 6510321741) (lf 6510321741)) (node (lf 8657969217) (lf 1044942872669454404) (lf 8657969217) (lf 8657969217))) (node (node (lf 319523) (lf 8855247886883911794712) (lf 319523) (lf 319523)) (node (lf 141300197728433) (lf 792718756500865044) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443613413) (lf 1044916484390191124) (lf 16443613413) (lf 16443613413)) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3309941) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 109963242962996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 138001863278660) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943791) (lf 8707655926492527198244) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479093893) (lf 12886237248) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864371) (lf 9372026947921477763116) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650887) (lf 738665111048454152) (lf 16577650887) (lf 16577650887)) (node (lf 17114783975) (lf 891809487940681776) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615582834823) (lf 963882483530252364) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564827) (lf 792718755695558664) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 9445471633052583362572) (lf 6510338135) (lf 6510338135)) (node (lf 3195139) (lf 9076861042636729712710) (lf 3195139) (lf 3195139))) (node (node (lf 8412526040113556504708) (lf 94568469331996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 882795697320525860) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 7231862349700968775702) (lf 6912794663) (lf 6912794663)) (lf 3227973))) (node (node (node (lf 4764852231) (lf 3506557) (lf 4764852231) (lf 4764852231)) (node (lf 97318524477583) (lf 112163071557696) (lf 97318524477583) (lf 97318524477583)) (node (lf 13624729743) (lf 127553751547984) (lf 13624729743) (lf 13624729743)) (node (lf 70926084186193) (lf 8781532974780047196196) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 11879440521) (lf 15033172003) (lf 11879440521) (lf 11879440521)) (node (lf 1098977826827436180) (lf 8264961099116549947444) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101239449) (lf 8707655911099364409352) (lf 15101239449) (lf 15101239449)) (node (lf 2007273) (lf 8707908134668730171440) (lf 2007273) (lf 2007273))) (node (node (lf 31337759301641) (lf 6420169582758764707864) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 1130538755527983112) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 738668407972724750) (lf 876647) (lf 876647)) (node (lf 3260685) (lf 9445840980998586548332) (lf 3260685) (lf 3260685))) (node (node (lf 3825606695) (lf 7527055294175667142684) (lf 3825606695) (lf 3825606695)) (node (lf 12027736550504384708614) (lf 1130512369261789222) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404873) (lf 8707655918795945803798) (lf 132506789404873) (lf 132506789404873)) (lf 3178833))) (node (node (node (lf 10268778631) (lf 819744752580083736) (lf 10268778631) (lf 10268778631)) (node (lf 62125695688749) (lf 139651667968076) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890756684) (lf 1153059509154873452) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 141303419347121) (lf 8781695104366632828964) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 29139004497941) (lf 963864889196724268) (lf 29139004497941) (lf 29139004497941)) (node (lf 855784546461073558) (lf 8265060179407863906358) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810643) (lf 8560181037701221892104) (lf 1810643) (lf 1810643)) (node (lf 14093889002893308837950) (lf 1044943972181000248) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1946329101) (lf 131951596797976) (lf 1946329101) (lf 1946329101)) (node (lf 12953575607) (lf 1044920335097200652) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 6493992585651732906004) (lf 1925283) (lf 1925283)) (lf 3211553)) (node (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1130511270421233712) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 9002893895968383074326) (lf 7315497005) (lf 7315497005)) (lf 3473755))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 11745452171) (lf 8265096193911231774748) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 138000521101360) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823949) (lf 8707754997987748134934) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 110511187370117) (lf 954852741401444376) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583703085) (lf 123159664394326) (lf 7583703085) (lf 7583703085)) (node (lf 14295916691) (lf 8559928836122088685576) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731804336) (lf 9445795905419894161444) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 99516071190675) (lf 1080959579020197934) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 8265042170506912530496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 1062924286098538504) (lf 1827019) (lf 1827019)) (node (lf 9445881521099733975230) (lf 1062977062656868408) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282651873420) (lf 8264916047727113371672) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325167) (lf 1098963530625744908) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 8560027921910960783380) (lf 7315726437) (lf 7315726437)) (lf 3326247))) (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 100067235512366) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663115) (lf 16844980280) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 7305658340891777351716) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11610988683) (lf 11543273516) (lf 11610988683) (lf 11610988683)) (node (lf 7717969971) (lf 8264961094718503436332) (lf 7717969971) (lf 7717969971)) (node (lf 121510330671253) (lf 7231799291609604079624) (lf 121510330671253) (lf 121510330671253)) (node (lf 1103514964915290292) (lf 9002893904764476096550) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230218758660702340) (lf 963875879145463872) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516139) (lf 9372026965513663807564) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 7305586270103599759372) (lf 6241820701) (lf 6241820701)) (node (lf 17249067233) (lf 8707908145663846449220) (lf 17249067233) (lf 17249067233))) (node (node (lf 1466531) (lf 7822284261949826400280) (lf 1466531) (lf 1466531)) (node (lf 140750441922736) (lf 1071941933398343700) (lf 140750441922736) (lf 140750441922736)) (node (lf 15369543845) (lf 8560172037099036901396) (lf 15369543845) (lf 15369543845)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3277175) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 131953475846196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 1071964473856475204) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 882795691481956388) (lf 1974385) (lf 1974385))) (node (node (lf 1215997189164187654) (lf 13422362691) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 64325255864341) (lf 7379562416274619760686) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 747672308692598792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 1107982273275691056) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 819738705199775878) (lf 1008922871206674499) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1400987) (lf 882790748243132424) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 1152998479011184652) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 1071986461069115472) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 109961632350236) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 1130533259848810532) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 9002749780780306956310) (lf 16577847527) (lf 16577847527)) (lf 3227975))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 139650862661696) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855441318030) (lf 140754333728848) (lf 130855441318030) (lf 130855441318030)) (node (lf 111225898279995991998988336) (lf 8707755005684329529380) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11812323468) (lf 16107462768) (lf 11812323468) (lf 11812323468)) (node (lf 65424767508519) (lf 7896107282434980642868) (lf 65424767508519) (lf 65424767508519)) (node (lf 1646745) (lf 1044909887320424456) (lf 1646745) (lf 1646745)) (node (lf 2056427) (lf 9076861030542101807152) (lf 2056427) (lf 2056427))) (node (node (lf 10330428896601853558792) (lf 8855139800492854706200) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559197) (lf 747682759690207244) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 9002749776382260445198) (lf 1892581) (lf 1892581)) (lf 3326223)) (node (node (lf 7046750217) (lf 9371729701549977747484) (lf 7046750217) (lf 7046750217)) (node (lf 14430036103) (lf 1062940781927301158) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 82468741251094) (lf 7449976939) (lf 7449976939)) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 95669054717996) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 1062946279485440048) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080994218402152652) (lf 9445624760937472376854) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5033287691) (lf 10940022812) (lf 5033287691) (lf 5033287691)) (node (lf 11879702701) (lf 139653010145376) (lf 11879702701) (lf 11879702701)) (node (lf 8929188018558074372242) (lf 6051198663690790535176) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 8560081975002093977638) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657349) (lf 918833290969448500) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543159) (lf 8265096213702441074752) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 9003056017858387312648) (lf 2056403) (lf 2056403)) (node (lf 8658083953) (lf 1153051255569743928) (lf 8658083953) (lf 8658083953))) (node (node (lf 6510092317) (lf 8264925054926368129048) (lf 6510092317) (lf 6510092317)) (node (lf 4362575929) (lf 1130511268139532302) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 9002758786880050085908) (lf 7315693605) (lf 7315693605)) (lf 3506477))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 116559910174766) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 138004547862584) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203907735783) (lf 9002758795676143108132) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10537246853) (lf 13087653934) (lf 10537246853) (lf 10537246853)) (node (lf 16308936883) (lf 8265060173910305767468) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 8707538817509052563464) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 1153012772662542374) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830433718291) (lf 1144021520621748288) (lf 47830433718291) (lf 47830433718291)) (node (lf 1564861) (lf 698134917183275016) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 738667308461096972) (lf 15101305045) (lf 15101305045)) (node (lf 141304358772929) (lf 9445795923012080205892) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88255274414894044026257412) (lf 9371846792941266337816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 747687708499165220) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1044916484390387732) (lf 7986815079) (lf 7986815079)) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026184060967) (lf 112162400469046) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629901) (lf 138001997496390) (lf 130306960629901) (lf 130306960629901)) (node (lf 70926084202601) (lf 1062939679261130788) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1171595) (lf 13691805772) (lf 1171595) (lf 1171595)) (node (lf 93091568025198314593337364) (lf 8265096203806836424750) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150809) (lf 8707610875103090622472) (lf 14430150809) (lf 14430150809)) (node (lf 16577896681) (lf 891809488611885104) (lf 16577896681) (lf 16577896681))) (node (node (lf 963870385950048390) (lf 1080987068958376032) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 137997836746760) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 9076861010750892507148) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 1153052355081388112) (lf 3547567) (lf 3547567))) (node (node (lf 1035923583015338118) (lf 123155772080156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7822338331541218279556) (lf 1153059504323035172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 747680006884605974) (lf 16577781927) (lf 16577781927)) (lf 3457353))) (node (node (node (lf 13355835527) (lf 3244417) (lf 13355835527) (lf 13355835527)) (node (lf 8781442908838841073806) (lf 123158724870216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395977) (lf 1130534363923857512) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363565) (lf 1044925280483409956) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675923) (lf 17046683715) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 8265096207105371308084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761883) (lf 7305793433487435923464) (lf 761883) (lf 761883)) (node (lf 1711438234930348092) (lf 891820483057057848) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 10268876937) (lf 100065759117336) (lf 10268876937) (lf 10268876937)) (node (lf 1564735) (lf 882790748511567884) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 9076861011850404134926) (lf 1876131) (lf 1876131)) (lf 3424537)) (node (node (lf 3825508361) (lf 8264952078723155656732) (lf 3825508361) (lf 3825508361)) (node (lf 44535120453701) (lf 1107976778201088038) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 1107967979624529942) (lf 16040943787) (lf 16040943787)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 109962706092076) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012041) (lf 1107982275759226928) (lf 15638012041) (lf 15638012041)) (node (lf 1067481769849749676) (lf 8707908120375079010326) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7453250302387237781643) (lf 864780749122306076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686383) (lf 8264925065921484406828) (lf 16174686383) (lf 16174686383)) (node (lf 12544200348022960848916) (lf 7231790284410349322248) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7852564565) (lf 9445525690541763067942) (lf 7852564565) (lf 7852564565))) (node (node (lf 117108257235077) (lf 864791194952532022) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953542169) (lf 9371909865326282195008) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 9076861008551869251592) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023743041) (lf 8707755023276515573828) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 158336117375000) (lf 7822230218754297856024) (lf 158336117375000) (lf 158336117375000)) (node (lf 8657575985) (lf 1130533258372415502) (lf 8657575985) (lf 8657575985)) (node (lf 16443580645) (lf 882786895388934164) (lf 16443580645) (lf 16443580645)) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3195253) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884133) (lf 139649654702126) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 1130512371275055172) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735727) (lf 7305703376888051138596) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13758603405) (lf 12214362166) (lf 13758603405) (lf 13758603405)) (node (lf 8929043885775664726162) (lf 8265105209906579554348) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134471) (lf 6125057697579801018376) (lf 14430134471) (lf 14430134471)) (node (lf 17114783987) (lf 9076861025044543668262) (lf 17114783987) (lf 17114783987))) (node (node (lf 84023517546404981246148614) (lf 1080973874818842696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056381) (lf 738675560167014408) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 8560027917512914272268) (lf 14832803997) (lf 14832803997)) (node (lf 141303419248833) (lf 1153030364848586822) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1026919682631049378) (lf 8855392002071987912728) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663171) (lf 90163711868955) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 6125057705276382412822) (lf 7449927751) (lf 7449927751)) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 131953610063926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 1130534361642156102) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856716849) (lf 7305793448880598712356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11745222795) (lf 14362632278) (lf 11745222795) (lf 11745222795)) (node (lf 846776247694688404) (lf 9371954891426951331886) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1761481) (lf 7305703361494888349704) (lf 1761481) (lf 1761481)) (node (lf 2023657) (lf 1062946276331094064) (lf 2023657) (lf 2023657))) (node (node (lf 31337759301653) (lf 1144046259834699888) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 1130533257969762312) (lf 4094074925) (lf 4094074925)) (node (lf 17248821469) (lf 675618013189423118) (lf 17248821469) (lf 17248821469)) (node (lf 3178765) (lf 9445804950002544263272) (lf 3178765) (lf 3178765))) (node (node (lf 3825524773) (lf 8264916049926136627228) (lf 3825524773) (lf 3825524773)) (node (lf 1630279) (lf 137999849816102) (lf 1630279) (lf 1630279)) (node (lf 7584161865) (lf 7305703369191469744150) (lf 7584161865) (lf 7584161865)) (lf 3440973))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 117661435084876) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078755400) (lf 1099008061853302892) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363505) (lf 1107975676206120996) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161207443) (lf 918828892922937388) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 9372026952319524274228) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 9002893888271801679880) (lf 680011) (lf 680011)) (node (lf 70927023792239) (lf 1107993268392067128) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1269907) (lf 116558433779736) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 1130512367516958732) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 8707538824106122330132) (lf 1892515) (lf 1892515)) (lf 3490077)) (node (node (lf 7046897713) (lf 7379562406379015110684) (lf 7046897713) (lf 7046897713)) (node (lf 44535120453641) (lf 138000520904752) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194605) (lf 8560172038198548529174) (lf 7584194605) (lf 7584194605)) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 123156845821996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679563) (lf 138001863180344) (lf 1679563) (lf 1679563)) (node (lf 62129856897071) (lf 9076861016248450646038) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9887652997285959254020) (lf 954870333855924252) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16174817457) (lf 7527082324569524437036) (lf 16174817457) (lf 16174817457)) (node (lf 117112149942421) (lf 8707529810309797806088) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662517) (lf 1062940778772758566) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136348821) (lf 900827140743299136) (lf 117110136348821) (lf 117110136348821)) (node (lf 499763) (lf 8855355999663247949896) (lf 499763) (lf 499763)) (node (lf 794717) (lf 6051198665889813790732) (lf 794717) (lf 794717)) (node (lf 8657838145) (lf 1062957271447371844) (lf 8657838145) (lf 8657838145))) (node (node (lf 417827) (lf 9371756720948718764056) (lf 417827) (lf 417827)) (node (lf 106115624304816) (lf 1130511268542185492) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676933) (lf 1062930883168108564) (lf 15906676933) (lf 15906676933)) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3162487) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 112162266251316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 1044942876092203076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 8781442902787499622436) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552966797) (lf 12885450816) (lf 112711552966797) (lf 112711552966797)) (node (lf 29140480991253) (lf 8264952088618760306734) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430036119) (lf 8560027915313891016712) (lf 14430036119) (lf 14430036119)) (node (lf 17114783959) (lf 96762392412208) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879239) (lf 1008918477656555596) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056383) (lf 1130500272620437512) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 9445480640251838119948) (lf 8523620447) (lf 8523620447)) (node (lf 3227907) (lf 1062977062656868432) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 95667980976156) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 137999715794980) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927463) (lf 7305649325995941199894) (lf 16040927463) (lf 16040927463)) (lf 3293509))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221927) (lf 116561118134336) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966907023) (lf 138004279394384) (lf 14966907023) (lf 14966907023)) (node (lf 62129722499121) (lf 9002893903664964468772) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11879424137) (lf 15033720928) (lf 11879424137) (lf 11879424137)) (node (lf 9002857884217955877012) (lf 7822284277342989189172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745097) (lf 9445525674049088651272) (lf 1745097) (lf 1745097)) (node (lf 2105577) (lf 8781695110963702595632) (lf 2105577) (lf 2105577))) (node (node (lf 1677893641) (lf 6715317487938654404632) (lf 1677893641) (lf 1677893641)) (node (lf 499757) (lf 1153059502443986952) (lf 499757) (lf 499757)) (node (lf 876611) (lf 7231862345302922264590) (lf 876611) (lf 876611)) (lf 3162383)) (node (node (lf 3288653833) (lf 7822203199355556839452) (lf 3288653833) (lf 3288653833)) (node (lf 14430052551) (lf 91269867634726) (lf 14430052551) (lf 14430052551)) (node (lf 16175145189) (lf 9076590800270807924758) (lf 16175145189) (lf 16175145189)) (lf 3211601))) (node (node (node (lf 13490004103) (lf 819738699561877528) (lf 13490004103) (lf 13490004103)) (node (lf 4362477615) (lf 117661971955796) (lf 4362477615) (lf 4362477615)) (node (lf 1513271053890756680) (lf 6493884492663606050824) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419314353) (lf 9076843009546522525732) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 46731190542357) (lf 1008900885470511148) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 9371864823832450269238) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810635) (lf 8707754990291166740488) (lf 1810635) (lf 1810635)) (node (lf 14093889002892771967038) (lf 127550328799288) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 85837127663780156267462668) (lf 139648178307096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 1130531059214909452) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 738671706507608084) (lf 1990851) (lf 1990851)) (lf 3277089)) (node (node (lf 3154485291) (lf 8855301932278463594524) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 891809493645049904) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016382146554406048989228) (lf 9076680872263355498518) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490139))))) (node (node (node (node (node (lf 155659) (lf 3490145) (lf 155659) (lf 155659)) (node (lf 15772016811) (lf 8265105201110486532124) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 1044931880975925296) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 8781541974282720559126) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13490135177) (lf 963853888912908312) (lf 13490135177) (lf 13490135177)) (node (lf 62126769446957) (lf 131955757547606) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309215443) (lf 8707502788712033533960) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011597586608) (lf 792724797640802342) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 117108257235091) (lf 819754099167117364) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558581) (lf 8265060184905422045248) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 1098953083654373384) (lf 2056415) (lf 2056415)) (node (lf 9445881521099197104318) (lf 1071984262045827128) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8117414155484147122316) (lf 8855211858086892765208) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1144019871287656622) (lf 1153059502712422412) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7852597349) (lf 9002749779680795328532) (lf 7852597349) (lf 7852597349)) (lf 3375405))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 105564793733166) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 127553751547960) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 747687703466000420) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13758472331) (lf 13087637548) (lf 13758472331) (lf 13758472331)) (node (lf 92487031301390908245950482) (lf 8265006130714777223212) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470204565) (lf 7305586267904576503816) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 9445615762534310641702) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 1008911880586788928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417835) (lf 9371954912317672259668) (lf 417835) (lf 417835)) (node (lf 761933) (lf 675616915288408076) (lf 761933) (lf 761933)) (node (lf 17249067201) (lf 9076843027138708570180) (lf 17249067201) (lf 17249067201))) (node (node (lf 1351717) (lf 8265006119719660945432) (lf 1351717) (lf 1351717)) (node (lf 140750441906352) (lf 792718756635082774) (lf 140750441906352) (lf 140750441906352)) (node (lf 9003074085041038983332) (lf 9076680871163843870740) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440955))) (node (node (node (lf 11074183301) (lf 3309943) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 139650057355316) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 1130534361507938372) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 891802890870915108) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 148437156880394) (lf 13423370312) (lf 148437156880394) (lf 148437156880394)) (node (lf 64324987297813) (lf 7527136368864564609070) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101255893) (lf 7231871349203642138632) (lf 15101255893) (lf 15101255893)) (node (lf 140204310323383) (lf 1153018270220484656) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963853893275631750) (lf 1080980469741125716) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056363) (lf 1130511267736879112) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 8707745985290935238668) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 1099008059235991632) (lf 3449251) (lf 3449251))) (node (node (lf 127005875298439) (lf 112160655638556) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377247941) (lf 1071946881670430756) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 6494001593950499291158) (lf 16040911047) (lf 16040911047)) (lf 3260743))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 112163608428616) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783528078) (lf 1062977065811017832) (lf 130856783528078) (lf 130856783528078)) (node (lf 111225898279995991730552880) (lf 8781541981979301953572) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11812323464) (lf 16107044931) (lf 11812323464) (lf 11812323464)) (node (lf 65424767508503) (lf 7822338320538517733428) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008923978503880856) (lf 1062924286098341896) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8658002029) (lf 9445795912016963928112) (lf 8658002029) (lf 8658002029))) (node (node (lf 84122774184073) (lf 94568200896536) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 1130494775330652172) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 792711603501269006) (lf 1925349) (lf 1925349)) (lf 3211543)) (node (node (lf 3825606693) (lf 7084360458003596869660) (lf 3825606693) (lf 3825606693)) (node (lf 15503777927) (lf 1130533259983028262) (lf 15503777927) (lf 15503777927)) (node (lf 16040960235) (lf 1044917583901818902) (lf 16040960235) (lf 16040960235)) (lf 3424597)))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 98967589650476) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 1130533260654116912) (lf 15638012101) (lf 15638012101)) (node (lf 1080994218402152620) (lf 1044917583902015510) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9597722763) (lf 10469531676) (lf 9597722763) (lf 9597722763)) (node (lf 132503030849709) (lf 139654083887216) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 6124985639985762959368) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 8707655927592038826022) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339658901) (lf 954862087988478004) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558553) (lf 8855392024062220468288) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728667) (lf 9445777875628221857800) (lf 1728667) (lf 1728667)) (node (lf 8658083937) (lf 1153052355081388088) (lf 8658083937) (lf 8658083937))) (node (node (lf 6510092313) (lf 8855220865286147522584) (lf 6510092313) (lf 6510092313)) (node (lf 4362543153) (lf 1130512367651176462) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 7231916391796985692180) (lf 7852564549) (lf 7852564549)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 117659421818926) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 140754333728824) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 9445480653445977653284) (lf 16175194343) (lf 16175194343))) (node (node (lf 11610988677) (lf 12080930868) (lf 11610988677) (lf 11610988677)) (node (lf 12282388627) (lf 8855355984270085161004) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 8781325793804024987656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13798732086116386390102) (lf 8707908129171172032550) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47832447000599) (lf 918844286085726280) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548467) (lf 1130480481410842632) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 7231862344203410636812) (lf 15101305037) (lf 15101305037)) (node (lf 17248952545) (lf 1044943972181082182) (lf 17248952545) (lf 17248952545))) (node (node (lf 99517413499013) (lf 7822338305145354944536) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 1130494776941264932) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1062930883168305172) (lf 7047274567) (lf 7047274567)) (lf 3408193))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 116560447045686) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 1044943975603830854) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856913489) (lf 1071946878650089508) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745222791) (lf 14228414548) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025196665124454420) (lf 8855392014166615818286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101255881) (lf 9445480638052814864392) (lf 15101255881) (lf 15101255881)) (node (lf 2023669) (lf 8560181059691454447664) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 1144037461594194016) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 1044920334828765192) (lf 4362575925) (lf 4362575925)) (node (lf 8657838161) (lf 9445795892225754628108) (lf 8657838161) (lf 8657838161)) (node (lf 3178761) (lf 8781713156148537688168) (lf 3178761) (lf 3178761))) (node (node (lf 1035927981061849222) (lf 131951865233436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 792724804284579878) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 8560036930209727168534) (lf 15503777959) (lf 15503777959)) (lf 3293515))) (node (node (node (lf 11208417415) (lf 734172511369134104) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715651726) (lf 131954818023496) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418185) (lf 1130537662458789992) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107185) (lf 1062939679261327396) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10134659219) (lf 17047249022) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 8265105214304626065460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778323) (lf 882780299124572168) (lf 778323) (lf 778323)) (node (lf 1711438234393477180) (lf 107757508788280) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 84122707067016) (lf 105563317338136) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592311) (lf 1130511268005314572) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 6051207677487115059220) (lf 1925351) (lf 1925351)) (lf 3375389)) (node (node (lf 7046897701) (lf 7084369465202851627036) (lf 7046897701) (lf 7046897701)) (node (lf 57729259987013) (lf 1153012774474874918) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 1153003976569323542) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408215)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 112161729380396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044945627757707400) (lf 1153018272033013808) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080994217999302828) (lf 8781695096670051434518) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1155085) (lf 918820090991370268) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 8855220876281263800364) (lf 12953460909) (lf 12953460909)) (node (lf 12544308438262509879316) (lf 7305577260705321746440) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852433461) (lf 882796790993584166) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136316053) (lf 1008906383028650038) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 8855446067257749012544) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 9445795890026731372552) (lf 1810525) (lf 1810525)) (node (lf 70927023611969) (lf 9002902928456405270596) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1297089473536032792) (lf 7896017195049270280216) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 96718788228421268288241712) (lf 738675560972320788) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241477) (lf 891794094777892884) (lf 15638241477) (lf 15638241477)) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3228021) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 100067638165556) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 107757508788251) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194287) (lf 792723699739787300) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758734477) (lf 13087719478) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 8855446056262632734764) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 6493992579054663139336) (lf 14430134423) (lf 14430134423)) (node (lf 16577880279) (lf 9445795906519405789222) (lf 16577880279) (lf 16577880279))) (node (node (lf 100615582834835) (lf 954875282128011340) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564851) (lf 747682759421771784) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 8707601870102859120652) (lf 14832738461) (lf 14832738461)) (node (lf 1157564758318907584) (lf 8707908146763358076998) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1026915284114751620) (lf 9371900836136794882072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 90170355810340) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 6493992586751244533782) (lf 7986798663) (lf 7986798663)) (lf 3178821))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (node (lf 97318524510375) (lf 139650191573046) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 1130538759688732742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 882795692287361060) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9597722761) (lf 14362001475) (lf 9597722761) (lf 9597722761)) (node (lf 1098981675319574692) (lf 9372026949020989390894) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761433) (lf 792708306576998408) (lf 1761433) (lf 1761433)) (node (lf 17248985321) (lf 1071953475720052784) (lf 17248985321) (lf 17248985321))) (node (node (lf 1677910025) (lf 85772107743256) (lf 1677910025) (lf 1677910025)) (node (lf 4094074909) (lf 1130534357481406472) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668572) (lf 6125057700878335901710) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195149) (lf 9076870070726705397868) (lf 3195149) (lf 3195149))) (node (node (lf 2617548809) (lf 6715398554930970476572) (lf 2617548809) (lf 2617548809)) (node (lf 12027736542807803314182) (lf 882796796832153638) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960349040712) (lf 792716003158392854) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457357))) (node (node (node (lf 4899151881) (lf 810737553325326360) (lf 4899151881) (lf 4899151881)) (node (lf 3288719405) (lf 123158993305676) (lf 3288719405) (lf 3288719405)) (node (lf 1513262256791060552) (lf 1108015261108060268) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 141303419347177) (lf 1153011673150914596) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 8265006136212335362102) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955020955674) (lf 9445615746041636225032) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 14093889002893308969054) (lf 1153029265336860728) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 1269899) (lf 117657945423896) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 85221547048972) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 9445408587055846572052) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 7046832137) (lf 7527136358968959959068) (lf 7046832137) (lf 7046832137)) (node (lf 57729259986953) (lf 882802288551657499) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722466349) (lf 8707745990788493377558) (lf 62129722466349) (lf 62129722466349)) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3195245) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 131952938975276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772262603) (lf 108862053597240) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 6494001601647080685604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887797112474035109892) (lf 1008895937198424092) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1080969475564880044) (lf 7822230229749414133804) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16443416773) (lf 9002677715489687502856) (lf 16443416773) (lf 16443416773)) (node (lf 16443547861) (lf 1098969576328593446) (lf 16443547861) (lf 16443547861))) (node (node (lf 6641530511650192507012) (lf 918839888039215168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 499755) (lf 9371864833728054919240) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 6051207673089068548108) (lf 6510321693) (lf 6510321693)) (node (lf 70926084087873) (lf 1098986069003206724) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1351843) (lf 7379517368183718068248) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151792) (lf 85222083919892) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906676901) (lf 1153002877057695764) (lf 15906676901) (lf 15906676901)) (lf 3473719))) (node (node (node (lf 13221568645) (lf 3211639) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 116560312827956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 1130531062973005892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 9002803831672416895012) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980775231620) (lf 13087801408) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 7084369475098456277038) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 8707601867903835865096) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783927) (lf 1044931877552980016) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782161559) (lf 1008918473160097859) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466539) (lf 85221278416904) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 792710503989641228) (lf 8523604055) (lf 8523604055)) (node (lf 3260675) (lf 1071984262045827152) (lf 3260675) (lf 3260675))) (node (node (lf 3691372583) (lf 98966515908636) (lf 3691372583) (lf 3691372583)) (node (lf 97926681079912863791333380) (lf 1044925283906158628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 738672807629848598) (lf 16577798375) (lf 16577798375)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 131404458762415) (lf 117660629778496) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040648847) (lf 129752774836304) (lf 16040648847) (lf 16040648847)) (node (lf 62129454063665) (lf 9076680879959936892964) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 96766553849992) (lf 15033172035) (lf 96766553849992) (lf 96766553849992)) (node (lf 1098981675319459988) (lf 8265006135112823734324) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1745049) (lf 882780298319167496) (lf 1745049) (lf 1745049)) (node (lf 140753999134952) (lf 9076843016143592292400) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 3825410069) (lf 7084252369413516525592) (lf 3825410069) (lf 3825410069)) (node (lf 499741) (lf 1130481581190922252) (lf 499741) (lf 499741)) (node (lf 942147) (lf 7305649321597894688782) (lf 942147) (lf 942147)) (lf 3211535)) (node (node (lf 7046832167) (lf 7895990175650529263644) (lf 7046832167) (lf 7046832167)) (node (lf 15503794375) (lf 137999850012710) (lf 15503794375) (lf 15503794375)) (node (lf 16175145161) (lf 9445525681745670045718) (lf 16175145161) (lf 16175145161)) (lf 3244369))) (node (node (node (lf 110511187370119) (lf 864780748853870616) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583703087) (lf 123159530176596) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 8559919828922833928200) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837160) (lf 9445777891021384646692) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46732801155093) (lf 1080958479508570156) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 8265096208204882935862) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056413) (lf 9002902895471056437256) (lf 2056413) (lf 2056413)) (node (lf 141304358887615) (lf 129749620490296) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 846763051944411276) (lf 6420241640352802766872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114341567) (lf 1062934733606715404) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 7231862348601457147924) (lf 1990819) (lf 1990819)) (lf 3326245)) (node (node (lf 11745468587) (lf 7527172387765978988572) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 1130512369932877872) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873101) (lf 9445615753738217619478) (lf 132507057873101) (lf 132507057873101)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p31504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c180509982ce02224cfc30102b2267a3a0c3d7197639b420a8e61213205ac72483ab0daa1b6c73a8e730d120224015803f0076395c6c1858f058a12441e087410d31426620a8dbf1c9242640a781551b06427e01d8088a13b1b541805099a132022401d909b8db6264e6c18e491ce60b6c1628992a13336fc7308ae59c921b5436d84d702da39d473982db1b0612b41628ae4a12f0ec41e85095849e1bfc849c0c520861f12848c535030141ae3dc884f00be41aa847c33104d141de1bd82fb065e0e72224c3b1008a1122423c7c9108e1aca251c4a1094641dc72b508d883a119a845c6dd0daa1b6c73b8e751ce61bd434486b0a0d30b9417190691ce942260ad90831b7d421e2f285fca10b360c0768134a10717041d984092081420612d8fbca0ff15cc2ba80288893112c1e744458892111428a507d897e14527dfc3b30b7e10247df507b9ce241e62da86fea0ef163c73950638d6a160217bc5490e110bd617a82f706950f5e736906307ae392283ac4050bc10f5e36a8e750b2607840f98e271c6e06842e181cf039a19e4170825b0bc23584028905d1ce216cc20486dd0db6398473b8e7307560f5c37a86890f92211c35850738f562122838c84f101e158a423c7ff108d1ef60d081ce8e831d043de506f852a1782831d0631cdd41b60f08e48a0d71f0c805505f8762417a834c4c31b7d419e06980e6a0cb081c1a5505f8092417a831c6dd0db639dc3738e72a0c3123c25083c11cad417e20783d0a0bb09747de505b801a00742d0849f07a1414e3e490530bad4166282844ea0af1ce43db50558aee190a829c7ff10393fd61d984071fe9414600380c2a09f0ea402e83ef095a412e1ec904b026941362d0849f1fed3dbe1d88f6ea09740f43e343d98b6e12b41ec504982d6411e03180888607172c03383e886030c0419b8302a08b015c045800aa087210c3b05041897a0fa20a2c011001a051281fc00d028d40f6413876885bf1af435f814885b70b7c19782da8fe701cc3f9503b8a82155a357c5630d5e203c427883e9f431524319870095370e147d0414b86a60d7454d4149829600640a450398d7e3f0281bc19f008606ca81ac41d08c5185e00f80ab1ee5184e30b85670c2540ce10e903190b21e2e418878aa05f07f412a41bb8b4a06ea24ec49d0a2940b61c082faa05703bc0a350298aca159c32150278b3a112c30b50258a0e118a7b6cf6d04a9408e2ce882ea04303bc092501f8a8a145276bced51dae191c7694ff186563fc44285019821640620e8c1a10b9a074280ec4f909fa118280dc3b10a5a14bc1e942f185e221943cec84b0f39406629a8f5e830b05cc0c2501786fa190a80ac4830d21404e0d18201005140461be839ca01f034407347398e721f0437f500d80361602805c5bb0dff0eac1eb425f84be1bfc321500985520d2a803c1a10b92160225bc0f5096e1232802c54108c5400e2e48065039940067f487da9fff0ffc1f98b4a9ffb01842314ffb89263fe642b87e790961f9a7fbc3b108223fd601f83d08d1b1604371868d0a293fce06880289fe321843d14fef86e20e5a7f6c3530dd53fae1d483be9fd321343e04fe78a02144c2284d7182ba055c0b18d709fcb018403384629fc701ac7f0c07308c53f7e1d4858907f20efa7eec0ef02413f6e29983c308a13f5e37085470d921c12275c35d0bf61bba220c5431fad10ee21d84eb08813f6628c85509ecf149c2f98f669faf1b843968b2b86fe1c1a1d3c3a716321c3458b43a78e361c44595412988461b942a486390e0e0ce42f741238246004409443a5874e0cb41d24fd580920f327e9c6e10d6a1c1428186909fa33d8c4004fcf85163e323b6c84b0ed93f361c287089f97165c1e54fc98b3217827e3c1a103993f1612d8fc38342173c0e64fc187061c0a7dfc4bb07d13ef60d085c303993eee158834a9f7314cc22a4fb785520bf27dac04902491c263708708839306840e44fb38762067c02580289f63167422383d2907714cc28a47418e8220ea7d7c5a500960f3a7d6c7ff0f791dfe078834a8e8b1d143bf409582ee02527d5c52f1f5310742284fa78b9a073a7d2c36b03053e8e08d810b0051045608381150051060e29a81829f2f05cc7cb4fa18dc2152432087069f3f06842e781d09f3b0d941d14f9b8f761d6642187589f2b05cc7ca4821908620823ccc52f08a11d363a6879890db210c4364f99909e1ee23f9c5cf039d1fb643087ec8f1321543c447f190121fca3a3c7470fe13e5e29b8f9586ca06123bac5370ee91c0e37087029f271ee44278818905f179c3074665905e19927c8c7971096215a42fc1ff04d520be42f886110551d263a4882e9eff0d6c7bf4f8f9ec621427c6c36307393e2e0d181a506953e260ff82408ee321543b84f879ef20e5a3cac8550f293e161da83b70a293e0e23f84b29ecb3d943344f818bea08727bfc52b0bea1bba7bec2a91ef707fc1b3834a9ef3214c3d74f77938a25c451d8f7586d2043c7af4f73830a06041b481249ee314ac3764f6f8b420f42435c86b072e1ece3a687b2901b1ce440685629edb1bf47b5c8670f2320c43c8478f90c21e3a7b4c0ef00513d9e33286ef1ecb20b4429c85510a53d8e430885e9ec30d841ce477582e602f41b581848e971d2c3ba418382e604440c14f5f82e6060a7aec42308c1) (ReplayFast.packedGroup 6 0x21162058834907f036c71b41359c9220d44458dbf001204d402e80571cc235842e7883f048b01940d0825b039908fe11f833104891fce27e84668f7301943d0c1a1039a091c064476b8342417a3b3c6370d011cee32385d68d6718dc342456181a6039209ac009106a02743c28e750b5a102c6df8067076639240f182e71c4e06842e783e9095612e43d08e37213e1fcc0e68d8304ba096412d815501da119c17f8d61026a109415787670ed600a442787ab005600fc01c873b1092395c69986b307521584822478588160ecc25d83028bc713e427e84628893167422441cf87023df204ec845039e053c0048e61106a389c03289a30139128e01f8088813b389c3c28e49106a360c01d8065039e053c0048e610b5e0eac25187a11c6e427c20880dd01b6395c6998d610066022c0ac85e3013a36fa3c2c1cf02be39223b4c7ab0f09073e0e78e611c92002473883eb0ed220d41dfc16d0076213204ec7c30f92213c3ff87b90eae207483083bf0bae3f7421384350c8a05e404e4e71911620d40328e711c6e037406d8d331ac2178c739c08b0ec31f144218761018539c63d08e48894720d400485830b12128a737c17b013d39b620e845493271a2425682eb132532ee01f841120912ef62f38f5c93470fac1f78089007e395a4cbc7c5208603224cac5471f99222e71388458012078c72447a183ea00220e7ce491b06002473085af106a073c1f78e57209a39cc445816b1b7e03b44ca8e750ed220d40d080650b9a073442280db0f41265634482e7095a264e09a86b320e61daa445ce4900121da400488351cc20fbc72b803f07d621360328088839f392400481cf0ed3078c71341cf9b0620d40e78dbf02d61da472b8e61108a222c4268d609117036c41a484d806a00242c4883500c616bc1d585e30f861f2442787ff0f721d5c40e83bf0bae109c32280dd1a6605ec0458435013b0274737820b0c250be60d082f91f4d178e0d085e320f207342e48e708ed320d482684111325073e7248d831cc220d407687691cea21347138065039e2112426c1e30011073e73085cd039d1da61d5904a839f06840e781cd05c2178c3e388270ed204ca422ce49001220fe0fa8e36907b0b9c82748398a16131241ac009197607e47244829848e031240fc41d08c1185e29b86168f831f04426874f00f11f9640184a590aa1f9224ec4a50939203e2cd860c87830ea41e047a184ba11922f1c25d20f516e62d786fe8b1f42a43a744c38bce1832260c6411f990f5e260907c87a301c4841405388ba1452027c3b300e2130c1f440099c920024713804f1cda17041eb83eb0766014c03383e920d212ac7df8e750b721b6c73986890d6620fc4278835215a427c72b8d83058a1e82029c00920a2389a004c04f1cda17041eb83eb076601cc1f48e4921061b7436d84d7099636fc7398009197642b484f8e571b060b6c162815509222652004ce6d009e01cc7df8e75210636fc1738e730d1217041eb83eb07660fa425a85450956068484480530bc639c42d986b30012212472b87ab0f461dac84240099ce239cc73a86891cda0ea42c783d10012164c73745e39cda013c039905d03e638da1e8ce730b1e0ea473a86891cee39b402785c107662ef473887010b661bd44d1888b0d5e178c2c082b10d2100262d985e50d6620fc424884f0f56203c3b58563001204d2027c04f1c910c6e33985e0809f0c6c1e88cbb00ca389c0318dbf05c639842dd804f075639b436a86db1cea39cc25686890d6642ac42243d18636003400e8e6107ae0fac73683f11cae1b5436d85970f460f447248e751ce6360c16d84df0996058416281e1132e389c256806f1b7d189612585bb0c4a20a43d58765019118962f2864b0c492046427881e8f07107428a431b9c9239841eb83eb1cda1b5436d8e751ce616dc344906f19760c6c71b909f1b060b148568e570f4220cc426883d0f06170c2de8e271ce20b9484547838db639cc1628e610daa39d42db83ab215e389c02f82e503361b5473a86db1ce61a242c787a1107220cc413884d10221e0c41e85630382422c35885e3048e39c437986730c8542be8408469a0ba1196232850508d10c6e73686dd1cee0e440ed8e270b8639b436a8e750db639cc34483d707d606840e7909f05c2360c162831b0f42395c856c03f0b2e3fdc26f80888f43163c2488698863739b436d8e7307ae0fac84f8d83058a1b5473a86890b6e20cc41a884d109e20f43d086b3063612ac256814f1b7e02240088146a0df39241eb8e6d07e2395c2cb81f31c6e078471385c307ae0fac736906f1f7942ae41387c707b542a6062875d909a1d72853c2130b1610d4843509f82da427a3d1c5970f45426e39490938a86155a836c5491f09417e06981cc8f47128482f43d990c21e8c19543d787ae0f640398e2700ce41468368cba87b30f5c1ec8e6c95cb0dfc39583a28947128c7fb8e56908f424c83c43d99cc20f640318065108e389c7248dbf05c610544cfc6d5133d211e0318dbf00fe2b921ecccbb1cc239241ec806f03c2389a1ecce490756013c6df86d50db639d473985b7095a0b9c1ec8689108d15662ac86fea09712b4173904a8e83414409943d787ae32ec73687412106426a852c1a10fe5426e72485c1081a36fc85180890076360c0aa909aa1470ecc26b83e8a143)) (q (ReplayFast.packedGroup 6 0x40f427186dd02660e9407688091b1120f60048131208a002c0b688311f62414482b8057029e037436d86d520be0fb46bf8e5f1c46397407685b7132520c603387fb0ffa39941fc8e4b01ba2152098c16d0262002c01c9082826304c403d90451f3e1194004900b0762002c01c84df079a037405381d11cc11d7e2368a7883a306842e487bd00520abc07b4131801600e483d409f9cc2392c71081df1c61002e0a790450012002c0b6875f0262027c68d8d5d1aa210c40bd85e303023ea44ff409fa08a002c0b68009029e1d7c09881d1106200240b6809f08ca230421780e51a6e164c18d483180124114005816d029e1d7c0988f9b013f027c02b8d2f1afe395404580ed00620eac39e41d180124114005816d029e1d7c098809f00ae20c483e8d351a62347469685af01da1bfc41e81e30f8a1f1c69c8d29208640f403280c90266091c17081d0a0fb00240059045029e05b43af8131013e20c47cdc4311181205640a8fca9183178c7d48a669063015c6978e591caa1d8604585af0ec21bfa04fcd1f1b7a36ec853808b006610c402d809f0eaa1d647f487bb0ab104c603383030ff61ff409888279ab641f46b141318602209c02b8e6514d6292c09888c1106234d2460c3a9011600cc39ec0c311821cf2732ce651c451d7e3af8fd7210a41423afcf9b20ae015c85483ed1a5e35fc045803102f6030c3af87630eae1df404f846d032542a602b8e551a6242a401984310116027c3aa90898eba030a82bcdbd07da36ea7cdc0670ff61ff48208fd50116066c02c8dc51cca0ea41fc80331b0a03b4061873da0861cf2732ce5903c639126e2cdc107f236ea6b7c0331f9616bc82b4ae384ba389a4f4c7df0f7520c669681e31a51209e6e08db903c636d240acf9b013d002e01f800b102a346c0b6904d1aa2356c6b282db02f60b144f48e49030214dc1e64815801641148448009007e05b4826883108ca178c0c0881509b6150481a83cc902b209c0a7807b01ca212c02d89c514da063440a8a591b060a443e287c71452410c81e81bf0e81209e16d8d6f1b723714853882690630b6c6988e471b0239a47328831058a060429b8ae2a15334c40bd8d80a14f347c0bd8d6ea123213c072508b8b3a39b2253c4a71edd422601f907b80ce41ea842c0670ff5002e01f800b2107165c83c425986361192005d0450012096403380650016400a12cc00901ca09646b190030ffa356c83ec1e31aad0966822800920fa213c0054257834200fc1d88ff7079a15947e387bd04b2095c17f82af005242062108094a0e737041f98dbc8017402c0b6814f20e60eac1f9805b1b8234d47148d8505c603b40458031033604cc81e800aa0fb00fc83dc3e90aca41e626f9096a0e7398c80581e31c4941be2188fea8ab315647f550698b26418633585e0a0bf389472381db1c6941466af83ed1ab93df67be8e46a097398c71281df1c694116824801100c6051c04090488f031e040e04fb19f62398c1fc8e54a08334d41fc8d2ea02b171c1f4500b9c960fcc72350039ac60fcc6af4fd79ac60fe46ae4fd59c520fe47114fcfa00211f27e6c65f0caa39ea7e5c4311fbd3ec61f983ed1cb139962138431086639547328faf8b3a0f3a7d3c65f0cba39e27d0c6d50db61a442c04f9f8a06142c2314f81884a00a27bece3503ea398a418c2db1b0234c44188e689ee7028c0144f718e660e9273bc73507491d6e2a786dd1cd5065e045817b0062027c0cb877d0eb539d62988369030939c629881809cc32154430c1e303ea387a42ace3903b638a2427c46510970974421c5c91f8d20c60bd8827858a27a240acd7902f634a2409c731074920262a783a6900f150481a47ff9b0a0fcc6c047fd8b9e0fa23fdc5c107d1189602c86248ff305cc7b947f7881e42b23dac35d1f010c6e2de831a84bf192c85341ad8cea097a0ccc199035905f60b8817c8383066c0e043db87560f6a3bbc7b50eed1e9e40487a68fb3202440347ab90121f62153c7ab054d1d0e3d587428ecb1eac3b247538f561d4a20dc7ff08351f263ff87c88faf20c43eb47cd90621f323cbc84b0f2d1e9642a87a48e7f215439f47d390aa1f4a3d4c8610f511e6e430879a8efb209c3be47df90861f7a3abc84f0ead158e40a85628feb204c2b144f78ff213da3e7c7fb09ed1ea63fa84f68f4f1ff427b47a58fee13da20dc7cf08350cae3d3832a8f271ea4195473f8f4a0caa153c793054d002e39f800a8e7b1cf400547438e86002a72bc5770c1d39260b990909c6f016c83c430387660c0a0ddc19f0375389e0d09002896f1b8c80a43b7876e12da6dfc6e11f41360e02f900a9ac30ec47ea4d3386fa3f3a595c6e11655268e1d88fb091170ec47e540f782ea03da348c6e30d2108260d182088e031b8438047058dc21c12383c6e10e0d072e0d081ca82ff05cc0bf418182e606020c3c173030d06e60cf81b8836b067c0da41b7833e06da1e6c3b107990f4e1d883d28bdf1b942f743e987660fa215ac1a5056912361db848c8367067c0d9484986be3dc21e7c3b1079d0f2e1d883ca85f301bc17c44c18a921302027c5cb009d21160359080907f0e0c7eb483580e63e7a0e6c3b11f5d04d619f833905f9027601485730399002609a8e61013a016c6b08835001239240fa883e826b04d4422883500c60ecc44585cf2081) (ReplayFast.packedGroup 6 0x35b406e84691a991f1e1f983ed1ea21e8c79547b9821e1e861b4877d8a6e3d7a3b5cf9902661da606e8d4c88b3078c785445388a613f422c47638b9e1daa2c1cfa9083a016627c8460806b099c421400b806a016400584151ac61d8c2c184648ec72b8c404456786f60e7a2acc0330862130e23c87dd0fb63e647f4855888fb197c3278e3c88ef0aa416a42f98b9a3f1a179c2070b010326281850b08cd031e0648005018d092e07b8028847314242898462806b002c20a8034832b164c26140358496016c004805900ca002c1f5803517822efc72585670ed238e41c780e50f4217247e387bd048e0e04131819505f20bcc73e834b0b6e1bfc3e287df08fa11dc32282391f4d06566e08159094606543be87628f4339ec7e68fcf1c6d159e125805b0012002c1f5854f1cfe159c37f85b70da639f22b3c05b00b201943e290430ace17243d0476984960f543dc8058806b092c02d800907aa0164032800b07d616bc37f87c30f8a3fa47cc9043102e1d843b485890bae191432f864f0f7238ec71e85c90bce3f1c01a82471af6128c0b6902b1b6d1ee6032884e8ed310441ea80651c8a213c0fa8e328ecb059c815456787aa11921e0c56f0c19092e00583c10496160c2e98566812317b404882088eb719b430942398472109c309456784ea3df2251c0570191092e005824b0783102c20a8e628497002c2b3805900ca0fac004840b1c6a212c06e8e671a62193c09984310e8101661258d5700b235640ed8d5a84971d6c00480590016092c70f83c1082a38a21e0c05b07d616bc32f86ff1fd2205c20884a31c45092e005841500160fac3ad8d830f8a410c02d87650496032201ac0351fd60f042138491101e38fa3b2c0591c72078c718475b801601643ad840d20bd1d6e02c800b0816412a3a1c42f1fbd1d064f484788acf102c2b341c1806a022c2188e6e80b3002c20a800b0012160c02c8d571ac6357c2088d5d07d603740e08d1a894716242eb40598b06002c1f58009082201647148e251c46016c2d786ff0f863e6409980dd1a5101661f5875b0e86360c3e3903d0f8a410c02c84a31c9637040ac82e30e81128e02c81e301ba128a3a1cd830f960eac02c819b02d6037425181e30e851d6e3ad8e628e87018c06e8d350116051c81580eb1b0a00c43a147618b0a195c2eb45838816002a2b3c4111ca907068358132818714bc227400b81860194005808900720702251ce4b1a5a35bc72241c18ffa4242099c0331f95030e82281c1018604cc0058d571aa6356c171899e838304cc00590450946159c0059045026607044188d830f8a410c02d89710192092c0ac8e308acf030c842905f038304cc00590450382128e6da897102b238820e0d045001604cc06190850946016c00480dd0b76360c3e187c50f963e6482187690b0625c423285bd063619cc2b3876105c2070412386430d7e0c023b0ca6b025e292a2c1cd1f011603141278dc30636160c2cb8dbb006641ba251cdbd12e2056472340c38186209a096c4a1212d030e04f80dd025a04cc25180570eca030c71487611a51030e0058133025a128c06e876512e2360c3e2904300ae030c04581591a591d967318e250eb7078c72344a381ba04b409990451b7a36d468f846980b639cc6c1412d8266002c822800900ce0224015803f007200ec234805712e229ac462812d0e7a022c0a88d1c88d337046dd8d1f214e022c218881484b3063c53641338016002409982591aae01943fe84a320a109660998009001611a484290510b2e356c0ed82591ab111a680181311fad04ce005813300ca1ff43ad8065011200e423480e48eb704cc03287fd001600242518fb08c4b0cb41824449807e07462cb83ce826704cc3b2904500121d6c6dc8e210f72391c02b803f0b2e0f3c213825901ca38c4224824b1c9a189432e8e4f03a216f42a785e10ce2394a3adc1330eca002c82280090fc21d6c1f687ff1c4641343d181591c5a0b6c41e8d788fff1f8417187fe907b0b144b547ff8fc2056484e896c8eb7015c3ad815920be0374698808b0dba39ac1c9819521121de23f0c00920ae36d42cb846503b60c6c6db41338eca0024822800b0266402a3c0c5050aad04ce7d8803f011200643f0907300ae0b8c73080dd0f02056404580c30ec640f409980ed0ffe128427381210a621fe23f0ce2507e638a23c0cd3507e634c23b2c00b208a002403383030ff640541f485a90eca015c044803f00723f54820808b0fc2093c41e80c505d6410c3c0483d9cfa0fe472f47e19cf60fe472d4765894637120e8c0c908f61d943f04131807e019c044400b801604c40b681d11aa2356c06e88091ac61b6c16d89971ac920266ad81f51ab107460b688090262002c01c90450012230403d80dd13fe074402d8d2f1c4220f47184d2f8db60b6c51d83090626292c83b8a5893ff360472386db05b639a44cbc2c5147523060b680391182019400481d188ca3e7c2e488c71f8e074431b80a7084a29bc533846308e2150453649938c6e3f1a460c0dd013d21561b28f5e907b360c1258996906336e46da81db1b6d2026098800b208a019c18187fb0ffa0c0406e8a4b1cc236e472882eb1c411ee672383ed1c8904c600490450262002c0b6883120ae414402b8fb1029e11942de883d00ca41747e387bd0f7218dc32082e10ec6))) (q (q (ReplayFast.packedGroup 6 0xb3e52c8363059e27147ad8a711ed229b428f853d052e3df452583771a660e94514870b0e6229bc30f835f1ab21bf27bec37b07393da66b68a589ab3218c42986ef0be235647b2c0b7032d3d6e52c8f5786fe0d8c14b8d5e859f29641b182cf052e02cc0bf80e901ca00ec7a8c06101113d261ac86970dd91fc63f884b29c5b1c9c5384dbd8c3e3d9a167c3631b7a0b3a572c29915c90b3e51d877514ce3e94534852106c60a5c059817f01f204341ac86971c5a0e74385833906f61bb411d8a4b10ae069c15182ce9e770dac059817f020604344ff84fd00f600a48098e231e57036c04a4f0b8c661a0a73ec0af1cf93b960ff828d01a619041c2826e9d6b0c4c14483969d07187c37e4e7d814a00a273dc0cd012939ce15482d89cd7141422a4e6988aa1144733c59d212d39963d3885a9cc73e1c3764d3f9d7234fc2188ebc9cc317cc72fc3971ef21bba72dcc77086d36f60878dbc859b0d6416686ec9cab17240e54e518c6a0e14135806b04dd38de1b58e369c9f121407b4e458386033c134474d8fd61d341684e378a6227fa711c0b302fe388c1204e2d86c60e8c19c82411c4b387411d46e99eca1ba2711c23b021a38762cf81b89b8b17c43774d2f86c60a2c6974dc387c616026e0c857059f1e5c16742ef837e0bba6dec0b302fd36ee14c88129b6b03e416d4db3822e0b62332c61f0cc91e7e3c8879e9b13216c3ec85509b0b0a5c73b4d6f8c1202dc1204d6d852e3dc26b2c37f1abf1c9c1d146658cca1bf26aec9c514b206244b84d5994de17cc5334d578e1a17d47bf8d53a06208623c9c2a3037e1e4c3c882529aa30de451442cd9f220b326a6c339047934e61bf872d074534de08e8f5e9a6b1f9c2494d31852234be1be83a29a530df41374d1f8a62215268ec6ad0df5346e1aa852101363456080817c98f3170c0e547f18fe221a263bc7ab10b527fe0598184933f08ec4cbc2030c19230602381b2909f287c04d89ce908f16640da483d8a623e52418c1b5036615940068fc6905314c40c2482786f60e8240bc599102b00f40db42b5881a421212bc0691ed103c607882b48063103c83c402d805a095c018803580d600d2407c3d90f0e0872016c02d00633ad401888171a29202602181b68fff0f6442886ea8fc3165c83a47578b4a1d5a3e5c7ef095d1f0602283cc825b100c09645ed8b4a012c1e9440586f63d82016c02d1dca3c2c01881f31a2900b612b8d6d006234540168673105101462f68208805b095c12e85c91f8e01bc039800d006234544148f3b1c3a00c468a8051080a3c2c0f6815b1d061f2c6a6802d011601e4844874e880b00c468a83eb07e210142f047578096425a25cc4b9096a14523a8c4a11ac1129e02484a688b710f43eb87ce80a7116c02945918b223faa20fc41f0bdd163e15482fe880b165c79542579eae00c468a82570b1e10146a680431011163e0068011001e00c468a858f1e560fec7a4458f806234547d98808880b00c468a84051dca07cc78544058ea23d44015800d0062345441380311a2a21147de8d6d048e014404588471e7610142c78078880b00c468a83d10f81095e7ab80311a2a1f846a6840510521d5c74180311a2a31e463b8f0b03c23ad412b80731e760fd47a4475780621ffc68a44058062345420287511ea21d5c40447c182ae38723abc0311a2a31e463b87571c3a209c03782568eaf00c468a815b1e151d4601888151a2910160188d15005a1f0479d880f1ada014403c87510e9e1d5c3ae840510533d4440ac1f91e1510160188d15011601442028e8303ae3ad403988291f7910160188d15005a16640db820b0142109c2028f2b08623d22202c405079d203e0188d15102a3d444078ee5108a209e75a881783c23c2a40ac06d006234540f281f71d6a3f1477247c180621f0468a480f8062345463c8c7703ba07a475a8e8300d6095a3e0c5b500aa00b43e086fe8fc300c468a87e110133a0c3ffc1ed1e151f8678587cb806234540f981f91dca3d4411687688f8b1f7c23c47c3882a00f4824476b8fce13da251c5a3037111a6154838105fd00c60188ee5094611a47a84755827203da251cc7718f2128c741876b1d6a00c43aa8ee48ed700f403282568ed316640db475583b63c2a240c481203d1cf62998e6c894700c477281e71e1511a60fa8f0a84af170c2cc87bd1f8e06e40e781b6838316940dc419786c60e74076c339048100c67a481971d6a036c6b6803100ca11a46d980dd1a9a03b479583f907da07047a88f3b0eaa3ef41e8875d048e128c70e40ed80620fac0cb8eb500ca036c01f87f7197602247a883f304ae3cec26687fc8063065c75a8ae31eae019406d8d6d00623cec02d8e370f861f147cc90430fbe03746a6808b1e9203141238fbd1f8e3d442b2864f026611e47958427007e10441e740578b4a06da018c76901b635b40cb8eb508d236cc018808b00ca102c3fe84bd1c3a015c07688c50e79116611681b6832f11640cb8411081610547958f3b1e923d446c1876b0f85065e0cb8f0a8f8f00f40d941979e92065c0f18f5088b33d241f584591ea2065e36e8f5b08d236cc06d8d6d01ba35342a78f0b02be0e4c0cb8427086211247954469807605b42348f3b00ce102c044446981b635b402d80dd1e9235343e384691d6a2b8c7398e371ead11a67a487c701b6) (ReplayFast.packedGroup 6 0x97c59681dd16ca3f1c2e181f716f5097e325821321ee10d42c5825f15262abc411824d1f5a3fac87e8b3707f62f7287ecfc70b861a0287bcb4503ba2f5c7e385c303ee30f225dc4bb05fd30e60f48b52813b068404e420f841e43dc5bf420f841e084c5e1421186660d1412085130a0208446068b6921fa11545d98215187210cc60150fd86660d141208b76a1eb14241d9846296ef05d40bb90fc842343d4199834504820844289850108aa2ddc5b281d303be2d8c3b48b7a96ef05d40bb821318722ddc2198fb317ba074c004473987d61ce287ec1b7033e15ac0144c3982ea05dc47a88f700512dde5bb8433085e2db25bbcb77086a30e287dd0fb03a607a459b50fb975a077459a50f9a1f207ac0ef8baca1f32efc0e98be0a1eb0ccc1a28241042205d40bb8be521ea00a40cf90f8a1eb0ccc1a2824104222f9487a90f983a62f0a108c51302ea14040bb81a100520ec42b5845704222dfc87c81b7178543e61d88c41041e23dc2188c5e8423140428983b108ae43e428085130762115c10888f721f62db42178b76a1f70ec421a8433187143e62b583b121f2084c47b8435036e2eea87cc1b716c543de1088b62a1eb15ac0db50f38bfe18142c050f18a7a05c428f87a4a1df081413750ed87620ed422750eb8a7614f458a42218176061a10dc221063e086a41cc545107211aa874c53d14c9439e78d8d0307e23cba872c3fb07f2343a871cf2319ee0ffc79450e181a20f9423250df8c2a1a02282c50508aa11440248e66a1bb148c34b86f11ff2436e23f8496a1b31afc1c190d78a921c1286ac6d3060142f61a882792179434e65f8e7903ca38aa7c8cf9105a143467338fa8a19f15dc35250cd8be2114a865c693092d43262a283e508d5431e1c282718d7a151c382426d84e20ce41364e498222392283dc36920f543160698637052a09ba861c7230d7a36fa860c6bd098113ae28d8d8909d542fe13b90bd83fa087285dc09701c142e635382fca1071b2484150b78e1640ea85ac5311ee942ce05a8180a1630dfc3969078a15f0df413545cd8b9a072a856c48901ed42ae1f29034a1531e3c3c350a780d6072284ec27b03fa17dc04d821ca12707f4848c1bf04a542268528464a10b013c3fe82fc9f4f3e9c42b5083827e0bfa83ec797059510962128094a0f7043c0bf4fd78b3e06da50ac52b0bea1c3450a4fcd86fa3f5a68dc35b1a361a5c3bb885d1f9941562b89054901f149c377468f83fa203a078c68f01e141e61b083a0a0ef1cb4849507586ca41ba839c3d90f0e0862837c37d05220e7282fc5491655417603781c8a0af167c0da50518d7e1c12825c1bf04a1410e1b28826a0831cc441342bd857a05f280fc29d0749402e7c882ca9cef0a7473b42cf8a6240ea12cc25914de0b3c52c8e2d853a204a6a8c52d2075292e3938a9a887b10f42788550942b40f4377425984b228542fa835d059e296452583a50e1635441ce836d06fa0dfc5388e2d10c6214c3778f7f203e2712716ca290c3e1c2c37e853d201535461678a5914960e943858259142a17d41ae836506c2271451d8f7f10b21e2c6a88a71050a06a46ab822103fa025c2b08a289b83034c1374d51859e29645258a698e4e0e92525c259142a17d41ae82cf14b23544538837f208238b43858719074229b41b283610a86271451d870509b206a435f8a6914961a5c08082a31b821bc2716c2cf14b23544538837f04ea096450a85f506ba410c42c878b1c5a0e841b08a3b035208640fe8291145138b61678a591aa238b2820c37f0a3a14ac820504586ca0e82821c37f0bea0d743778f7f0a3a41064e28a6d06ca1cb41d04d5184ea096450a85f506ba0b3c52c870d052228a46a8861f207a1bbc7bf89c506ca407a81ec1fd10a221643c7878b0e92094c10c81d90cc5407e28b8527030a02d4533500b8e6629b2801c78d0e9605f27cbc0b51f2d3fce1be829307453f7e23885509faf0a447b04fd583fa09ec10e4fcd8bf6149c3784f5b8a4e13aa6aec5311eb520a620e844e88530a8c34b82cc86531c8c31a9038859f20a4536818d138a0b3c12c8a1506a2135c26f8a6b14d214ec23f85191aba3f34537832909f213f429b8a670bf613ac42b885910b61f9c3c587d90aa23ddc51481fd04f2086421481a70862124c24a86930d2e36d451d4f778c6e034c233442986a23f52194c351138a14640a78f771e921a5c428885710b2216c3f3878b0fb2125c249855101f2060404b80b514ce17ec21487a906523f56141821c9f9b14642fa86ef10ae216c3f387d90aa211c45338537016a3ea40c083b91f9703e424a4d5d90521c74536482989c60b3e1c48d5d12e2063c5368259142a0b3c14188289f8b186437e48299f963ec4538837306a220a41b48a3b062a0e5c3d788531e923f12414cfb114e20dcc1a88829016a299c275885d0f660c641cb4fcb8a463f1626c8a689f6314c4461c72521250b3e1c48d5d12e2063c53685310e161c448498a7084b30b3c1c488c31aba25c471b82589f4f1f9c24b4e7b884a39ea7cdc1c320593da630386010b01356604080e8918f0dcc37d48c3859e231c46184e314da06344e2836b1f4a27fc0598a690a2e05fc08783530e3a28ec7a4885d0f66356413a828d14520c4c7f74f5b8e5e40ea6acc36b016605fc087810d02063cec06f80cd1fe5)) (q (ReplayFast.packedGroup 6 0x2f745fcc0d918192f760308b53058e07745f24ba383ba2d4a5c9c0c108c5143e0338b53058e2f940028b7f0a1e08b40ee8c0c858f144c2848fe3058d143e021851302e614040bb80bf00ae113a163c00516fe010c0cf851302ea14240bb80290766118c0028b7f02ee010c2898175033e00a41d98509006a1182002c097058e2e4c287800517c9143e2878bfd16a500160358005125f096c035884b17b9143e1638b93012e2fe2163c2c70a26300c5a985090182102c23142c78a26140404b845518062d4c28480c108c6304c620843100ce00141d9846718222f940ba83330682143c0bb892f005200ec01e8ba317860764633831b0b2a31d416e84a9058e1244573492f8ada24bc18d83f918cd304e033803f16f6101c2b683ce9823300c5a980c10a26025c2848065000a2b8c2334c038182144c04b8509180630447f0802a9823300c06085130a12119c06085130a1209745cc846298072f945fec1e118552fe603080db00092f762898509173211825ebc5d71f2604ca5ddc1d916692e9e0ec8008974b14ac1af86ee973f05d40bb82590106021c5cf80288117022c2da805b21292e7e0b98b9f112a21bc0c7889e973f22ec5cdc18910e12e660398fc2972f144c2848466970707cc5e94b3180562e0c0688b30970b164c2de90609707030406f4b778bce0cec1a08593200e1ae417f4b738b2617825b0c65112692b162b5856d00511d8e1f983f9186500ae0158763006a03923b1c02b068a0cec3b18a9e8f7f0ecc230458d81fe4372015c0e9005600141a2833306762ddc3df823b16c22dcc1358a9f21f2164c2c682b5081a1784268867707462b14563c28314192b16289850112062b145648b7b08da11445634b7380561efc5b94b618f7e00ac87c8b61000a00ac07487bf06660d1411d90f90b1a164c19d8a9f081a09f413b85e10cee0e8c5094b7b82ea05dc1d8803f00512dce5b090f896db0fb461e4b61800a179c19983450f7e08ec2c98b6096cb15ec30a47bf96ee05dc0ba8fb30a261404228819f01d200f40148b7300561efc5b68b6507da096420a81df16f51efe0bb8175033e00f40148fb30f7e2f5c0ed8c1a96e70ecc5b987bf18652dde5ee802b03b6308a5b4c03d16ed2d8e2c985e716c319ac30747639f861d8c1374b458cd61832596c5930782178258fc1e903e62eda54fc5130a121182411c5e7200d00ae0158c0710462c7c59d803d153d2c7e0fc8bf2954706bc11d4a9f976607bc5f948238056301c0ba8177104600a40cf81a113a72ecc0ec8bce9327104412c482398062da4289850107622fe422887bf88622332015cb690a2605d4280817700561efc01483b107662fe45fe8c0308a210c41f68931082a03a23dfc1a1179e067c5d981d517e5083e0ba817720fd00ae1078b3b00562fe4009801516d20014289850918060fec3df840917fa015441185bd08c1208e2c983410a1e208c60885e71f41208e2ac86530dba305a3dfc20f167600ac5fc800518060fec5b484311fce164c284833b0b1a178483486770daa304460b8707182a1d4e37a8b1e8b1b144c28482118b7a1704230420f805610545fc803d176600ec199834504762da46018fe70862083c0d4821117fa097e1f6825884230ccc19d834107a23efc5d382ff182a2fcc16a82e715b106662b78614800b08440cc800517f200ae01f8b3b0096097a002c19916d230341088333068a090428985010772162c21a84570b1a08545d98047173600f459d83b9005605cc280850f1046264c7f587bb0f7e1d643a981b50b46304c254849115ce280407d800493270ff44238c06904700f459d804706660d0441183fd180e1b6c16c4823808e2e6c01e8b3b00563fac3dd87bf0eb21d4c411800580f200147374823808e2e6c01e815d1675163628085130772115c0cc8b69181a10d41088333068a09042c6803d008e2cec4118bf303f21b6c603482397360ee4280850f182612a4411458d8a02144c1dc845703322da4606843504220ccc1a28241041e2cec12fcbb303da2fca107c17313a600ec0bd8b9a8333066419983450482084412f8c410b1a2d4c01e803b1746083c280851308ae2dfc62f8431154516360cc81f31855097e025803f18722f0a050c08b014106661998345048208440cc8a9f01d2163401f899304be079c60d49938a02144c01f8457007600f4109843515462e5c5cf865d155e074c5cc85c913252a8e0b98c6a8b1b2cb401f803d0076083c5b181eb16f61b6c5b08b6316da0ccc28083410a1e2e1416e84a90b192a7e03a80e8904b17cc551482389222aaa3a2c69d05b106661a2833b1b8206622c6c491058e2a7a12fc25f009600fc59a425f968a00f45dd419984be06642c68b3521f607dc7e385c3177d16360cc825f21f607a40f58fc70b862d3a0ccc25f03322d8c0f581d316f63ef45b241998a02144c108803f08ae0ccc1a2824104be208c107803f0c9606645dd843515262abc12690fd1759066601f81eb03a6066421a8c3d1f7a2f5a0ccc1d30b1a00ec32585e5005605cc4e985fd155e20943a2808121fa06644c180fb1731208e5e381eb03a6208a12fc21106660d14120851302ea05cc28081771f66011c22b825f188a2e0c5d28435042631ae0bd89d290472fa47de8c6a84bf1404289817702ea3ecc22b8211007a00ac19983450482) (ReplayFast.packedGroup 6 0x2f43634fa183621a8416d4f938e4640e2383c5490e0d3dee42986ee85ef186417b4f4982ea0aac7bd4221823208826b3c311037e359c8538e869e77069c16a4eab82120464014450987060aa42ef8723188a40e435f8c39107e189c31682fd05fe13942849007004e051a741c4f9030d39be1b88a3085a70d9c19f82d30475370604b90bc9adf347417e4d5785fa34de2e48d1d80de3f1a63ac1bf061a3a1a635c33f06620d141794c67867e0cc416b4c5f820a00a262dc2ad0d21253616b82d9008e06da4a5c94b129a1602627c5f515593116156869d1fa53106293852b1405265635e89948bdf108c2f74c3d855600a261cc6a10dbd30ce2ef867e8d8f14dc0c346c58d8e1b12179cf8b05e60d2a615c36f14a5309e021876898370dc460d44b3825e12ca611c06b0f79307e2ef87230d09306e1b78ac085bb2fb416e4c1586963e2c10185808f7f0ed43df4ba7974e3aaa1e9c04507a5304603281c8823b04740c346c58d8a1602606c6330cfd301e35f8dbe97fb1afc2604bf98f1642f222cc04308b12efe1b48bbe97e7142c227480f8be6203a5f7c5810c5e071417e4bed867e090a317c6b90d821602314c6290c5e16025f5c78b04392fa61b48f5e8c631514233462b8c5618c42c04be586be355a5f0cb771e7515661f685588063165c0184617801e185a5d9c6a317652f4e1bc8e82970710745c14bcf8a763e0a39dc5ab0e752f261c190828b1b0d642c64861853635ba153c1ef10c106760ce82a688370eb420d4bad86ee2eb25e3c54121192d3e2a48b4e8b2314bc7364037806e16425e1c5231e911f862e087e08ecb018c3b249ff86d627fa5dfc5351a6d04b6024812c97770d940c140578096015a224c41308911ff603987fc8377012c0dd4bb78236061a5d9c2a9023a0b625d6c53f1a392e8e35c86c121e52e5e2a183830e0912fe2e584bf07d12e0e845845096ef02cc83d4b6d816a39225b4c6bf05fd0ba67b186fd0df213cc17483d896a70a5c1d14b4f8c7a1aec3804b3f8d7a1c0224ec049093a399a59dc53703092cde35d90628887110c2238514966b167c11a81b68e77161439d44818a66107424042c79f320b1a598c0b70c192c7e06b8462925f164c5a94513816e183a284c01d20190c6e0c68956858f16247f5402b800a0b1c10785130a120c6c11b802b16623f8c4978b83179d24be0ee81e117e508de02182368637083c18d8b3b166a079c59f431b86362c7c5d9431b83da07a45f942c7800a0c6c49782c7041e2a7a163c22f058e1d8c02186791fce184a497c5130a1224bc23385c31096097400e806f16ee072a3b1c04b058d0c6e002820f063509161078333068209142cf82c7045e011c0da82d90db60c6e3b1892f06351d8e3b18b4f166e078c59f431b8a260914163800d0a122e8a122c20f0a26142454f892f048a2cfc18d8b69169d09161078a9f125e144c284824516d22db2122c20f153e24bc2898509048a2da657c840908c52a7e5cb8b35166e075459f49d396d2274c5a747638ec62a7a5cbcb9703da07845d64b9797a6075c5db4b6d984e07c45db424583f209125b4cb6917c2075c5df4b6983ca07c45d64a9f984e07945e949d397762cda3b1c1f903c22f8218dc1ef03f22cd2122cb4f03da2efa107c20f17ca274c54f8259063606840328b7b15f209142e78762848b083c18d8ae30a2614241228b6908d51d8e5b681ef0ec600225b6cb6d18b52da60328bf895f319e42e18b7286372a7c4e9820f17ca142419d8c0d1822164c33c831b16e616fc3848af917d22fb45d6833306760d0436e86db07422fbc16b8beb07261bd41618ae095f30cec284820f17ca274c6068c110b262a7c18d867916e616fc384834105fa0ccc0ea8bc717920b9436e83a117960e4c37a8af8953f274c1078be5153e3034608840d17852a7e5fe820f15c62a7a4e9c20f0a2614245b48ae3172e274c12c846117fb0ecc0418bfc93a701940d08b7b17f2274a5cfc25b08d52e5e57185130a122e2e422846696d32da45c58b7f80c2301a5b4c20f17ca3034613859316d2105418d4b6981822e5a4e9cc27183e0fbc60d420f96fe083a11bc59f046e06da107c33b06660e740158039041e02241f584e1182a2e7a107c02b00722b141078b690a2605d42848177185600a40d08c2313a530ae28985090766301c2314c23810e1784603866b08cd30560b98c13917e22440c688e098232efc0ea8be0981b30340f781e3175930365db81d917a5301e06b80db00552da611b8b689807036c2314b6d96da313a5fccae30a2614247e1825b08cd2f9601e82c697bb11b44b94ac582ea05dc5624bc381b608e25bfc5130a123f924e9d0f913a6301a5a9c5e10a1f15bc30742c7845e3f5a002cc5f0a2614242878463000a2dfc5fc804507620b1c5e18bfd17ca2d4c0e98c0c96a700145bf80dd16a62f74287823897fb05d40bb81a100e600a25fcc50f04720b1c2808513089e00145bf8bf917ba2d4a5fcc345066605cc0bb803901ba08f405f4bdd8a1e0b1c5e185130a1207a40eb8c0d17ca01cc5d1c84b08cd143e0028b7f17f20b1c5e1800516fe035c61c42c7800a2dfc289817502e614040bb8043058e2f942878fb3089e02fc1168c0d17ba035c5d14bdd800a2dfc0bb80430a2605d4287819f21ea00a2287c50f0a261424231800516fe)))) (q (q (q (ReplayFast.packedGroup 6 0x290c54687ff06ca2f947878a8b0ffe0d94698913b074a0d946988f9704ea2822821c70d17a5282650e8a3114a629dc0d48355141207f42fb90a89e1f410c3ff4be581660a5c0bf8f9d067208ec12080471c391ffe3ff8a4294130a1430f909284a707f412947ff874a2f948e28275052e0a4489d8a8b0ffe282c55c8ad516060d5c0d481fd054617d483947ff97ca09d414b8291227647143ff89f113aa27845048355237d1ffe5f2829705222a2c7878ac1152a0c240d487ff15293c3e5f28275052e0a44545913b142a3c3c55251d3943a46fc5294be597ca290a50ac61f06b628525f2d1c523aa209c1d2834d06c609d41488a8b139a2f9455c8ad5035207f429585f5226e3eb48e9878b0576216459151dd80ae415c8edd03708a5476600580e0a15342a410c51d5874a2a3414b8a8b23b247544ea51d984ea0a5c1488a8b17cb287451881a903fa2f928ebc5f70136086a8eac1a90fff1c342fa87fea3a70d5c29585f507b241cc42882c3164547465e98f8f101d313e1518c4ea39f40dc460817ea39b17d42c65167a2ce294a8e5c535030947263268f3ca2cf459c4bc51a3817204340bf4d698d2e040464f4d6386fe468a640cc8103f2358a6adcd5b1ad207c4640420f841e090a68ac3570a4a34528e3c1c9182201bc0b751c582e227328dec537021a46f2435c86b1759470e7bc8fee9b671a8c6d94f0f861206fc3868f0f1caa3a828e0d1211efd1b1e1b586c6976f14d41b580b9176d46b607d91ac8fff3c3482b8e52841b0d5410682c305721ffa8dfc1fd0f2546f605d81808d1b0d4c37745cb8b961a328ddc0ff21b5313e0fe83550e7d2c8e1ac86f0801f003c00f8124857f1e2439f82bf04312ade55b85f3189d2ade5918ab6a37308ec2f391b78b3e18328d9c3830a9246cc31c8708a36b1afc3844fb387063eca8d9c5490b021b1431e8708a3630ac417e42cb85460b2a3f9c4f90fe546be2458690859b1a5c29180ff059946b607f8a04a3570d6440751a987763b228ccc327054246628d3c5650c850bc609782f0a34b0abc17f51a386c60e8a83ed07d0655468620e825d08cd422e1c1908aa33f17042c0519d865e0bfa89dd13b15820ddc56a519b87061afc132c7270e0901461328050a3330bf40de825285e30ddc35682f11759465e11d91958b3e46328c9c1c304d1010e11e8043232316640dc518f856212de34d84b6a31b00f40dc4f0f8e1a187c7874d6383da358a611c5c31845462e82b8ec0a31300ec08f518783e23c220e0c04b0381461604b8452a307460c56d831315ed460e184830d15bd1a7e34f85808947090411e804309454606021804105a945fe1f185d0a2fb0d4410c517b86a208722f4c5e908d545e60068120a2ef0b6402382d6a2eb0da48b85173a2c600f416a5171821e202483d4c77887631dc7ad50dda1ba2bdc18889a6a2df18dc846516d83c6333a591c5fb164502ae10280ab210136d63498db4a2d716642ca82daa2d31c4455c5167825e2a12844d08904d945964938711129d1bae81886eaa2c70b548a981b6a2c340c410f515f85521a8434e8beea0cb1b94832515d8c7618fc2c0512f8082010c16d4093a25e09ba028c09300a127a64f48474a2b71c4454642218a6e0da41105159891214528abc19f034a0b5a8aac69301f2436a6e1c46708ca108c6e147f18a7e1ab45d6847f025e1fc2404d15310120b52828c38320a1454e16a85a305b145461ae821d229f40c437841fb85ae0d2c0d381fb0431453616b859f1299452e1dd849309eb13d421b5149807604828a3cebd1d86193c75f513f8e16301a7f1d13f0ddd0ba61bc878f05d1085e7f18216a26b0dfc89a514583fa085a7f1c0f91fc5450e1ba83d8806f10bc01b425586f2187c12a51418a66113a89fc4e90df944f65cc8464a2770dd41bc8b02a27307bc746513786f22a3265accc5196a07bc66551358e564182899c16f09ae0532898c821103544be31f87bd04d13e6e09d8f9aa25b03f486d510d86ce06bc886512b8b92190a504ca090c3e2782894c1f303ee077474d4cc783b6331a35bc4870d6e1a7462d45ef9ed217bc2c042738c8209ca67cc3ef19f1449e15482faa24b0d9c08c80b902fd448e01d817ea243214488fcf6317592d0688e8b4103ea2d4288ecb3d17ea07e4604511b97ea2f440f08b3ca2330f7488bc54508c143e60df83111d0d321619f823a990743e46674c819902320c0f78c84a22b30bc63981ef1799444e2468514a2233a8466781ed1c5d443e15486bf05f9443601c823aa2170dfc1d051099caa1734381510780ca0be2882c0650f79440e29f8bd2a20318cc342411d8a6a0472841c6331f251b262a283830d92420a87dce5521f543fe29384330ddd20e60378838817b02f487ec5371cd943ee41a90a708c943e666081d91a1d43de3919060a0ff0aa47e181cf0dc641fa87ac71b1295437618c830d1341435e15580ef05a942561a986eca1171b2438450838c661c2283fc2a9039e0e043728bee97db0d9c5f682d4a0d3182411f4207840e17ba128c1fd04a1418e7438c791d7d41863198706a01b15248464fe587ba11927f1c1a705b53f860d28c3c9faf071442f4dc590a63712735c4f91cd53f4e372820306953f0e1b381b10d420b5a174c2e904a53efe19682d89f671c2c35f90d69f5b17d40fe82188d8f) (ReplayFast.packedGroup 6 0x2ce40ef8b3c95b3427c16c4abf957e0fe41fe83eb067a0d0c5a6803d209212ec61281e317bd2afe929921916a200f455f859f0b4631bc63483eb00ce0ee42888335067a13fc1a18c5d089e10bc824909f0f0a2eac17f8ba122a630a463882e7058a2b6255fd25324322d441f58067007a0ecc37283470a221b8c1a48507067a13fc1a1850d033e206c2e58581036e31c42e39049213e2eac17f80f718520b9c0148e7d1e562afa929c19f0b32467a90cc3fb18b912ee85284bb0ff91d0e017874290371b9437183b324311f163e2881aa33f1b9437183b3233d49460f18be6886b10d47f5524f863625e4926ca6103122732925d24b07e60fe461a524b989a0fbc61d4abf98122f8c1a3833d04d631b41268c0918520cd419e839d071e2afa624c6e50dc6067c1d885a50b0127a62c48587189100de01b842f13d1492683c812687b70d940bf405d80ba12b41ed524587da10bc2c586ff00023faa132c37f04c920ee20e883aa133018c01d9098a22344440f09244a48f079c004524583aa3302921c0b508a549060ea8e94a47f08b402b523d845a309a91dc3bb092948e60f68d16a46f218c4298ba4a46b06a418b8e30a4670d948e55231a46232fc67381d5199948c691881ed03c238aa918ce4d03ae3a72917c1f303da38ea915c0651f8d489e7868e8503aa3ada90dc0dd08a545e600c917885e30a8c1785215850e0e5a7d3cbc30d2e3e9a8fcc06b1f79356e90a8464990332046ad51af836606d400685650f79185e0b98616988314746204bb386d22eca31dc2b3235d081e31d8206868b0d1401585f1066609023c9c3750f2540f613f903c9c470dac71144c387da130a842c069205501c60389084802f005c14d90a9244d455e448818b10e909464e8818b12f9005e00b86750ce209440734fbf86f222b21f0c4bd2435005e7df82950cfa0a7400b83e101a2033406c831b06d205fc0c28119021213e404e87bf1d563e060cf8cb487c33efc14e801708ca03841d98f8107c20c6c05180ad0db247e27c0cfbf053a005c07087f30a960c6c1b48bbf015a2fa408484650db2139c8ab8f80a44f1cc400b831aa44715ac2bc8614a3eb25b40c589c0a25f0d743764fbfa44619dc07380d31f7e2e646654fbf8e62488c33b80e7019a034400b854b0db23efc07483d3225e105c27385450f7e11848fc841d017d3efe5df831a84a300d46654169865a0bfa00bc169002e00d433a8671199505a600b867501cd005e913801701b241ec14d82950cfa19ec13a87310e461c2c36c86d309ca135c0b48e6d08a6407402b8b99196905a628e825123ea0aa41808fb702d23efa8fad2211c52096423685511fa248aa128d221018206f4714825908da15448fa8801031a1e3c5138a1314ca0de412840178fe6489c14a846517320a6c33e867b0db2005c41480571969005e3f98f7508ca2e64070912f017e005c8518565036e32d2915d22b031a272c916c9c1175a2742915ca5f245329245d68a64a3d747ac45d4f7b90060d4c7bd52278db21b7434080e701a60344074823705b644740b492011995428e27290a2a44b005c00680bea4471b743404755820a1d52744c8bf031a2242663ccc71d2e077466f4cc783e6331a669ccd31d12078475c52218a7a14ec544521f8ffa11927c0c3b30c620f947c0521d8a0e1444233521b80e20fa290cc5cf0b01485e02283cea42b18c41f443d388960f4a909ccdf07de3382908cef107e23bea16ec2dd079917be2c082030bdd483e377885306e648363d78396a41715941f4511d866e0cb416b423d833e08f25a0cb4122394826283851108c140461b09010823b0da408e45d187be1742903c757045a114a5a0cb4103e607dc61451e39d563d7a665cccb23c508f60d1823ca40b167c30a52038eae114a3aac4890ea9480685382f90b1d350621a8d40a3ff07341e58d610b420b6a66bccd703c23a2a2cac5950b320b5a8fec597212d47ee1bd837d106944a628f851b0a32280216ec04b05b924e628d85191271332e8948ccb03be07d46624ccba252332c0ed8ce4a22704848b142ab85560d0c1569112a3f30da47f082d905ae067c75551f78a6e113a8fac9bb2126272a8f9ca1b0bf629d28f8c0b100512d962b68b64a3df167c40a475585561d520ccc565033130561b38c14a3db04dc0b751eb831a22328f4c32d0e11479e044803901c9474e29d8a1a9c53296c0c689c686370c6c4b7818b13850c6e0c7831a997b16741e543d38b3a0f4a62fc03b18be0222563cac723a50136089804c996b32f48f28e2903b207c465a51e5997a07e40f18cb49c5332e40f28e20997b32f471481d503da32d2714ce9b03ae339265ece4b1c52078465e42dd86ce011402482dca3c7478c7438e8d03f2330a8f1d1e319b2078c66851e383ca078475f51e18556041407b51df80d201ac89351d586d205cc61ecf8b187a0d2a05ec60901792cee05a8b3aa3a7289c13b8a12a37f214c7ad513b919a3d6c45342ef86ea0bba854c0b301d12b1e13e8ac6a12714ec2754f0f8a7612ba5f2c53513fd1a7e00c800d024d1a6e34d869e96a7107405b8fb896570dcc5464a09865a1c123ffca430ffe28241bf904494131ffc1bf8b530ffe2a6c2a48b2b14122a2c30c91c5139a28745188a5306ae0a141ba91d296a70d8c5a9425384ee094a504d0d90fff)) (q (ReplayFast.packedGroup 6 0x31400f842f093e20442aec8190ec1156e205909e8a1b17c40628649187e10bc2ad8c0900ce00f41d98347068614340cf840b0aba00a406e8e7a8ab71864419801f04ea1a042acc40b1639130e2e98b40873f077c5ed41f783ee2ffa062c003033e20cc626925318ba0314630859f1752206c60281df17bd03160628c3b000631349298c5d0b12007c612839f18c61cec40c8f99086a2de411681f518090e7e6128003189a494c1cf8c5c818b000c626925318ba20cc00f80c516f20e446308c3b0b1210d47cc8819184a1cec631839f83ea07e40f18c05169a2b8c5ef43918dca4812062c003189a494c1cf8c5c8007000c0628c5d07222de41cfcc2503f207d45a680dd18090e4641987c90006031462e83d5072231842c4801f0a22141c21a8f99103230940f18bdf0e762b646314391975230140fa8c24818b0f5490480030b320f5400f86e50dc60cd419e819f0b7a160406286730ce230146328c25073e0e442ef891c818b1b942de85110a0e1b8426140038f9220cc1ea801f0dca144437185070dc2067c5ce80030b3216f42c080150ed2016c06284c38c86118e0698462818b0d1c19a8673048203142178b8c818b19cc6078b5b006a2f9c0ee80d716a9016e3728b4480071f24001842f0862016c634823716f9016e02d8b9d0f92000c2188b6a80b72e743e48003085e10c402d86451066007c5d48c691702116406c85a3172a21845ac405b90660f54288850713c631a45c08bd716d5000e5ce87c910660f54001805b018a2074604803508f3311c5f140c593c631a42c5801f10122f8c5ad80d918da2df202dc00310660f5400f805b018a2c7420b80db16b503165ce800300b6202441989e307aa1444283865717ce07946018b5480b720cc00189e3173a1f241ea801f103a00d45b381330f6e1eec7f487df1b0611e432b8be680072e744198559000608dc5d48b7d17262d9c5af40038ab219145ce87c9003e2ccc33a8b8918d230245be8003172200d45f181dd01ae2d42001c58b00b611e426187dd0fb6000c4088f991fd21d7492280c50ab609dc2fe4b89973a2ccc33a855916d70f54288850708c62d9e01a8b6716d62f440fb80d716712dae0f281df01ae2cf25b3cb6b03be2d9a599c559173a0f5428885070d0e2b647958b93166603645b381e501b62cba599cb8916be079406e8b3297270f54288850717253cae1ea85110a0e2df45ebc0d908c515663228b9d0f920f5400f85110a0e156456c8bd718d22f8c2c58c6da0d610d25ebc7c9003e2f5a2acc7c90c8a15645ce8833003e2ea45eb8c09188e2e4401a8be2988f076c6144bd78b5e16245eb455980b6156260ec5110a0e2b625c6c5df1261278e37291b68f9320cc1ea86e50f9230fc2cc8b8d13c6310a5c6c7c9187e30ec1ea86e50a22141c3708b8d0c8a192432e8c4717f609862de864304c2118a5c6cb8d173b0f549044b8d96b617c43e48c3f0b3230ec41986e5068e1b8c19a819f0b7a160400a81b7171a2dbc12084330ce6250a5c6c7c9187e166401a8bd908b22fec0ee80d7168d2d6e1ea881d8a2240923e4cc3b1066007c2d78b5b171a2d643e4881d173a2fec5d4876118852ea6372859f045e18525adcb5b17f62e760fa8c1c96b70f5406d8b4703ca2f6401a920896b3016c2dc4ad9806a118a55fc6d30d0d27be2de920893d3401c9044435806610d24f1c60d0cd64822430c9e90b5e414a2afc55f17c5202637286e104ba44aa0cdcc2d03f22d5200fc3eb003e20240e6819b10c20fd41f88c3a90c32d341f68b468337007c1f58809039a066c5a58c3507f63132404c809106607041f587570f46203241bcbdb03c23082419c51109fe114411b844e901b0cd41a186a305b12026404801f03362d4462883f518b920260cd801f0d333ffc5a683f71899007e00f80610a0e066c28884628bcb161c0e6401f807a066c00f83b10ad606e41f583350686492c56c86db0b97314461f83ed18b9007e1f583350686172c1f5803d0d32007c19a8343033e427c2f28e7d101206ca2f2c03d07d6066c28883470d32427c824833d012a036c06585e52402449c406883307da2f6c61081db17fd20ce19a833d073a13fc7af8b6f17b22fec5ce8c1d175205ec1c782e313dd20366028c2503b62f7a34cc03d07d60d0c286819f0aba00a22f2c347066a06cc0dc859f04811576824909f01ed066e1f58abf0aba066c126803d067a0d0c2f29049097630740f18bd88bcb0fac2ae819b00ce0cd41a185cb8382413456c424d807a019c0449253068e0cd419e819f187e015c2d281c118923fd40e68b771036171c08b80b710c22f8c6368ba116fa161c604826b049a317432a817b13c5157655f925307d6157461f81cd0b0e16a6929819f0b4a206c5f181dd1811161e28884ff0ec648fc22a455f83c230a22aecabf07fe079461d819f0b4a206c5ef449f8bca191c2fe419b957e494c1f58b51168e07043ab819b0b0e1a8c5ac419b957e2d1c62485c716ae067c2d2881b16720fac3ab848f039a109c0e082b700ae082c9298b51033615742af8b4d0c9e127c5ac8699106e20842fe8f2a8337067c55f8b470b4a206c59c8c490b8e2d5c28383b309fe1b9428883490b962d6c9298b5103360fac3ab848f189216a40e082b7093e2d643448699106620342f28f2b96aa077c3b18b3c98df) (ReplayFast.packedGroup 6 0x3be42b5801d002a022406982911f9a135c76681b903ce002a40ec7bf07d615e42b5860d003a00541f78f411e7a022482484d71c1e11e6256847890370ecc1d88f231e6a0fbc7a1481988e611b44a14811a1ca438a406c53d11dd20261b2839c8e7723842bec57d0e761f7e43a818f117d130e26188b68e7715f4393837f208a455a2bec57d03ee139426f84d704b21cec3e288cd11d211cc28d87190be6236446988bf0a763dec7ec47c586fe1f1239dc57d09be1b842a58c1306fe1c9c1d083330a7241b22bec1f709ca137c2a585790ae615ac013801d002a15f41d8873b18260dfc39383a520f249242f082970d4a1b7c30786bf243644ca3dfc3b307621efc87383ef0f930fdc67747c58e4e41123dfc3b307623c441d18f2e8f7706a400546658e3a425202dc3850cc9012e02d804a83ef0ecc1da854903ed1d8e2a4864308c91d8605980e48eb31754334475383520a0c71845bf8b7e48446724741804e00541b587408e870ed41d88537016a11423a0c0b317ca04940bf473b8af215ac1da83b10a6e02d422b89ff0c1d047605a811c8ce3183c22946658c6a09ba318cc8f1922074c64645fd85220e922f6c3611ce5179629b90b28bb7203c2f988590fae10ea2ebc2a907062da22dfd21307ee0ff477645b786a6398a2d8c3591f0e2f0a2d5c8bf031221d22d4c5df0d0d168e49884711269162e1c1910e8b133f442a8458782e614c40ef45858eea183a2afc55f128617ec480455f8be617d447b455d86720e722acc36315c901762db805c898704bc46c449f8af215cc2b5857d093e252c386895089430fac2b585730bc1127e38c870f12a911e649d85f31291116629790ec886b15043df43df8a8214521d1c3fd19f10e7e2958e5b17490e46148840484c31f5c21b424d8aaa154c7c2421386c20e8a0fbc63308c1077e37085431f09066e6638cd2822f0d947f940c586ba17d428e86ee80b707ac02d40a188da38a202dc04b03de3af2025cefd03ce3b4a019c5e7234e183200fc27f0cc9000e00181c1066a0d0c019801f209a128416c401f8066000c2d283b10dca1b8c7fa89e9000617b42c3801f00962fd40f18bd08097077c0fa8bd4803f00cc001804b0826007c63487631812016c2d283b10dca1b8c61481db13d22f8a025c03300b6000c0e0804b0eae1444283880d022e3ff4044405b80060ee4203824c806700cc00185a5033e016c0508b4b24a607da050c05b0066000c05085a917fe07cc61040a18986016e019801f000616940cf876318a630b4929881b24a231a2019c01f00063124019876316aa30b40cd81e118d2170c5f3403387aa1b9400183b10dc616944f4911b00063124019805b03ba07cc5ea405b87aa27bc5a840338ba6016c637401f800631242d285110a0e067c00f80a1006603145a88b3d03ee11842e4847883ef2cf45a8881b08f1031600180570be20d1c19a80a1048203142888507163d03160018057080e02dc0e64033800600cc62440a18006161c2f684dd0bc900ce92989ee803f000c00f80330b0e13742f640338006007c207805a803f000c28885f1039a015c27f80b708a9000e001801f173201cc2ac800324a600cc02dc0751681007e00192530066157c01981e503f22f52001c0331066000c02d8c51003e314c5d481f6803f000c61a805b18a20314019801f0a22141c3a18f9903ca20645ed8ad90e76315202dc033000630d401780c51066007c0cf859900b6314c2c5842f1fd61eec41080a10416098462a82130cb61b7462c42618c92421a050c0030066166437286e3033e1da400a85810b8620da019c0c51066000c00f819f006616649298c350142016c629842f2412084e37286e30b7a16045c6894280b7000c9298c350b320314419801f0dca1b8c370819f046e278c02d8b750cee31542188c59171a16042df85db0ea6315a050c0030066494c0508bff018a20cc322865d13c6314a050c0330006494c5a58817041630d42cc80c51066007c37285110a0e1b840cf8ba908b2314c5ba858b085e10d43dd882101421914324826118a9028637286e3210e31542de867312861602019c0c50006007c1098c35169631440198c53085e195c0508b750e8204ca050c0dd000631445ff839f183a4822019c003186a16240628833003e08dc5d489e307222dd45ff8645041600cc21881330f763e643ac881901422e3c1cf803518aa16ac2eb42139066067c10983df093e2d542cf8ba9103631ba23cc1df16710f7e1098833033e31a42cf8ba9103611e46044213803e0f7c10945599096143612d921c893f007c1efc40b04b1084e10980c5003e2d445ab8b470cae10bc1ef87c50ec10f7e5a885b1167201cc4258b408427031400f821316a22d1c2d583df167a127c597855d0265127e30c80d924390f7e10982751681084e06286490c3217c4419801f0a1a0f7c13a8681093e09d43248619068e0cf410980d704de2e640ef8bd8842709d42f88347066a09045b7843304262aba1efc0c50c3220cc00f83df0aca156420580670a220fa406d86308abb3e642ae45598c9218642f88bfb0d02127e217855887bf143401e80c50c9218642f883b31066007c37286e3033e16040db849f045a2fec340842f07be2c7224fc03d036e082c2c280c5003e168c5b784330e7644c424f45a3807a06dc10585ab0b0a))) (q (q (ReplayFast.packedGroup 6 0xc44888751771224600181ef03c62eba43ac1ef03b22f52430c003185a2f140ea8be6904b21844128a9c90c317ec2fa8aea8a1b143436e876c90bf0d7450b484d8b86441241bc15512d514362868003178230a40f38c088a1b000c5e08c290a1a07b45a8450d906e217c571884d0a1a00fc2e5825890bf000c5e08c2903aa2f8a41bc16b0a0e000c5e08c290a220cd41a1816d05aa2e841608c03175630a419e83430f0a31c417f82e7146d20ce1378a1c904746fc3d745cba496172a40dc0650aca3f1a286c50d173120661fc8258901b0fcc12c476d80062f34617876d03da2d723b6cc2f00062f343b681e718311db60019115101a30bc0018bcd1032037457c876c901b30bc0018bcd101a20660ea8bf0901b319419e834315c6203463983f307f231646258cbb09752036288850717151f7e1fd82588edb31ec6328003179a0d1c288833509fe11545c3824308660854554449d88aa12747d44743802a0e040ff82a9039e3d240bb8345230200a48ef9192867f0cfc19882d4886b10d450e47418352086a39ac015014e47c2056c015015a3dca2d5cd711926054465145a399c233941f98ce28afb00542cf88228af3004481f456b9c5229da21ac9bb031a284a137c9bb0316259a00ec34f1d69005621a801d11b2135c00a401d8ad6238400e826f11a600543a189390a7615f447787170af2154441b880316ee214c5e188b28af3007400a8743123a233200ec435003a304a2b5c01d117d0ec63f387d484df137c00a424d83fe0a34137416588e6009e2c48bd2802b0054470801d0fbd00560b284d9003a15e42b58027002a0ec42d581730a6238dc3fc80b50c2a168c46988cd114e0eec2fd8c43049a3cb22d1c01d0b5614c485b45858a861c020b2c01d11ee1f7c470405989fe141c2ab401d886a23842be801d086a23844068584803b01640b2801d0b45161602c829710c21db43a0858511d21cd44008f6310311d0621a88e10b0a23a402c829708e6096404380e9016e1d0239ac43511c21cd42a8476d886a23848ab858500b215e42b580b31f2e18343b6481991de2f4c456476d80b20a5c0cb4735886a1474470409d86f6163a011c53d17a5007602c8d33004e007400a80230139168e1be828b10bd16166dd80588ae702cc11d455f8e1e3d6a250c4a11c7639340f98cbe8943128467381e91d81128691781e719b5127e64181d703e23ac2227c1f903de330204fc09f089e079c0f581d31d35113e22781d5227111e6069826c876b177c34243b381a6119202cce2d076615e42b583b50762016423c446386ca3df21d9c5790ad6185421a88e108c60ecc2508165093d128640c85a28767118c0b285730ad60ecc91185e1093f1cc42c243b38af215ac30a849f08c605941d983b11e623d1478e8f3d07de128439a8b611da912862b58027003a00540118291013a06dc5d3449f8be2059424f855f0e621a0a24fc29d0abd118e2b580150942118c24f85790ad61db430884a10abe3cf40f78efe893f1b742bc856b0eda1844250843511c2157c7a5857d093d1db60b285790ad618543988c32894310d4470816507660ec480e846509423e5406b84170bbe1d02250c435094223823a0c8cd08e223a239ac1650af215ac86f443582ca10d22c2c29d0d0501660b283b50766016222cc3f307fe33b20efc5850c1905960b288e108b214c439a81df0e5e155a39ac1650a822382289c52308fe03fc7d3445982ca2384289852f03be1164336903a8a27144c39a81df02ca361447047358a2615e42b5861503be059447087350e820a7434347418ce63dc2289c16510362382261ce211c62077465c444f9d0e076475f41f781b6002a08bc731022d05960ef81f70a3a144c0ef863702ca20cc29e86190b123efc37e4165912220cc29e844f03be186444c846d04b218dc45683790dfa218c43288530eda24b43ef915710ea0a7489d80b30e8203a41ed840500ea03e445b831102ca1354261492d91322476236889d89ca096244cc44f11992246387883290c31c2c1d2483383be07dc477482186c2159a289c51310271c2c80f458799ee20cc6804463836e0022227c3b50762118c22791f708a6077c1d985e31d120364409446388c61d0c44845138e1e1c74496446383be19bc3368179074a3a220efc58708c6144c0ef88e908b2233439dc46f11ed077e2bc856b0be21834297802b03bd161e23188210b0e1cea41bc51d0aa2200c429913a8b0f161c40d483387de343a410c4630e76218441b883308c60dfc41085790ad6009c00a83b100464924307903b0a5e02fc2af8d491b5e3c740bd8899113a24061dd88f789c20962430c72708c520de231857d09b22382419c83308c5208623188211067161c39d482188c61cec23187bf1037138c2d5c5ab11211efe14b83631a71144e470857d08c511e6307844e88c7118c2b985790c8615ac1d983b50762034c2f184510a26113a231c5730af2190c1d983b508f21504231447988f223842b985790c86034c3df881b06fa0a447ce825922ae207604380e69037238412c84e50fbd1efe2bc85730c8611e4470873706fa0a4412c8809094313948ab4479893e238440c84a110361cdc3df83eb0af215ac30683b3003a00541d886d3103a3c747888f210112412426b84791be520763df83eb0af215cc321881d0766) (ReplayFast.packedGroup 6 0x2852496c381125923be2a288ee85bb32f416e495586d225522f7c6290bdd0aae1a082aa966708bc903425b84b64682474c35d1f590d1e1a388e882ef120411c817702ea0f9439a802907923f9a598c2b10d2128262a2916e926f0dfc3938270926706940d082fc8cef18c4437423d84ea228c0cf823d034615cc33b886e920f02dc834467784ea067c0d188a30ae62d2c11ec27506c608f448389330cee06840cf8275013d24ce13a83a4920f0d8c13a89069247068c0d286e106fe0d2a2b9c36b0ae5243e1bf901692132d145a349078af615b40d1819f04762cc411e488d92521c6449386311c6e0482221d01520690cf644688ba824f004c012812683d306840cf84c303a607a46624127824e1fe2119cb3d120e24220d6c399065a068c0cf81ad048602cc5a5886e835b08cc221857b0aea06b419e833b0ada11943f980e10a1a023a46ec08707d1110e2bd8575035a0e6419e833b065a03640d1819f0486110c2bd856d0eea1832221c57b0ada18348f588dd083a00942bf8fab0a82110c230849b096a1232486c70f1759242e237825882431c942a184e30242282459948ff8e4a4182090c013004a067c27184d902421b3c16d48fd89c622365cd888c90e306844388300859b0a8c16646658a3a1992171c53d0df9021647e82e3010a374a171c2eb05c63a1a47ecec505c6377247dc1a1033e390c9208ec691f31474387912e91e306a413b8e4291ab07f47f848af837e0bb2449c89311fe17cc47a489f91fa1c6447f48938bf617d44a048898342067c04f88838dba0e92440c4c310ef33440eb8e868ff315b42bf86a50ff2220c457486fa3d623723fcc7f90c6221bc0b788af0202227c59b91eb0daa135c0d0801b004a06940a6837b05f921be43788768ff3224c0cf88810ff232340ea8c928ff3058c3fc48818342067c6bc8c8f03da362a3fcc1d71af918c62b681a1002600942bf819f09c61fe439984d90d4a049446a888909c2220468f88f111f2224c4858077053a18c2478c7f90026009427184d9024a347c399856d11aa13844409097121e24cc44d807701f6138447848f981fe220a478c5750036067c26883e91681220e0d0819f0d2e23c464f48818ada004c84b857f0d4a06840cf8877110a220434b88cf11060eec67a8ea503ae3972467c52f207521be080886e9113138c3fc856d0afe136435288d50026009409288cf10ee221434b81a1033e2224297885510de35a408088f19b0e075c6c64889911215ec2b681a1033e183444185f31d663a040eb8d1291ab004c00d8b38919f004c271801b09c2022427184d90026009409284d110e235c42d5815902be322a438c01b004a051a3fcc8711696248c2988013004a138c26c81251ebe0dac1a687f9012e138426888f111f2233c6ae8912919f179446788c911aa17ec2c648f99aba23fa478c71b121a23c447c851311f524362f285f5050e1c6c4868315064a2f0c4078936864b216442e878b0f6645ec1928396921b243c485890d08de0eec2ed4923969621c44848e3711e62d3449485f509b21344490858d12452d366ae8b4b90e222340c488ba90e3138c4384b4792521c344954907861a241a463d0b9118d2d16388871b12a5224e07e80ff11252d0664b8c95191a0fbc64d86db19260b0c64f4b3f967e2d046d483fb1b412d061f883f51b452cfe64b8c9507da326259ec3090626245248dc3bb12352ce62708088966f06847c04b33802600940d2819f05ae0b543518120965f06840d286c305f92c7e20e8d5a963b15ec2b6860e95f31b147e04aeb95d632a46f281611ae52bae5758c9902b63662575c15502a6338a572c54507ba40d256cc52122952abe13c8fee8afb14841dd843e884b072c65a426983fe09a47c4857d047503560ff80a901aa10922dcc5430e5a0dfc38242358c7a18e42c04229845208d41a542e385ce0b8c74940859bba0b946e3407f810a01fc014408f8c1a183c1198fa880830fcc23a90010b7100560478041002922fe2b782a90ae2159445f4aa980ae47bc22945c78d7e2e5a1e2c5e70b8e160205dc3c5017611424f7c47f0a7612c21a1c343066a000c16a86a493d314bc2ab49e3826e04ec39a42578a92108c31c8466802b005412b4955802a478a4a8c015182917be00a85ee929300547f04943802a30f249dc01523a924e600a8c5e926b0054755469b802a1a6a498c015236524b600a915e91ef00548ae48ef802a370a314c0150c510bce00a82f291d3005463548e1802a41fa362c0150d89236600a8b3691a700545d148cd802a3da245fc01517dd18ae00a862a8c5f00543174115802a045245bc01521e522ce00a8fa2915b005473e48a7802a2f82448c0152025160600a85808053005401448758a8e2cfa34cc3f31f9e2d62286c03f00ce101c1f48ff509020f3a25dc50d097621d22d3c06709be428c2b28ff48a2303640c244bb84b2144428684bb0ba61a6419e834300ca169a2e5c06502d622422d3c5cb19762242288c4bb0a22141c2d3825d173d092e00a8cbb007e092a2d3c50d0ba6169c5a0489988fe1db62918fa68b4f0cf419a839d00060d0c3b6850d0ba61b9437186e11132005436c86d3200e172488282ff02d632ec82485a70af219b42688736913312ec90445cf807e0f3225dc343067a173c1f084ba91230be417f81c890eb)) (q (ReplayFast.packedGroup 6 0x68c14e808f004200dc2b68013024e0f3a0d1c08f006e1c2c13a839907360a4414b905f16ba227c30c81a30a1a0d341b087ff0e32436448288a1122624640fe81710f25068e01b808f07320e6c2a486e1052200842ba801b034639b406e80d9049e1f8430883c3126e0fa2308c56d0342004c012857f033e425c572848d13a611120d1c037011e0e641cd837f16ba0a44010870b0ada004c00d80250a662d9c84b924906c21ffc86c81a30ff244cc44d818b1109068e01080db080e093a093c70b098618cc619408f804200dc385856d0026406c81d4021806e1c2c0098021011e049c14d829d0c2219c42a5903b059e14b405f88fd0346248447988950bf6351c270891a8ce3049c14e808f006e1c2c26186331b7e1b5433f4611824e0a7404780370e16114c46780d916c2130a093c08f006e1c2c308841d119e0694414914108a6156c1cd850101ba248c1b087ff024e1c644a34611811e00dc385855b05220a5c28683610c62227c3ff839b21b21c644828913123206a4495455b8e162424090c399059e0482286c0370e1615ec2ba81a1033e0a4414b8893000a248c321839b20761fcc06d92308737254c2bd85750ada15fc4a7870d12950e662bd85750ada15fc49490f5124d023e1cc829b052e00dc2bd85750ada15fc047860d121224a429790f511190e661cc8b65089a023c14e839a811f15ec2b6808e873702d401b870b12050e6601b870b0af615b45b288cf1f52183c14e8b7885f7351478184331e1909ce7ed848c849f15ec2ba87632069083e87188111e860ff468441ad8f16216434641a5816a43f20d1c91f11fa24f201bc0370af615b40d0824f0a1a03740d1829707360e643078b671cda224c00288611f15068e28680dd034a083c0d141a5806e093c28681a50347143406d8037053e09cc12780dd0af615b40d0819f0c1e1cdc3188591112621840d186d92239068e00981a30036008449d8b4a834b036c2bd85750ada15fc0d281ad051a0bec3218737243a254431842fb835a06942ba856d0afe1b844a8863101b60bec437420f8346067c199820e85f71b8413982fb16d60a7a17dc39905f5143612781a1033e0cf636e8cb485f706b414f424f8342067c12780dd09a5093e0d0819f09a60cf4127829701b61dd417d433d806e15ec2b6860d0679134e8888ea11ca6075c675433d849e067c0d1824306ce21dc14b867685f715d400d886f067a40ec04385e309a60fa2127c0370aea15b412780db01ba0bec2ad857b0ada1844352850d09fe19c2352c57b0ada13e4338c60f1cd918462bd856d0c2223d2286c5750ada40d458e8e6d08a61404286455b8af615b4009819f1796002c59c855b1cfe1a945728481212e19c2352c19f001215ec2b686111d0a2e1c32b89408ab715d42b682fb882a1782127c56d006e15ec307824f114617d4472424f8342067c75b8e8503ae345a01bc27503420a5414d8b3711ba2da401b80dd1702228c454824f03fa23242fd8b8903ae3ada01bcb3701c2237401b8b37053a156c33982fb0a6a1a942f148f596fa07647a18d4b11ea3d4a5bec1a117151a960d080130036067c5be86a520f602241ee800b03de2cbe0ea8eb08d4b15b42bf86a50f0a1b7a17dc1a1034a06140c0832d06d22df411982fb165e1d925bec1a1033e2dd67848ea103b2394a2adc01b0fe6156c2324b69806e05cc59b85750ada107405a85371cda11443378b81243a14342324037806e237414e8903919e21ba01bc0210536004c05f88dd166e0a742ba856d033e038448184ff0a021fcc2f186730cde143401b8b87119100de322803703b20754784403783423ab475b8eb11d4e47ac1fc80369207237414e903b10dd225647988950136247a46ecb370cea1fcc481801b08ca037446e855b8ab6060246ec29d0aea006c19e886f09a62372481cb370cea19f414e81a1033e47940708903016a2f1c4374903812e0a7414d829504ea240c1a988a311922dd42fd83249207240c479891f03fa0d742fd90331eb52cde59b80db0342067c5b48e2f198207847294b69853a036406d8b8116fa2cdc14d81a116d22e2e75b8ead1a7a23d610a843311e92da606d81d703aa2da259bc67d01b62cda411c823072d2e261ae8f5b0bf6354a5c3c0091a7610cc7424b818342067c33d8679093f127c6418e2f03ca39fa5bec5911cda2de629b886e96eb23247ad88a284e706840d1838504e524a638e871912512dbe186831910f52dae0b9836b1f15093e0d0819f1906333c6448673049e34625b4c1a1033e32d433e8cea8987130c8b249538e321c3c4a94b6789fe14047c54b618c6640325afc51d1b122f0a5aec17306ca248a495c1a1033e06fc1848e2090ef068c0cf836b0485130e38e870f125507a60d0819f098607a443b4b5b9caa17343804b598d720ac417f4b578a4a040424b4483890620ea5a8c5fb18ed0a3e1478f88969b2f0c4e44b4782ea22b41a24b458382114a1cfc5f307760e7a5a0c0f902f9012e0258008942b0de450a4b3d96ee388a0f4c27503d10486090863086871b8c1a14229800608a205dc53701750e8e1fc83a285e30c2c17848e984f623a2483c29b120d008e3898022877f10541df434786720d1a2e3c7250b8d16662cc918c9673000c5e640c58e32031215fc355057d083610a820c86470c8c8cc4a1584f6) (q (ReplayFast.packedGroup 6 0x3d6c13c91c284c309843f444b181a605da1d8c3b1111d10fe1b5817e8763221c258843f1776392427b83b10a3a141227bc3b110aa237a21fc4b1110e10fc28b84e909da14747ba84f6887f10fc1d888df021e03e443e871d0e1e22f43e288ec887f23441d888df087e215483d88bd11621c7443d4855812e02cc3e8c3a9075a22f445288cb0e3a225221fc3a9075e0eac1d6885507b613e404b80b3114a232c2fd843f0fa21f5c3f688591e1e157c353826511d913de1d8894509ee2442443c4b1076214dc5b68f971eea179446f80f9117a1c7443ec3af11a21db4458487b8a4622a227bc3a9075e0eb4291869710f512c6439888f0fca12c427b87ef10f20d940978f9711a222d4465853517ca3e5445280970752209c3988b5108e2239a43cc70f0e3221e447647ef831e22f2258c4f70fca223c1d583af0a7612c43f787d3031e0ea41d688d1117a14d428e8f9717ca3e5446588a5012e17ec21f47e58762237a282c527127d13de1d888df0a0a123c25583b107520eac27b87e51862139c205887d16851f9624784ab0762139c28284f707561f9443ec51907520ebc1d5815702ba22344f747e5880610445a447d580ce482c7fa47a580ce405227bc5190a7e0ea41d788bf11361f8c27b45ed8a320ea41d783db01f21c3c24a87e50aa114161d883a9075a237c44788ed0a76063c28c88bd1f2e232c28285ed086e17ec2f988ac8bdb0ec446f847110f114161d483af07561f443ea87ed0fce12c427bc151092910e614e8f9c876322cc21c88a709ee141447688cf226a232c47385f307621a5c85888b08873141445983a9075e22dc29f843902e2149445f87e30f4a125424986ad01f2040434988b50bda22c221cc8a7119e221c45b853f114e10e444b853110f910e6443850511660ea41d784390faa1f9c44785311f96215221cc4f70a0a0ea41d68439012e20f44474887914e221a45bc4d111ad229e399850489ef141439984f7110f145c81d44f78a0a1ccc27088c509ee40ea43ec50511660ea41d783ab10aa0d9407c8827092a1f8c3f684af0d5a22d227bc4f70a5e232c23788ed0a0a21e689a88e689ef14c445384d1116e223c45983af07520eb427b87e709261a4c24a80f90a0a03f408088870f4a1ab427188790bda21f2443c4d109c6221a282c505117922fe1d783ad0a7e1ea245dc52309291e961d783ab0f4922de29f88d69167136446848ad91ce156445248a782e2223a44dc3af0756226a39dc70b097514162718873114e1364468873b119614c427080b50bca2cec1b488ad0e5e14144f448ad8a46239c458871b11530ea41d78bc30f971a5c7fd47a58f4a1f2a39dc4e30e7621cc453c189111d1cee39d8d5d11cd228e1e683cb001a482a39dc73b11410ec61d483af075a148421b83b1092522861d483ad06a6149c2f9871b1cb6203a44fc2a91791226e3d287ef096122567ad85fb112721643eb843e911b1fbc25284949113019c0104885810e038243fc5f3174921ee69a84f690ef0d8480448719e12343c0f08eb090df21bc79483f11e7121be1fe83f71e3121865a689be8f4b0eb41d787a4851f0dac059828e905701b43fd4811a23a449a050c0a104b11fe61a892148ec714f454147438a62426a39accdd03c23a52362c2890e2a3b1a352c021023e049405491ca8d37011c8c846778a460c2421446718e4a1612318c82b105a3d8c4298fe28c5f150440f45e98bce17a2009c013168d05de0098176802b004c00a462b80262be203fc01300fd18a600989e2878b004c1e24235802608d2308c013117d092e009824a8bdf004c3a140ad802602b22c0c0130e6915fe009919e8af7004c4aa4575802617ba2b6c0131271156e00989348a1b004c34d44c3802624c225fc0131259112e00988f6888f004c47743c3802618a21cdc01311c10e6600986c4847b004c46c42338026234a0f4c01311990686009862a833f004c317414d80262dea08ac0130229049e00988b68243004c4594037802622b2014c013114d009600985808043004c014401b870a0e0c0e540138042067c0d0809f0dba0084444801311760a0c11e40138026008447d801b09a2130a00dc02111f6004c86181208027004c0a78025003600dc0a680210342067c47d809f024e0e6c0f48233223a138c261906107310e6e009816d0735004e01b80210342004c00d819f11f6027c1e181e90112177c270839887872dbc1e18914806f008400d8025006e111c0a3844b0c62130c47d444b804206840cf8871013e449c366911c888f00dc01088fb09c6130a1e1c31110fd0e6e1cd83c3088e0e64261803700360094861814c888f18c401081a1033e027c1ebc6db05b50f0e0cf81a10042027c1cd80210342067c36d86d505b60c04042863107862452093c02103421b34180808510f6245409383c38e3a245a1cdc02111f50d361bc8f6c806f0e0c01b4273a1a609cc75781d71a1509ce0f881d9199909561c38942849f0da459d41a3837e3742093c631216a23f2047c1fd04a900de35f8932804315ec2b68037011e008430782970ab50086047866f053a0a6c01080370e1615ec2b68615088e112c093903b0985049e20e801b004a15fc370854920c236fc5b084610676014c1eb8273097d023e01080370ada004c04781a3053a093c09384c3212e2d8406c873c849f) (ReplayFast.packedGroup 6 0x25560c589bc92a738b4130495183522e224a7c46d0aa1252e5418a47059a295a37bc53d0b121bda4a3c719164925161b18941852e3df249fcf5b144124f67ad8a1e92770d7c1ac89be927326b41dd89b692570de44b4426184c224ac0c78972926b29e42398a6691bf1c348e848798e3621e2130c42704c121de38d88de878b41541e2464b8cba192a047c27b011d1f561bd887689071b8c24143a792120e9a203c4070fa9221e1b088868c230e04308432586a20c9200fc379003d17be1b385ee9267135412c4931815e03a2495ca5b04c3098426a846d04b1237e2f9868c8a33146c28c89ae91a309e44c348b981fa2b72130c261031e0c6c4b989690e3a0d4c45c897d0a7a47444bd88d109d6259a468c36b01662f9414d817f01d225d4072806111be03342ad896a91730d4c38e83710a8a430c4bd8281101e3d9c42e86190f66422c1cb830d12d91f4e4688fd88d1718641d645ad86a22aba27bc35309ed098618d8a2714b6146c495826121d2299426585ad004e298a2d6c31b14ba13ac46f8a13147213d61b580b3053605fc07280cd01a2156a130ca5b0a36151425586bd2186132c5318a5d0be613d427884ef09e616b41b580b302fe03e426a8a590776098424a45ad94b6298c2f986f31172284c30981fd1eb60d7413d892d005a214442c86190c361f5c3a48709086e0db41de83d90d1616b227ac51b09d61544509880306d602cc3e984a502fe03e426a84f514b124ae49588f489eb0eec27a8494925b0d7413d8f6692571c648618a629253072465a492781a2432248ac369023205fa39ac5f315750f1681483c482970d640a541f3807a00ec19f910c83bb07cc7638ea103ba33aa0f9c73503e62452465c8cb1bdd24962278d0e8c87179c2de866b0c85248e27c90589243151c845491f95c644f248bc3dd0bc5010e0218240916722cc66b81f3122d21c63878b2890732dd441c81e303de38ba348c8710d2233ac0f28ea09237002448d81ef03aa3aa248dcefd03b23a6241ccb2f1cfd0f062b283c08cb33b5c3258f3d0ca23d12325c64b0cb23cfa3bfc1750efd20d64cf823e8b9b20d48538e550392173441c49198e1e28d248bc1db199117a648982410bd2183248ac1db199d244e120859f047524468058b2292131c7438787191635241634286830bb207a240fc4fb17e516861e183e3103d0b761e585a105b9240e1b9836f14ad23fe1dc845291fb3d0c3238f4a916b05d48ac42438eae399c12148b399c63a640ee8ebc90df050c0a08020880307cc0fa84008c17182c30180248f93387445a4691916621c22c3c6d905b1121e87383a30f923c4209fc86f0b0d04f62438690827304fc23440b9827a04e2054c0a9017123ee28c851b14e523de34b8a7291eb1c3c53248f388da3f62477c635132904e609c802091db1c3c4be48e78e1e239638c8a8e91c31c6453148df8a7a2d7a46ec23b047e164c4cb48d989de1db246bc70f0e3226e2166c30b0599234e18986c491a33f4401148cd8032003409248cb82a6367a464c01907d102e605c8020918b186431748bf8ad2395a174c61f03fa0ba442846af86d6468a333ca410d2e29f22d6c6af0c3a16b433348bd9efe22ee81887b4869b187c1a648b78836044245ac1c108ad22ce0fc916c8457088c115834a821b043405c83da81e703cc7da48b1897620ea456c5230d1922ae3718fba8feb0dcc544444388862f1a3f7c7ef212d044608887f49153044483845638222158a357c1110d5d20ee24d883a914f16447338faa85330d8c14c48a58a461a5c59148a18fe640ea44dc69d0d420f0a44bc38311fd22563e084ed9ac239c215fc8530d1a3fb427682be91270a8c177488f86f2313a3e8c7230fa122361b28d64910f0dfc39383a084d33e2411d8269056208a243ec53120ed21ee318866290f33dfc7bc87f890e7470c407485586ca357a2c2c6bb0b091fbe008848c8fd31ccc46747e58bbe1fea3e8cdbf0c661ad45a781e90aea177433f476b8e4a2a6a383c3310acd0a2e145901085330a641d7c7310acd0eb61a9871b05023d9a088c70702221f940c6876b0a3e05c41d783ad117a23b43e8853d21e21e9c431885b17a622ac6998f7f11491c1e08887e5031a05c42a488bd06fe1c9c83c83a523361c1c54d88b104ea0a5c45a861911560d7c45281fd0f251f4645e8e2d11cd1dae08887e5031a21e445e47618dbe177459880248a1b143436f85dd231e0092395c5f11cd917b620e8fda8913026c7ea43b1837e3a2a05dc53702e610742a28ae50176145406680d1091200821d5c36b0166061a1d4c08701d10c860fe834c82230ec444787610fca235c1d481110bca147438783ab02fe025c05983210fa10eae2f2836506d21cac458887b11a10446387811111a221ec439810f1161044608888728753235c3f783218a3a0ea41d68f9706420eac1ed43219f2e14741d483ad06420eae04b80b3119622942fd88930abd0c867cb88cb1f2a14d407c870f0a7a0eac46885ed0fd21dac23687e70642096442b83dd21fe2dc23b5c3af075a148c3b587e987520ebc45d472b8a6a14745f28181012e1f4221cc37f0e5610e23b0c88f076223b43b087e90f8a24923f4c93711791d863f287610fd2235c86188e68fd311c445047618e3a147446b88cb09962344454824f1161141614d876089ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21520d8c02707061b841b382a902e60d2c10081b10bae162c16a8d1d038e156a0d8c0b307061b841b382a902e60d2c1008fd303620e642c78fb71a3a071c2e4855b1d061c22193d083004d0b261b182970e4e159a013c18f004d061e29a80b306d60a6c0c3424d869e0a0c0d4917d064e0b22092d021234a04920efc77f0249035618888ae81470d948204027814603540138a650a3600cc9108a8f08e21544401885303be34cc49f41dfa442146c54784710aa2200c4298a3503be24fa013c0a30066009c126853d0a36298c2388a5f0aa2292448ad11f1001093601380d5014614f428d8a6308e215444008f630046289c069824d13a523961428740804f035405188e50a7a146c019891508e2009c2a888011ec6008c5d68a251a6613ac5084027806624541b2802720de28ba013c4710a7a146c013491594aa2a1c5d686ad05e204bc4328a450e8e2efc5e78a8091cb0354051803312820d9429e851b122a11c42a888011ec6008c38f847111c924564a083650e3e287c1b2853d14660de413b81fd127a214442c835d171217ec7b1878b035242fc37e86fb148a025c30c86a7122a0aa48b18f95013a42143f9494186ca25024d1c31104fe374a4cac9a31005035606a89949347214c43f40d580664884051857b0636146c0c589cf08e2154440088031ec6214c06a8023137a0a4420289139276203a38fc2911ef915ee0c589ca814700cc71688ef14be43ac53289a3052a1c7c236825901a618dc48985df0e0e039c07287f30d02284c8f7800b014615ec0d48a388e3f146c2a888011ec61c7c4e949a38a36289c4898a1303fa268c13a8f5b1372214488f8a4893733d6c5c48857034e06a43f38a3906d22ecc15482d514ba455416b49a3944e244c509837913a63d6c236885104b23d8c38386fd0c320ed44d180cd09ba29742898a3906d2156c00b80d702fd268e073840b08c9244e1b580b317ca14140bf8a5d01a20334289855b147123be716831a8e3f045c4559228830f2edc0c3810b0e2e04844488e7a8e2f034403e80e28e0f03444f740d5975a2702019c0d5006625ca211c39b069217ba149c37314f500ce0c780d514b60a4c83a80328527035441a428f8e620a4c1be90c50e0e0f9206ac03301aa108c4b7828f0e2e1c7c4be88ef12f50a3e48980d5084600cc4be853d051e259c4dc895312f50a3e4b7853d0a360a3c4bd897188e2362443b428f8a7a25bc28d897106360a3c2f88d890d19108e06a8423126e23b2211c93701aa108c4d1896712f611c44be853d09d5268e699803292e311b44d1897093df01f407349e38bba0d1a211c0330e62249c211494b8bf6287a489d0c10065035601980d50e16431c06a894b0a960e9c06a89ef00660f9438588ab08470a542a286371eee1a1434184230bba185206ac18f01a917a60ff857287cb18dc53340d5929600cc06a83e514c64304238851b21d215421f2c0d51296146c01988ef21d2278c2a840d59226252c4f78033155e430401990e9099629742a280d314c611c44e98b5f06d607fc059828d01aa28e42f4817f07ca156a557c8ef14ca43a44008f6314920ddc37e861914cf0a54069908893c700cc23689a314b1244e0c7894b006627bc4f189130c26430453185f308e2152c39b8f4a92270e040b9836b03fe02cc146839b0ae609340bf8003008e033c3bf86a491570a541c0817306d607fc0598f89122622ac0f481a11fad09a6069824d870205cc1b581ff01660a34134824c91eb1c7447a49ef92960c6a4f1c9b90065274e2758a1293730a54069863701ce03944dc90e100720222130c38104c1252e019837d052220244a549b981a63f924dbc3652466406405649af81a618dc84449a381a618dc7f2494b926e252c473894b126e00cc2a5818b13a2273c29e84711a6613ac4194995831627424a5c731006634bc4a5495388e213aa4a5c29106fa24ce0698637125b43bc05fc0e501ce00e405f492786fa09860ff90c48067098449b8032906b25cc0c589c685a70a8c279914284a70dd41294033806620d41698a2a906b00cc53d4253837e094a169c2d3006625ca169c70f04c200cc0c589c70a7a254c53c802310c621a442987d914f214740628a170aa220d449a403385a628d4169896905a6254c519871308e214f401988e589d62832019c2d304c2062c4de836512a628cc389829717ca3df45168a25059a00cc51142d385a625f4387853d135e0b4c4a9897a906b0f741b2829713fe02cc0748917203a0f6c03e803b019a40a42ad81b9106900ce05983db13fe13f414b9125032e04244048033067239ec493802085a7254c49988e512a624cc4ca82d304c110f628d87d90f5610f2169ca8f08e2146c2f981df144224fc0fe892d04f6216430c878b0fae1ed404b92331f2a2a0c27e84eb09e210dc1dd911904b1077e5478365052e02cc5f283db1efa295c4a5819705a63f0c0ef856f0396267e13f90f892671c3c29e851b126611c401349338a7a254c4cf893d10b61f642658a8111e624ca4cfc95304c226541b2829713fe02cc5f28f7d07b62a0452a82cd148a44940cb82d313463f0c0ef856f03960c440df8e9709aa0eec537499592a6265446b897d0a7a267c4b289af88e226b62f9801e933f14f44bd835f11bd265e1ac88de932b062c4e789d108e217cc389853d003d) (ReplayFast.packedGroup 6 0x1de62938e5e8ebb0e0c8da41ad951a2a2c0d68a9b035a2adc3858a1d0a4e1a3442e87b317fa30ac529830d0ff10e2e03d802086470aa48ba41ad835a184c55b871b0eb906b60d68c1b156e1c2c1c58a9515820d44293868d10ba1ecc186832287171c2c0d6843b156e0e2c50e828106a61c2c293868d10ba1ecc7f788590f163f5404b809b061a2b6c83d89f0871b025c83d438b85020d3c293868d10ba1ecc7f782f7860e294a0d6d0d9156e1c2c17b81790a5210d404d8a31035a42f217bc70b156e184c21d86bf053e0a24760838d07160c4c293868d10a21de414482f71542152438442f78f1e302c1c181fd05ee0f623bcc9e1157a043c1b482a90b0d0c8e3fc839705022a5217bc2f706451d7614f82891dcd1c261c18fb70b1e34dc3844759820a044c0104201840239ea2c2caa7013627ea2beccf103da396221dc02b087639dc4bc443b887613444bc443b805625e46b6857d005625e439984e104b20b3c81d86130876034c2c289b11306258450a898a8b0b25ec2f9846f0e1a3d2a2bec02b12f215f43df897c8afb00ac4bc84e104b21ccc1678d510c2625cc4be85b9110e0b7c36781230b0a261c4b2857d1369161623785f31dfe38447a38daf058a20da2becd1b133500ae015896e87371f3c3eb857c871f43fc2158e64805725cc4bc802b07360a6c39784e109b228041c787110fa225f21c7c4d912ea138412c83bb05361cbc765838f1ded0e6e4bc839b0055031e2fd80c71eb50e6e2a0872f09c240ec16784d109fa3ddc4b4843b01a20e6c4b6858512fa1c444b389770bb744847ad45858b0a18cc244c3e920390e6e2e3897d0e22259c1cd895685832e24160876c88771fcc2f19015244a019c070439b8bf63d6c04d80c797f22162015c9790056031a0c9c35f0a7e237a015c97b12de25cc38d83531c6e17cc407885110b63d8c3a5819309b2255c4be8975091225a414680d30056039404b8d1512d60e6c4b68bad09a225da0c9c3530e36203c42e87b30b8e25b4772896905020c347f740c792e625ec4b785f312f210ec29383530e3621dc42c885b0f161d2c063896712d2255c143809b02fa0c9410d80f9034e0b04069896b05b61a74350844b0fe61b6481d40c78be625e421d861302f225a40c980d30ef213843ae8259018e11bc6b544ed84b211bc3ac44918626267221dc43b12f625bc244c61f06a60eb446f846f0a7e0964267897688772344309897b0a4e17cc244898113560d740fe8fb112be026c7ea91510f1a1d2c3d5817d09b22694270849104b211bc21d44898be6149c1a9871b10ee21643c584890be614c427088c309b2096449c846f0bb63c7404b84ec8913259c244895691a32c6c46889a896370a0413d898096131c8c8284af98292377a56ec37d10112abe39387fe9547430426082df0d7e184c8b390dd1bd126be094823c89871afc261426184c226ba303c5dd0c0e1a1a533c3c31209093607c824c940332f44458686815b0da45f48109015a06122c2c7290c5a16124f7c95f134a04044c849eb9dee35142188f0292270de448949d38a4e21da4dcc71d0e322c223cfc79f04a526de0138943127f24fc443871e9287063c52d493f838e1c7c0138033031e29d451e8a5b087229e42898a7317ca48cc50b80970bea031481888e4906b20d44f580ff140120d607d80fd15cd0c9e39183268e3f009c53d8027031e1c7c52d47ed9f1e031238fc0270fda1c3c29e8033106a29d438f8a4d175a0bc409786ad10ca28f43a38bbf1f0629ca38fc36514f2250450b80c510a23d8c011871f1455244e30f903c915f166411f47ed831e009c7168a5a838f20d4013c0270e3a071a29ac5792041071e01381c70a6a1fb4470837f004e1c2c822485586ca34c23f6c1c7004e062c38c89ce8e8340e42c58d370bad159e38c8a868a6b071c47380268a230d84413450986fe1afc8ce8826838f00cc01381c70a1214441b4870b0a9614d42ef90610c6636fc3e883370cfe1566367914c8a6b2efc2734511838e142421c80270066297c89f8149096628e4524830b0a9e3792286d061065a36fc319854908ca3d7480e823d0bba14443424509838e44d418d44b3825e2922193c6bf1f261424313862d0a1a139a18ec2772289071e71688f5004d068e34b91ba804f063c01340d594660a1c506405b8c5a0092013c03300b6035452f853b14260c6c01389d31eb611b4238885104b2298c3f681a3177e1c8c87b8a5d1b7e0e0c23f86a7096629220d1c4dd0ab1035601388870066009c06a853b034644d40e3909308da11c412c893d148a21642fd85130f162a044db92330e0e025c13a8740838f146c5078535143d06c62388d88834744d418e40d5910e286c2bd8439150e17dc2388f5b10ae216c3f387d90a36154421e84ef012e0f6c91980f914fa199c24b405b838e159c01980270636146c52f853b00b6298c23885511002200c3cd88531dca06c406a405b8066009c18d8a5f13fe13e402d8a27064e29240a4812f0e462d6c0d14567838e0c6c0198be50ab328e452f851314b9071e0138033110e071c2ac831c8a6b11c46c491aa863b062c28d857b139e14ec2388d8912250356524812f144e298c407831d06ea0352111c223067d016e14686e1070a3d240ff836700b639440658013006e2a8c4a1439986c635920e3c37f052e)) (q (ReplayFast.packedGroup 6 0xa6c015866f0c0a17fc0d6823d0e060cb459d8434835b00ac302866f0bfe18ac1b88275035207f40d68b3b065a08f438141ad86b2471483982a314a5051614a8a30824b2c747264083857e1eba015c1bb00560a5c50e402b828a00ac0418275035a1dfc0928ae915be2bcc1a98527166e483a092c02b035a1dfc0dd8145010609d4092828d156e2ab455c8aa706b206d2092c02b028a020c13a8125035a1dfc53b83590a4e1bbc42e87b30f9e29820ddc1450056020c1058613156e06ec148821505f62ba455e8af115e60d744898f5a85f70a441058ab70c2609d40d48e851c9a0c5c21d81f70dae3a0453b8b890d2e3d6c0fe8acd10b22b4c5dd878b23ae27820fbc08b09ae07da10ac7c71062211c0f041bb84162adc30981ad0e6e1dfc78641b58a4e483a0a2c02b01061c2c3ff83a680570a6c01588470ce619e433e8295053a09d435281b50efe051421d81d503760374224807b1f7a489c7568ea71a7a10bc10a8aac8377134c422913c836b179c7868e531e0606a455682fb085e177c2ee92171ded00ae14e802b135e290a015c02b01ba0a6c3e386a5052a0a742f38b491ca634b433d898114ed00ae3528295053a0a6c015877f087609d40a281a703de07b48f28d0f173219ec04581ed03de33ec68781a71a06139412c83ed0afa1b6426f8d0d0f820b0c63f82151541051634d831315422ba43068abc80570a6c14a86a5053a179c5a48699037606d40d988c1106215940a28691001a16ac0158aa304b201dc557cce319ca0fe466f4aa38da613545a145ab89ae13941f485bf04b105160068011226600ac0a285aa8d330a5465a8b990c8a394c7258cb900121a64723867b1902015406c8d2d130201024d7c31314c11a9614e80830c491a6e55386a5160d18968ad8a6089130cbc312442581a2122217ccce702ba36720ecc1d905f207bc0ea8eae85f339e40f18e2a83b33c1472681d91d39079614e8aae8107020c39382f883c307940f081e303f233320f0ceaf03c2342a045c08b084a07b40f78d0a884b339c0f88f0485f3020c14e87fe8117393473c81f9197d020e04581ad01061dfc212923d05f20a343098ab716950be6041808b05f114d60a7924e884b022c0d6877f0106037417c828d0c262adc5a342f9835a053c14f81c18166493a045c08301b2022c2ee872304ae08f46df408b8e46020c14d9037052a0374606866f03323e4c2124083810626bc0d6808b151629dc2f981c1051a211c118877f1c9907064d781ad14ee2a2c2f9924d0106022c0d6814f0efe0a7c6a1836b17ca05fc34d88cd1f7a48c42248b4d1dfd049654585f314ed020e4d781ad15461dfc146814f011649341b58be502fe23345458a770be63c146a185d504b2070429a808305f207241c18124838306b43bf8f051d3a07647268eff03822d362188ef283cb3c1467381e51d392cde2f98af0954726bc0d68b37156e053c5514b4b846239325a3cb470a6a09625a4c1a9143914d60a78ce702ba055c6ce8de909aa137429a4b479e0a3bfc1ff8ce6968715e41804b37853e26be59b867d011617744d78dbe966f022c31987230cfd1a6634c80088d4b2b24306c1fd1711179e5508ae9157a13dc56f4231943a06a452141d7810601f4010408b966e0a3414d822f035a0f040a7877f04622dcc2c983eb0c1a179c36e903910ea072c8b381491b9237ac6908db903ae328c06d840d1aaa022c6f14231966e0a6c1e081ad029e1a94118477f862e0c6456f46a597ca493a118c28d029e08c43528fc7119a05fc92746a5829e08bc11282310dc232d406d924d148605fc18b88cd0076022435290210efe0e0c26a800b22ce2d0c6e4477986a60c543bc4b378c26066433782950cf219ec82b8b371f2621d486e81cb0292459c6e48db9168707646f346999c961a64723406b80d601940704b3789be184c14a866f03323e4c0e58b370b36433c30a4b378c26415c33d86790cde1b7c65a80db0f0a119258bcb17051209f45694b17959209fc58b4b2f81a6112c13644c58a8a02e42624b29a2e605ba23cc2950c6e11e2591cf6b04a52c760dd91da9637032c8774ad9855e041c7274a01916a16024dad0370f8e037a4d8c9b102c6056465749b199d2055c6f5488f911e218a22bc45723b126ae1ad909c934b09ec347499d9d7e211c718499b8e161ffa4c5c019001a444a4c3c3c908a1115e0dd905708ad1f3e1cb8fef06e62b5224ec54901a61f3a03cc3eb00f102ee2a280b502e6107405d849c8f9f1904846479d861e1f3a3c9c46f15b10cae06880e285df0a8c3c9832b0dea1e741774983819a1d624c0c009086639320d6c1ad14ed259614681ff1679257e1a98307057e483249cc30d0f9d06b653081ad0de61cdc1d3843b12722a2c1b9895f051a0d4c29385f310ee21743d98289003a397c60c8a430bde1eaa4afc3730c262adc1a9852710ee216442e878b0f66257c72f8ee7143a1eac00e8a430646273404d8d4f0436037491c495f850e287249cca8b035a1bcc1d3843b0a4e21dc4288f631462440c26b8a8490d70c4c72f483781a200823e7c37310d506b60d68a608f1b03643f941ad835a1e342f98a8a8f7f0c4c2d8478d8f1a2a32165c30705951e365458ee50e360a241a98527101e21743d9878d1836397c3d5c30d14a51e3635f8a3106e200742a487091485) (ReplayFast.packedGroup 6 0x25c24c0c981130a261c7168846930f26044c288870316274438784ab2206218c4298761052e25140a489c1025e268a4c2c981110e3e5c38f4981831e152c2f3802714b51b2e2b485650d9525fe299841d01a203342c0898700411e0e37085490f0521de54080c514311cae36f85df09cd1c4e38e8719135109462bd897684270dfc109401f8e5638b4128872b003e19f21c6c0c101c907de0fb8466803f2a1c00f8a7510ee0e3450d829716ee3d844e5837f12fe2a221c6c38d1396026c3c6401f950e3e5c4e5818b12ee1c4c4c08297016e065c1d48f610be229ac1bf84732442007c54447138e161c4c83c837f1511260650d8f9713963dfc4288f630046221c54443b184fe0ec24bfc35f12a714f446f421f82e2239c28d81fd01360d6c3c6893d10b61d2c5a0821e928f1e2c4d5421f9eb60d742fd821e871b0e343c649398e1e251a491c0e701ca01ec2c0431f87860c7a438c71910e1094626b825092330de459182e28ce717643398679083e00923e9c47313a2272429e87d292270a5c05b80e90402241e040838a91c30cdc4a648cb8b0239ea45dc761139d0946395867d1c5a094218fc6830d0a176409342518066147449b8f97108e094438c80230c3e0de4431886710a61e44062826f052e02dc4a281970be21bbc5d2827f063e42444e0484792f6062c4e7478d83fa09ec45d80c48e5719f43c6872b14be211c43b818d13962ddc83d8a1b012e1c740634877804e25da423c78d0e5629d210fc85110b20f643c582a11e76087a395c78d0e5521161af809b0bf63d6c42c878b217d19fe391841d16c218cc2a48dbf169e034423086b50fca19fa41fc1fd04ee412a33fc1270cfd20c629b81a5016a43423e7c0b705361f1e1d484b08e131c243cac71d11c11c263848a870e1219f43c68a5f14ea146c3ca85f310ee063442c89cb0f162ddc83d8dc114351e564db89768f1b1c2452f824f0eff06344e54761818a26ea39ec9571efe259a384c7090e57135c01947098a96135c2f346f7816e08fa375c48114b91b1e2a290aa8d4b1a941408279143d1a96531827b142519f62418a228c1b02dc1d444838c1a120c4438919146a38b4519867d16ee251414b89bd144a135c5178bad10c6214c5d2887f0be23d94515467d890638b45198887146a14f448c8a0d0c5a139451444838cfa289c51a818d137a2ddc3dc84d7064628345158a2f0906289234dd0f7066e45c234cc71912a519f6513818d0e3a26f483d8b770f723dd426b8a0d145628bc29d84eb08e211b45198a290c661e3460f408d811a22da316c51d018a18ae2398d888c4b0a747b0833706c245c2306c60d144502ee05d86c68c1b18943068887123118963068969127e093c4aa460d8c1a1c74513460d8c1a25a2193c723107e0c9a306c9b70bff152c2f3c24f249d16ae143897e8b1316245d641b1836221fa2bec8cb02c2056c6bb455f813e1f1c6654539996633ac0aa8ca0855714e415544d38d5a1bda240c481099212ea258c0b70c12480c48344a784fa24e2241c55f1f1e243222bc6b9231d10be35f8708870702dc3048b45120d0af63098e3a815746f42f28b3b02060cbc7cd80aa857314ac1aa809b05723d6c428885b07b21d2c15e426b868e09aa15cc5fb013645847ad41e5933a38c42e987c71062332a045d14f043100ae015808b052e3e5c148829d03ca0ae45788aa113da2af450a8af28573022c14b8a1d07060ae4045802b1f2e09d44e682bb01160a44518438381160a7454542fb97861a5c0808f9085770d5c0fe8f7f035217d46a941e583ca022a15cc08b053a266a045c08b14c109365a984830c1508563c588591efd07de20e85331f72408c7d441d987061afc0ddc1372349022e0458a42828b39ec41b80e0824b07f42fa8125057208344d2408b869e0514015827503762cac045828d016e0c4c0ec87ce81170c4c04541b587723ea2045c08b03762cac0da408b84ea00ac045814503762cac545829f0e6e0d3c21a8313003a17d443c81a90b621ebc72f8a0516721e2428b841d01a612c4472809708ad06ee0dd828d1cde00ac0dd80b7069e051413a8313072e07662d887af0eea214c0ec40ab8042032c05541b5943a00ac29b8275028a0d3c1cb87af0f2a1e240458a8b0bea06d20ecca7f139a14cc3958ba48377022c015849d053d06d605a824d030106b629b80ba828b022c38d8a8a8117290c0458a60824b41cc15d812481170a6c50e831301162cac0d682750b620a541a987cf0f5e1e2401581a9028a07f418e82bf012e17c439e8a7e835b1894045ca4301162982092c6eb0431022e391812506260a6c0458b4900560a6c58e8e52824b0a6c33d85f1028a06b450e408b8e16022c86c91828117298404586e7053600ac2f8870b052a06ec5188125031227540da8b09016a39aa0ddc08b0dce17c4385829500560a6c0a28125130a06d47c98b090d7e137c313862d0a0639ac4918761016213947b741b5954a06fc319867f0bbe17640e584351d3e17942539242824b301c0fe81a906e20a6c1a9802b163a294c1518bb520f9022e015829b0116460c3bf83131f26269c55386730cde06a458e81f681172984385802b053605140da8b1d024a06ec7c9867303b22b8c04541bb852a0a6c55281bf0c6619fc74e85d900364422092c1a900560a6c09241b58e16))) (q (q (ReplayFast.packedGroup 6 0xae451381a10a6613344bf810f086626741ed81bb111e094a0d0c54b086a02fc069834d08aa289c0fe835b002e0ae428f81a102022f0c34b885710b61f9c3a582c1012e2b1c0d4808b093217c447f4455869a270a219c13715b10d360c6834d138e005c4df89bb086626f421ec1fd04f22542219c0d3017d0e162a484710d161d721a6c34d070a06ea1a6c34d083f430c33f43858a9610d400b80bf06e6034c4de827905720c4c2d884df13910d3605f80c102f60d3410f849d070a26f21a6c54b086a05ec14380bf0182034c4de81fd069a27441c2c5490a9610d40fe8371050e005c15c876110a217d43c7895f205e0f6c30c875c817f137c05f437b8a3625c2152c3130ea5035635280d4817f02fc15280170a9610d415c8e291386346c0d040bf854a44a400b854b086a0ae40c681a106f602fc1c289bd04f20dc43df4385870a0a5431a892c817f005c15c854b086a0d54714818d043e02fc4de827903fa0c4c0d485ad0f5e1ec43c487d9063a08642198550817f087c14a881d0142154414a81bb06e6087c4008f630dfa186484480bf07022c6a1bdc017054a38a4894817b08e20dec2a8853b09ae043a1bdc18d1006214c43042a586f60a945b0817a854b152c152843486f70dec00b82b91386068408084d71132043a1bdc0170a9610d415c81bb03420dcc18982830b610b064e18d1503410ae651c818d137d083e0fe8171057104ae07c876c819f0b0427b40178a3a005c046854b019e26dc019812b12ce25dc4b9924f0a760adc066829509d611b412c80d30c6e1c1c3f980ac8257005c0678033136e259c4bd897712e611c484940cf802e02342ff4017802e0da4095869b002e41ec3dc808d09ca135c12c80cf041e29e40fd8a74841f025c2368f5b0bf610f442d40cfa3a6033a095c20f0256005c7ba84fd09f20c8c3dc808d056e139426b82592442264c2a8846d14b6217c53d8a4d14ea3ddc2538482841f005c19187b9177e28845088a19142e14f427284d704b2286c48a88f28257005c19187b9011a139426b82592442033c4c9855108da24d2067ca13142e25c450f4017802e0adc067801f09560dec33f84e5011a0adc067801f0a76152c4d18434802f023415b80cf003e14ec24181bb09ca09640b2817b0256137c154801700f6427c0b59173065a172c893401784b2005c20f820f0eae113a20fc2a90daa176436d838f065a35bc2c7412b811a0adc067801f0a7606ec27282590956152c21a83db04a61ab4431886510d2129442987470fb2154426f81a108fe2f3c47c84af02561a4c1f683f3092a03e40b782db01021d5c3b481b70d963c9a067c0cf070a43dc1bd43db949206344e0437b8a96023421a817b054b135c272810f04b207ee29d862c837707ec53241a19392063452e40cf811a087c2a5843509ae13940878259054a0aa41c08f9b134618b404a817b0eb20a540d082db019e39cc00881bb166a1da455f42a584b2087c12988690fb2154423983e502f5094e914818d2459087e29e90e903f706344e8417b939e0634531410f8efe297a046c2b7011a3f3406640cb936e032a04cc41f03f5023615b8fcd0906007c255853b011a043c3dc83db0646189404b888709ca269412c89930f1a1d7c2a8408d856e3f3400f848306c2221c71684df011a0aa41bd840504ea26941ae81fd0132273c547893d02f6218c3b88853174a24942f886931ce6253416b80f90b4a46140be417b856e120c1bc82a9003e14ec17186fb0c321a9c20e82fd0b1e2e6468e8629203a15942b7860f08a9026629d80c50f1a214442b88591ec61f9c3c5904311d2274454181a702f611fc86582d6811b137c7168887056e3f3400f853b09060d844d2835d03fa026447189cf151e2a0452a817106f22eb448c847f043e218c43388690c4618843d388530e7e1e445d282a5107e17e4046409983fa0d7429d80c50f1a214442c885b1ec61e3c3c5904311d227444758a57150606ac0b889ab01320dd4129847f07b2187430d87a7054a22da4d2c53b143e28840b2889c927b0d7449e8a7910b217ec4278bea934738a405084ea819f025449180cf0b023564010499d82ea12143c1499b8e4e1d02235c7fd08d5264e40088031ec6214c7ad8a4d14ea2eb453d493d927a29e239ac7351561261e31a87230d0504e63618138924b212489789ba889f113c4928cea889f113c8c38e52889f07b42278e7e8843252407b42058e3a25ba065c0cb12fa44844b640cb92e63d6c4b34095840a032c21080a7012926060698ae492c33aec66a81f91d9d107e00182d683431844350869d097e0d1c09381a1083d23b628f851b12c115f606e8aa88a7315f429c438f8b2a2532066c01f0cfa0e3c066473d8ab605fa1c7c981071e38b44bd438f910e25f4476910310c621a442987d9071e255c39e887f12e51cf64ab873d174a261614b80b70be2065a1c7c88711da14ec7cb851d1fbe25ca066c54b0bce260428e831b177e0da429d896f12e625d438e847f12e225ec066829b12ce031c7ad84eb012e10c442b817f0fce3f2a066c54b0bce14744b7897312e225ec18d8bbf12ea0da41c78967016605fc13e80f902122614236850501d2096406681d6930b0d4c38e85511006129442984951a821bba1c7c3530e3a09e406384eb012e10c41c7846d01d2264c5fb49718e3a) (ReplayFast.packedGroup 6 0x10da0fbc0bf071602841ed83c914c62974513801d0a3e29640fb847301be28e45328549085e43ec1d88a4887b7007405f80a107160d7c05b83450a3e17b45a9848114b204342f8843714c618ac37743c9816e1f1a050c38b09be297400e83c9147205e42728a5b017e2964050826107763b247918eef0dba07d478d43c98202226426b8a5e8717063400e438586ce36ca19dc93508da11c45374191852e183206fca630322289a00ec0bf003a0a6c06f817b805242a2086c60916a612c206fc0bf003a1f4427280bf003a0a6c71680df0a3a274429e810d13ee27d4236817b039a012c2ee844912620f3a130c4df05b905ee00e80bf01be007471689f713ea11b405f829b09be27e42a883bb100a3b2477787cd0801043600e8e2d017e0a6c08680df1c5209644de846d017e09f40bd89bf06263af20bdc4df05ba46a44e4410d8536098206fc4df0f9d007605f801d052e0d8c06f89cf003a02fc1b1829702f6037e01480b302fe043406f81038206087a160c2971f3a0ce459e421f814a20da0bdc2c1043e0adc05f801d052e29a40bd89d11276254a0bdc0bf003a0a5c53484710a36087c0bd89e5094a46aa160c21f056e02fc00e829714d20b0414b851d138e274449d80b70046065c6e28862858302fc00e829706c60e7419d8a69043e05ec4a289d713ca276c28e83590a7a02dc1d4819713b217c40fb86ef13ba21447b18481121a277a10fc9bf017e007414b8a69043e11c40bd867d128a007c29d82c1135a27ca160c0bf003a0a5c0bd801f14d2087c238851b0cfa274430f84d2843f00740bd867d017e0d8c14b89bf138e3d8444380b7066e0ea46d987d3138905ee05f8d330039043e05b8560803b043c05f817b01662ddc7d2836b02fe007451c80f914b6298c52e8471071500760bd80bf01660dac0bf810301f23e945bb86af021e087c00e8a811132135c543401d817e1abc0598b7712ca3e941b5817f020603e410f82c1070a0dc400e4385945a226426b8a2e858329cc44c84d714e9087e05f8a3d147e29142f989d310b2216c3eb87d9014a0b04010825901a222120bdc9c302f618944de828106e2043c714821f07920f6c1a7851b07091896316821e87b7272c28d89bf113e0f6c144830d06de18761a98e60870b0e141ed85f3060e397a1e4c17b021e38a4112c53b06f5087e10f89c2803b00743d7885313a5087e0bd810f1c52087c1bd410f817e1dd408789c283ef11cc5af410f817e189408786650eea05ec4de8371050227243df80bf0eea05ec3128665137e1874384410f816e14cc5a985e91f5225fc0fb83c9044a043a30ec53b137a0a042a4851d0cce1544239861c8ccf0d4c40587b31fde10bc18683da8ccb1894316cee5017d189605f8775138602fc05b85610eea14744e8817b137a008c43188530d1a17c45a987d30c3b13944e24561851a15820ddc5230375115629d84548c37177433942fb86ae0bea286c7230a1910a62918428864f171c19345258a4a44b2115c003045517fe1c191dc8347148c0d145e98a662672191cb770645146628c843a838f071c47645cb81a21b1a2d2c14f127d163e14685e88a1319f455e40cd856e033200fc2b7003d13ae0a7871e8403053c4db4027884e009a052c0a50401071e0a781c6895f1c346de44a58a7a36221dec9bf11e226f20fbc97f1245031620e8533133a25fc0fb40bf89be031405f8a1885730ae483740bf877a38b405f43bd818a287c1de80bf1f2e285c1b28017141e1f148378a21141a14f44cb43bd818a005c50789bb0202226426b8a1a871723645af42e38d2e17ec0d48910859707f44a842b986620ae2062c4d701890ae60698d28832314f40b28258818b02fc716838b018a0ae405f87c502f2146c1c4814f244241d47ad869910a22a3c54388e3150228cc7b1847f03220de437d82e305961dec35486ab0c420ef4454438b802e0ae4520853b0d32291215cc0bf1c5a02fc15c8f97002e28f45398a750a760e2c5af434d8522419a15cc0bf1c5a031209dc6bf2072142417e813b1095031628e801709ca0ae41aa8259018a215c3f3834d09de14ec4e58a7d0cce2d5a1a6c34d0c5a2a1c5408499820222621a6c62d139d0ae65208a4503f628ea05fc2b9142602fc26682b9069a297205fc0bf0572139421b848384b2115623684ea886f14ec52f434d817e3d6c42d87d910b21f5c2fd82c1113902fe15c80bf14b50ae626b82b91436139429d82b9002e283c05f8a1704b211b45af84df14310ae626b82b885971f2c7ad42c188da146c1dd88f309e210da15cc4df017e0b2c53a891d002e02fc16588fb058221643eb91f314ea29f415c84f1086e0eec44e42b9802e02fc16582c110b61f6453a82b914f90b2e1a682cb0a76247427542cb8a7602fc1a88017147a29cc160869716be215c3cb838b0e4606a416590d914990e2e2728934869b137c05f8017069a23ec91084e504b20e2c4a78a72871723cc51e82930d2e0a0c18985b6869b200c42982c19eb6199447b8a3c857323cc44e42538bbe1d9a05fc07f017d06ee34b8bc31ff212620d0ca2d178619f2087d0810716038203fcb3b0662179408191bd016a2db473d814500fe20c2062c017018a1bb443b8697148902fe05f80d3021e11541a6854b086a38a44228a26821f02fc069845502e20d3400b854b086a)) (q (ReplayFast.packedGroup 6 0x1c748618a5f004f1c2c01385fd0321013e4aa8968804f04ec02780270e32211a09dc7190276013c473413b8e1606441bf9079009e065c0b88a33148a0d5c385837f20f229141d28275052e0e8450f832f036204ec52a41b1835207f41ba82a3061241cc373907c832f013c01389ce82d30cbc0b44191809e1e520c1c1a91375013e409804e829727bc07d88b8828b18dc23c80d3243d04ae0d38757219a0862027c04f11e903ee07d80ff13f1013e02780270635013e20f870b15361f4402780f909be009c38e851d1386296c52e8a1301360d7c23f817d0ee613943f3923b14b1013e013804f1f6604aa027c70b004e137c272871d0a3a14ec255854b1386296c52e8a1314b205c404d847f0bf611b422d84190a9218cc8308dbf05561184196804f165104ae0a5812b158e1c744e18a5b144e2924509817101360a8c1ba85fb0d1d04ae38e8a38804f04ac0138f970f29009e0a2812b004e13ac46b40278256051401383650e16442a013c9b9004e1c4a0a2c12b0e1605144848f9706ca41145dd8827058224e419b851d10e245d438c870f14aa2bd455d82a306120d5417141458f8a04ac3ca4103805202cc1b586af01c2040c0bf412b9c5a23d420f8145087204ac10241458e3a1474272854f0a761c2c21c8a5914b612ac2a4863320c21f442868dbf169e0cb450983e90606060c2fd800d01a229741e680e108ce11fc1dd8097083230dc1cd412b804e250a090c29508f2034c31b8465103a1ff2065c0cb0216046e019818f031614740468f97049e28e2046c01d0a96493c4df808d0199045e2ff83bc8217032c28982b7006612ac0c78117016a3e5c2f28b3b0eea0cc452e8a130236042c2ff81a9028a25fc0054117803a23ba067ce2d249d032e00e80cb019e1474050808d12d5033e019801d0a96179c4b540cb9c5a00cc00f8b3b0662179407c82b70956007444c89750236042c06585ff003a00cc3ba896716760cc405a81a901a2002c0a240cb816a39ec090408d85160232019c201003a032c13a8033052e0a44050897312d20b2c4b34033819e0074019820112e625dc4b7822512f5033e00e820101960a54050829b032d032e00e80330402045c28c80cf02560d944b989770a76032c0c88d3112f611c42a888011ec6118c4b68bad0e4e25f2065c01d040200cc4bb853b12ea25cc05080cb12f611c45af40cb803a0804019897706ca10e46dd83af019504ae00e8201006625cc4bb89570a7604ac0d8897a825700741008033022e25dc067820d12ae25d424c80a0819f007410081170066152c4b98977249e25bc29d80cf0256064600e8201032225ac27a8016832300741008033056e034c073850512ce26d43dd412b86f625ea067c01d040225cc019897712de25d44b480a108fe04ac4b381fd04f2033a095c0b306d604ac0bf41178322071c08b8be506ca2154393801d040200cc0fb41178322071c525801d022e071c1008957006625dc4bd897312fa0d7c2f9880f10a221647b1878b175a25b44a2840512ce25ac04d88e4838f045c00e82010a9625cc4bd924f12de11c45f289670bee0a1c3098ed48323045c00e8033040202844b9897712f625a429d8191235621643c581c706b2237c4ab888d12f9071e1ab88df12fa1c9c6b189ab12cd064600e820112d2045c4bd89730142152c927896f17ca0dc41a780d512ce17dc3098c0b024a13da08bc191038e045c106c37d124e24ca0e3c191003a00cc100854b038e18d4927897312ee2f944b38455183e09620e3c01d0402152c927896f12e625f45f28bbf0a360dcc4b3896b06aa17ec141886a8323064489a801f003a08040508be5032f25bc4b98967087a25a20c8c197032200741008033038e0d940fbc9771efa032a0e3c191003a0804050895712e6259c4b4897d1256083a0cbc191003a08040cb854d12e6259c26e8482832f064400e8201014225bc4b9896712d225f4495827903fa031c27b8b89180208320c8c4dd040200740c88bdd04b1064600e8be5038e00cc100801f053209444be92210b1247d2050c0cd12d5007e18d801d817e028414b8363073a0ce40cb80b7048217c40c88a691c5a41bc00e801f14de29c4514853d246e2f4a00fc0bf01420a5c1b1839d0672065c05b82410be208ec5348e2d20de251400e8ba510a23d8c0fb847301d22a3c52a8081175a007c70e41f7803a02fc050829706c60e7419c8197016e09042f8906f174a216c3ec823b0a3e244c0088e1d003e14ec2a841a18a660a5c1b1839d066e0e1419c80b70476244c20e80110f91065e272801d017e028414b8a691c5a096419d84df032e13c429e8763151e0e7c53d4197817e028414b836314d238b483784df06760e9400e8197151e2a0c1d88a7a832f02fc1b1839d06da0cdc28f84d70db2154440088031ec6214c06f86fd034203e430f82d9150e2a0424c8a4481bf214c3b8835f174a05f42f88097032d028626b838b09be02fc06f80a10536298c146801d086e06c452d81f708e6139452c41f794ba02fc2a48a2716be28e42178a4921f606fc75684e50dba2ccc48d41b18a3e06c206fc0bf01420a6c1c5828d003a147c53284e501bd043e2a480b70a662d4c2f48b830c0625fc11e908d0c7a08d41268341096d028605f81f7021e02821d8c99511e507de05f80a1016e0e2c1d481f709ae) (ReplayFast.packedGroup 6 0x44da240c00f185511ee007897888eb003c54a4473801e28c2238c00f131911b6007872088c7003c560445b801e2b6a22ac00f15f511260078af6887b003c5814437801e2c82214c00f14fd106600789b28803003c57f43db801e2c321e4c00f15990ef60078b268763003c55a43af801e2a121cfc00f140d0e6e0078b128717003c46d437b801e29b21b6c00f14a50d5e0078a42869f003c530434d801e2a2a1a4c00f134d0d060078b068677003c5824331801e2a8218dc00f13310c460078aec85ef003c57742e3801e2b7a168c00f15e50b2e00789a08583003c4b142bb801e2a92155c00f14390a660078aa6851f003c559428b801e27ea13cc00f141509be00789ec84cb003c5024251801e11ea118c00f08e908960078aca8433003c4f04217801e2b22107c00f163108360078a8c8413003c56a4205801e2ae2100c1ff23723e220fdc21702f901266b08049114d071e24a8db5092506ee3868a62836b1ab41888dec832f003c21d8149032d06b637186e50049065e0df83111b9204bc52f40ed865a03b20c7c06707d1062e26f869e830714c45f4411b816e03a208bc00f14c2035600784e31486062c271811b022e03540c68ee50305063600789cc8307003c61582f7001e21e450e40d5801e138c0c58c2b0236045c06a818313e2278418382810319060e007852b185628c45298281060e060a0c5c00f09c6290c007811b022e138c5fe8e6f01aa062c4f0828106260636007871b06a60e5c2d887af140a214c08789d31405062e295800f17fa28c41408e6f0626060e007871b06a616c472f8a7f0be6043c2b540d5801e27340078e6f0e360d4c8e28645086a0354518411b801e138c521800f09c6045c015811a82cb003c5428a8d220628c208dc00f0c8a1cdc4698a8c822f003c2718a8b001e138c521800f09c6273408b84df001e138c08d8a7f1a361f4421a411b89c6107c2b54117801e138c521800f09c62a2c00784e3151a003c2718b2b09be1c44271800f02420c4c53f8a3104fa16c2085c00f14ed03ce2ea86e881e33f1484640d581aa049443c40cd816e1642065c00f22b5031600791688153003c56f8b0d08522bda050c00f154216c4559408d801e2a9c0d48ade809f003c118403386d62244054823a804f1ae45984023801e0d645528ab315721a5c29191210dd9007e38d8711151d007600781a91549005e3ff800f801e06340c7801d12ae009c0198b3b066a179400b801d001e063c0e34017804e00cc00e800f031e0e242a580cb12f6493c12785e50eea25ac07c818312cd003e00e804f02f2003c00b80270066032c0cb8250802f00740278179002e094400f800f004e042c0194017809e05e400e8847004e008c137818b001e007c00b896b093203ca011c00f1a66007a007c01f003a013c0c5817901420334013803312d2003c423873107060a742ff88f104dd003e00e804f02f20234128818b12d2003c05080270046218c4298bc3099625d2046c04f031600744b4800f02f20284013851f019612644238975011a0312007c01d009e062c007897c811b14ec0138164809f0074027801f011a045c0788017804e34cc00b4117811a0a3c04689571a6609bc14889cf0bea09bc15b8317050a462c91a408d8a3a009c046835912ae003c27580cd004e255408d829d07061cc408b826e8237003c4e8853d0a3a009c4e78bd310c6214c37789851175007e00f804f809e046c013803316760cb419890c5004e00cc3ba8a13049e28e42f280f916760cd405a81b5035a297a0daca63004e00cc44c81fb14ba17b412c411b809e00740668027036a046c4c841b5804e00cc3ba82010196179407c8537016a05cc0da86eb14bd06d60138033036a06ea100ca270402003c8748a6314261fb48214201801e299200ec027003905de06985450b96107450080e482170a44069834d1302172c8f340bf890205d41a4897f02ed02ee3918740801f02ec00780270a9600742f380328177009c00e80bb017e063c4b540bf8176003c51c40bb8176003c00fc027003d02ee013803316760cb405d818f003a02fc085872304e225da05fc0bb031e009c0198775017e00742f280f90dc225ec0c181c7835a25da0c1c027003a2264079c1fb12ea031626e82588177031426580270066107c06286bd0a8e009c019801d056e02ec29b80b502e606940798fa90efa408c8f440bb818a009c01985370dc202ea062c027006602d40c18549021e107c0624183804e00cc00785e501f2297c44c8a5c81e73ea40798782817f009c05f896681e3060c4b5400f9496009c007814f0b4a03347cb80f10307062c4df40f1804e003c2d28f9701e224dc2bd40f1801e009c289818b095616947cb814f019a0dfc39389c90a9217a408790d923ba060c3828b5b12fe1b54005849e801f3d5c00740918e4e417a007c727001d013e0138200801f009c05f8017226a0dfc370854920be436413286190c721a9c027817306ca003c1a580f10efa00ca027c027017e005c4b5826f108e071c14282bb009d003e1b28091041248cc007817e84033e5c01941f780c6051a0e3c95912ba256c0c0c79f0612224a09dd03711820602013c13b004e239a0d8c35503520c5c168413b9c5a04ea013c13b126e009c7168566827704ec3ca419781a6282209dc13b11e9064659d924e8277)))) (q (q (q (ReplayFast.packedGroup 6 0xaa41b3823d1c6e088c14684d9027e01ac057822d08ee0b5c8bc8fdd0db20c04125903a827f04241548fc3047a138412c84d909a2088c71b8367051a1b4c36786d5033e1b0481d88cf00b20b6416b917704061404157843b22f23f7411782f5027e01dc1f481e10b461b9c0ac8cb080d708f427082590212136426882231c6e0a340358b99060215e48248fdd07a2229c1e6843b00ee2abc0af8c9519320fe464d406b847a138412c810909b213441b38e37044601ac180857920923f7445383cd1ce62cfc21d86db02be16fa035c23d09c2096426c8223052e38dc2a0829b051a09d40358fbd1096092c31784650aae10ec16e80db0e1608e412a85d5049908f611182970056065e070924e8213088c14b8197249e065c01580e1a24a0d9c059817f0212087c0704197851a38dc11e822308760a6c13a819704aa062438d89ce855f036c2f187a50fe5065e14b828d044608f487d84d11492065c513424d849a27f2130c25908de095e4e7824d8312298a122c15902c632b211ec28d21f602dc11e8541119e3eac2c8870b0b3a08bc12286dd196a10444588ff6847b1dd411e40e1849a038212ac43b03120c641a989c7137a21cc4e7424d86ce02944ff817f0ab6019c2f1424b9732212c80e423d84460a5c92741bd837a06fc2c5836c8473121c11c83fb07da33ea11cccf107ea3c4a115cf591eaa195c7a6413f889e1a443ab8b99027d089e27e87808447138c001421da16a093c21d41d985120a1414c41c78dae44720d7c5f506ba0dbc143830f1cbd0686386851283270a44239417b86b6400c10e4175a4621da40f04161883a150440383c508cd04de2b2850e8237069c0e341158a5e20a207bc5f50be62a4a079ce0f1dfa05546d640eb81d635d46f48161195903ae0758d9d02a6339a075c15b02aa327206ac7350bea17ec59240a98be617d450b4093929629e2026c12f14a900a623182cd0a11004e17c816302be3272001c11b09ae01340bd811706ce0134014811b014a039c07480d301a202bc01b8759002625240b782d905aa04dc001822706960e1c2a485870d9e14f4380404d89ca00ac146829b02360134049870b074e3ecc2a4826109be2d6c1a6871b042e11241a083db067606fc23783bb1d45024e0158b77053609d408d804d069a0dec2b5846f0baa31042f98669105a214c346887f051500a60c980a5120e03ac040802900f6021c26b811b009a024c0ec82af026e10cc39b83a7079a02a408b84bb05c2053c1b3856d05b217bc28c86db0d9e377c7658ee106023bac8278b991da102a603d80870056036c8f08f9f202a0322049c193014a241c0ba8081005201ec043811b009a024c13a802b051a036c1b3856d12923f0c16a82d904561a4c62083870a9214f412b823d0e021c2c12c856b069a11bc2f980f28127064c01480a5120e01ec04384d7023606840ff8ee501a6024c1d38337035e05ac8f080f701aa134c07c8115015106be06985030a16122c0d7856507d23e7a0d7c0d3165e112c23541a183260204014807b010e135c08d80a5022e146460883670ada252416c816b0d9e02141b64193814a0204014807b010e135c08d829b022e0d9c2b6894905b214ec44d85871209046e26b829706c60e741bf817b20de0134716818d069a11cc1d7820d0326042a089c217037e1122086c64b0cb2195432f8f4e820f06341a6887f021502e618482fa809b02940d7811b00f6020448381a10566013405c909f2159013620e80a50236241c0d0848b0dc602dc0268345035e043408981070a2a01ec2bb857100fe0fa480e811706c6243c1ce4107920e122c03d82b30ad2020427c8fa9212e041c12541a1835e013405b81a10c1639ac11141a1823602040d78113016e01fc2b282391f52425c26681a1022d08ee1978c848473029420e811b010213ec11c80b7009a044c2b281b900fe045c1b1855d047508e61f184c50b8a445a08dc04d0235088e05b8345049a182c05b854d08a506be026860c8227013405b80e9014a02dc026841d010e020448383a9035e399c08941af814a02dc02680e501a202044a483848227114427d816b23c1013605b80a5005601340898105120e087c070404d805601340d78367052e0a3405b80a5044611740708239206a01ec04085070a92095222ec02b009a06bc1b380d101b605bc22e822f21ae44ca22ec547005506be1b380b705520b5411781af1cda178c06d91ed043d090e007810f86a6397a026c04d045e152a026c02b06ce02dc052845d01c2043c068804d0eb2090a22ec08700f602042b6824392920b52087c29b0fc202dc146829708be2e640158367014a0384068845d0eb2127c087875d09ca44cc11180110485127e1d38737093d117e01580b7014a117c070808700f6241c3aa90148a97152c05b80a516a6114c735903501c2039448384070eaa00aa2a5c54b075302dc2298b53075215363ab86f68a970344052802b0eb2151e5a980b717da1394599453d86ce3e8411a853b855a1d12299c07b1f8d147e35a869d188a0ab436f832d071d104e209803f212d147619c919701d9003e0078e6e8a37003c8d64519801e2c5a015c00f005513d600787aa8877003c21d44f1801e1612020c00f008113ae007916689a7003c8c144b7801e2caa258c00f238912960078ab68933003c86e4483801e) (ReplayFast.packedGroup 6 0x26ea094c12909be10a2094c129057a10a2094c02b110e064c015836102520d34065806b090610a45df86a309be12c41e281a705ae0a841fb8205046a09e21fbc2ab142a06321e2c18d042a20ca160c535058104a60158129177e10a2094c29d0852137c92740cb8e160eec065806b00560f140948c0d20c236fc19b832d0ab104a633c85dd0bb204a401241bd837a11ca15ec02b177e493a0dfc1bf0579032e06583bb07eb0a741a743f381fa05ea1f8c3bd0e220f6a1f7c0cb069d0fb638d8a8086730f04086431186720cb418843eb87d61bfa12cc5d504b10f9e1fe825887bf0fdc12c43dd87ea09621e6c3f104b10f261f78258874f0ffc12c41b5825e06d21c2c385074d00061f98000878b1c8c28f41af8e3606ba07dc0fb13dd0a362a2828c85d3194c17441e186d21cf208ec11d03c106563358194860f01ac2b942ef8b2e104a092c35d02490b760a8815f1bc90a6e00c9188811b1344046426588f606240c6422385ba0c1a050c29b06910236860808d000602820f2c5230a560992050c0a1001e088c1ab847b08e60c5417786c9069a0eec14085b103c90bbe1b6847b04460d5c86183bb059a07962658428811b135c04640a1926e0d3a046c937078a1b2428c8223005602841a4808d04aa0792050c22306ae088c1e286c9077624dc239800f0a320d3418982ef099602821e2c223126e134c01590c3069a0eec28c81e5034e007404683c5099600a21e2cc75037e39540e58c1120c63b0c09b864709410bf6141827d08e909c61a689d3077612944568436846b0d7c46a8f7e844743041388723126e052c17e83c50d6e08d413884d709a21c8c49b83c90446395404f43c9869a167c111851909323af476086571d7d0f1617e84d709a209c4391834d126e24840a585190932451a17ec6dd04e31adc35e887504e20cdc19682350b2a30e2021c1351f6e0bf41978042877701041a642138e4e084a1d4c7e90875024e054809284c723442d5410d821a19641d48262842b085447443a98cb2193c32b8ee28033004400c8088874f3c1c77e86551d7d0e161d383851d790e9e32f86511e010e8e24288891f3d0e4603d900e870b193c761437f83122702163c14909d6376a020c0410e360d3a118c003249d084e3228213002d010638583a50e1600ac1b083a106fe1c341064001846201043ee8001058d03ee0a780fa86f712fc16d407780ee096211cc25504720d22183c2cb060e0c6a0dcc41703710c261dd825885df17d404141b190ae03fc3cb81b083f71e243b881fa857b2d6c6e441ab80a238b41a640a385560d741b282b703560d34051873106da013c8e7830904ee0dd415b81fd005610e45d888f105de08320d5c2ab06ca191413d85f5009e473c0158f9705790146028847303262b72028c2ab00a20db413d8bbf08520d74291824d110e0832028c5110e160aa415581fd04f62efc214864506ca05cc7cb810b094a148c5c48f5b034e215c42c81ab05ae1f9c3c587d701f21a4c3c987b521b6096404b83af07ba061427f901d122e01443ea434b8936207a1a2c6010c4e1a0a19dc8cf08750cd62a1872d13d109be75e8ebb04be3ae212ac319062e0b8a080c25505820c6c080841884ab146c12a826e866712dc155810b06ba0a0c41143119c4a03b20d5c36108ed022e0d586950bf2022a17dc4f106810bce71d86e71c7d0ae61a9835d0531007600e845a853f091c13e81c918e9083e5d6820e84cf1ccc2fe41ad835a0bca0fac1f5066103d614883a50da603d2131cedb0c923b720d9c1b3206e00f407440f5852203d415c41478e161b7a07ac29101ea0e9209ec13d0c76051a0fac5f5148903d61488263053e0e041c8906f065e0ccc19a836305fa0bfc13381f5012a03d44da80e701ca00e4437804f001503d6072858101ea0be6297841d07bd07d6399829120de0d8c3ad8731094a0e441c0832f05fa099c4da86dd03d707ac17c8e3b03ea39e217cc1ef03ce3b6a0f5cec11e0a07ac726429f87023912131c2630269052e035829e81f7052c07d89e685eb3af40af8d92845708ac47e82e98c92193c7a942dd861e0c5422d429b85c60f6c1668448852f0a5c10b8379041d0a5e1b98371041100a6238802907910a3630285a1024d095607e8310849b17d438682e90ddd08961a0822518ea1152062c0c50531092e19684a2847b181c533408386e207f404185ac84730c4c18d422f80d63e32111c7370443152421741e1844220c2084ca5d0312272206dc9c70312296a066d049060101ae11e85410212088c14d828d09a2138406681e1027e01ac0dc80db123e0abc2ab86d3060208b62bc90488373096411c848707461162035c22d07ce0424360828d17320a6c11e81e1027e01ac11184e109a20c042bc81b9011232d2116c28d17320a6c11e81e1027e1384268806b07d2003403381b9196907860668109047a171c0358e3704460a6c146856520520782108d03b084a1fca0f0c4e109a207845cc83e907c20c0406886d31141078626c812309c21504317901d08ca10ec2ab80db0dba096403b8aaf02be2cfa066c109047a171c27084d909a21504111829b051a07842b290290b3a033445183cd203a00342bc85571f8e43520f0c4e109b213441e59097119e00342bc86d306022e64425862e827f13842a086dd0bc2089c108406b8212)) (q (ReplayFast.packedGroup 6 0x2b3c0778a45110e032a077c35d03520c5c07f86970e9a068a065cad7131e2b4439983610a22052456183a1036a0cdc36780c78d962532061c00706c201ac39983a1066e018e36d838e806700ec077806302ce00cc08f40a989b21384733409180ae030c11b8798811707240c591c6810714fc1d740518852022c5408051147e024450c835501522a0c0418a5d0bea1c340658a4f06ee0a1406387330bfa28b430f887a8197022c54080a915061c340488a190bea020c52e8051147e0d5407a8a2d06f2187c13d86310cc6031e0458a810852138412c4083812228640458a81050e02a4541871506e6014451f8355085217d40418a2d018e0e5c08787ad09d2149c2a080d31ec603c453940c780a20c4c51f40838bea0a1c38a837303fa020c15f812510c613cc5e940a9885202a43b58a2c815310a4270808d0e4a02a430c86710d760842054c08b150202a452e84290e4a150c27089e914e6242c1d640a98852171c5278725012228640288a3f088216e42fe86190d4e0604516409993d2184a028c0510152297404c808b1502024450c828508520fb42fa80c714e63d6c1928097013639d44e440c7818e28b424e8050818f022c0548a5d07da014404c809114322a041b884f710f229cc12789c88153221c028c0a9139210a40288a5d1506024450c808b150228541338a2c815310a40288a5d1506022c540809114320a147cb883d0a6202b453980970bee0d743868f5b10b21e2c3a490bf09da28b4148870680a32a0c0458a810122286414284290e2a01444e48531049e08741b4818514e60c6404b85f7064a274a048c4291c6e2724048805114b90266214830d0b8e293a048c06b1ee210a2045c4291cee10a4271872f12ea0b3c084405180a206244ba405189c610a2015c90b095d001e01580910132014415480070252123c065806b04ea022c14a8f9b0c2204e41a684a504e2139442c825907d21d2433186190765022e015809101320c8c04580510712001c05485fb0ad502a602880910056026419181290a46022c1c48007019609d434688570ad61f9c26b84e5061202a410c839f03fa11fc08d8b888153026c0638472813304a4291805101160d441c4802b01220aa4003848f019601ac13a843b01520d34252861304e2001442b88590fce1e2c0c48099048614d40af810b08e60da447481a705ae1a4c350869d092e130c27788df04190266015809100a2022c1a88389055209d41c08099058102a6003843b00a20244065802b00d60c9c18c8332811701ac155405180d60aac035800707ea12941a6802b012204a4065852306ba1bbc42c878b00a20c8c054808b1fa902a6015809100a20c8c035800707ea129406581290a460d74377885b0e9621643c5861304ea064c10b82fb051605f410d80f9034e081c1bd405180d6001c1fa84a5019604a4291835d0dde21643c58613000a00ac04882a904ea01440c98217249e0e0404cc36920ca12fc04c405180d6001c1fa84a5019604a4291835d0dde21643c5834d00563f54028808b81160bea028c3f5069a00ac0358051069d0246048834f09ea01ac0948523000e032c13a80a9069a0a5405dc10b055613dc23940a9815212040874091800e032c015806b03260a74045c34d00a2041c085818d0556251c42c400781220d3414e800704f2493a003c091069a0a5423980cb025201ac048834d053a0ae405d816f08fe04ac1b8802b0f72148c21382b704ea06340b88435071607f420f808b041a14fc25381111ec60f643d486fd000e1bea088c0f900d602441a6829d057204a4291876f0fc605f404b8110800f188c31086a9116e158c003819c82df135c1d7412b81220fd41a64111825211fc01580f901220d3429184950772114c33783f6817702441a6829d04ea01ac0948523057a07f415c808b04ea01ac01580cb0252123c2918091069a0a5414e82b9057a083c1b680bb052e135c3dc84b103fa109c15b838b031a08341d7853f08fe13940fd88630dfa1bec31186210d52158c088812b07b21ea40ce8007083504ae015806b01220d3414e82b90252123c06582750f0e21445d288490be21a4c15082db02de18a4095420f857a07f40358091069a0a7409480cb005609d418e8091069a0a7401587b905160b8403582b9052a04a4291848f019609d427281fb10c60cfc02b8375078a15f410743c58cf248f4229420f8d22135c391820f07350dd65cc8c7907f10cfe14a802b09ca04a4247833f05b61a7430d83751ede0f145cc83f9982206e21e2c0cb196a20e433d82a086eb00340408928863b0dd415c8523061a043c2db85ad0be21a4c3d782db0f12069c02b9185063907ee3c4885310921a4c16d81fb012e04aa15ec02b0f7201ac048834d053a10d2048c06b012217d415542a18252123c015806b01ba2aa4043808108a63dbc16d409180d60aac15e82a1048e00ac048848306ea0db44cd834e81230a8406581290a4601ac13c82350dde40f4150861904f201ac11a80cb0252148c37783c5012240f430f820c87ef107422885830fe601b44c143c5848e19140a542bd8542091c322838902950a8613a806b019609e40c98473069e06341558f7f031211ec42c87490bea00ac150887909ea0aa43088f9b09ca0964331861901a62c7a150c34f09022ff425b4279849e00aa11ac35f06ba) (ReplayFast.packedGroup 6 0x26415485c706a6007c06c89cf13a214fc07c89c702960dcc048800704ea0e0418c83970f5a3d8c2a0825b118d03e60ae809081b301ac0038275049e2efc0c183691cea024c02880f9012e11fc291868d10ae21643f3878b092e125434982d7034e086c4808a16813312ac048814f029201ac0038275013214c41278bbf1cea024c309805101ba148c4618903003e0914087409986a612ac0a78149139e270438d830f025e1e746f7872513a101c606c807103120242038c4ab002601ac003827514c6284c2fa809914ca06ec29f8f7f10a221647b18749208648a451382a909c201c4276825914b623143314099802612ac048814f000e1c942e380a9029212cc02880fd0132138402880070a86004c531806b142617d44f4861314b635841848df682c30f347004099800e1c942a1801314c601ac50985f5013235d206cc0a900a202440c480cb8122004c0358a631426473451c40a989b2001a048c00709c6041c00380cb119e032c0c580070a5e01ac0488fab1706164426884e1015220bc09b800d07d218ba048c0cb0316107400386f300d6036406e8bc70326058412e80910679064e00385410196036481a80dd0a5e20a420184d109b21b743fe87571969062e20e80070a82233c33d86750b22036423341859bea380c1e68caa8303060412f83dd19ed060668087df1e31005600a8f331a0e0f3478f407187021ff4038902c82f33cf43ef8d0a82df20641f38d0482cf3bfc67387df1de5032e0658006802b005478b83dd19e900563ef801482bb01ac4dd82350a4e001c13a89d3035e1c6c42e837f0f660c641cb83730b8e274209fc7c10b9e03a209dc6c31f6d04e617e821704ee0a62099c13317fa0882099c133011a045a099c6f30a6a041a098c613094a3b9a095c24703264042094cefd1dde0f2477c40df8446017c1a440a3814606ac1ab404182f2053c27584cb031a05440ac814f249e1914080836106da0d7c29584eb011a0834837847301be010441940df84f60932020c08d041a0d8483784730c3e001c1b683770a56010406f88630df21734175827f1d0d03fe0808357069a493c1dd80ff041a0bc405f83ae82030eec080835700a20eec166836c8203040416584190cee0c6a092cecb1da20f3466e41239a120f3479a411f875211ea08dc52f09b203ba088c8d104c62622084c1ff0702073c0ef410792fa03de07b847a81ff001c10940f7887614bc46140f183fa09ec45e40ef9f522e0c7fb80e881ab12ec45a4079865a423a03ac2850352000202fc22308920c2c1714035855a1a741c7402f874a071c7b0401599fe097c683400b8f0a01d2000c02f000238d42058cb7002a01e471c400181aa38cc004801507aa06e4077800b0002035c6954001802a38e4218805f006a11f4000405f802a38e409987b71fd216bc0178e1f00be0faa077c4d5005d035601780151c72104465b807983f238c2017c0151c7200bc03c8e33001220341d38e350b4e32da03cc02f09ae005471c83c91c6a38c43fe82a680eb1ff4180405589ae228a017c0151c7200bc65b83a7001100be00a8e39001220644068e33026238d200ac0d51c6a005465b8415005e002412f8e3305de00fc26d84c71ea2002a017c015196e105406a8e350012097c719904d1c7e1e8c6bd82ef005e38c416d82c509be0c6a017c015196e105406a8e351c62002412f8e330f4632ec6bd81551b6d005600480d51c6a0f742078e33005e015403a80e7002a03bc03c87390e9d03be2da85bb1c7a00d470f40d5881203540778cb701e200243ef8e330b2e134426c87e5001a425a078c4090b821b6c5b986dd05e6390a077c0d509a20ad206ac3d11b6e170436e86d50db6390c7188e411c7e0eec173868901aa38f433582f281ab01041dd85b30dea36fc358843d10820c044368073173211b485184690632124200accb701ce03a40ae81571af600546db40c7852601ac003827501aa031c54e83130b62136455540d58526001c2988645002601ac0a580c70276035418c80ca81ab001c13a87f9021e1ebc291878909a2136457381a911ca034c00590ba8197138c21d40c7800e09d45df821d0632043c29180508187026c1f94013818601ac009829d000e287c0fe873309b2138c13a82cf119e40ec21d851714f22a044e78093109e0fca009c0070e66233c06180cb018e187c14e806b000e13843998d51059e40ec26884e3055e10ec00983610a2247fc1d08149066e262c03181b9202a26c2009c43b0246184c009882500ee0c5c671865b19d5032e14e806b0c26001c27087330b72023443e84d9110e40ec15784e308760b7c0918aeb01d6196c29c40c7853a01ac30980d5018e001c2708733052240ec26884e3055e10ec12c80771a163444814813e818f001c27087330c3240ec450901d09a220ac17491c90455030e00384d1052228bc00384e3000e1ccc19d80070522030c06384d91459031e065829100d6001c511858d034203bc07b83351531030e0038733052201ac1b08511110e030c1d08337018e1a4c3518a2d000e221c399851101960a4403580f115322a4438687f0818f031c36f40f1800e1ccc11380cb0bea0d7423f852306c20e8419b84e1052201ac37888570fce149486d849301f20c240c182d50122276a065c007053a0a440358a9709a2138c26c8ad1131e))) (q (q (ReplayFast.packedGroup 6 0x31426b8121018b11e40e285f1018a03840ce83530226115c0f48127021e1a34293810a822703d40708353033a03142f88123027a1a34089810e827b148c0f288ab051d048e0708353033a031423c81c3038a0e042f8820b021e1a347f68f5b0a461a4c21b8233024e0ac409e8b58821f21743d9810f063211ea070c0f5069d031623c81c50702001c38580c5035e1acc2ee83472189031619480f50e16048c0628479038a17c4003815720ae0a9407086b30702060c862412381ea044e455924e821f0e5c07cc283055503861a4829905c60f6c4528697036102f635c91b0815b1cc49274081849e042a01fc34902460e6a018c0ad249d00a601f8029010200c424c80e109aa02f401f83e521f600a404080310932001c36e8ebd1d7e027c40c80571d71038600384eb0292374a05ec3ef007e00a40408031093202860038ec6805300a401fc73707760d340188499000e3b1c144834e805300c4927802901f200c405e843b014201dc05983e521f61264003803f065633140878112807f00c40508019007e087c282403f805203e401880bd01420f9487d8499000e003401f8bb702e900a6018802907ca1264003834f1d8e09f423940a18166001c074802907ca0e1c05281d7000e05cc1f290fb014e177c2d482b30452027a014c031017a02cc1f2849902ba001c385819b030e1c5c070834f014200a4293829f08a9066e059800701d20dac059803100321414891821e820b001c2758af8814f001c11e40858a4e0d341dd861c81030f9409c40718ff600340e840318006001c018834d07761cdc0388087018e09647638ee109a6205c42681aa80e300c439b83bb0006001c03880c7214a337476c8ed109ca0f72038c0310e6e0eec00381dc806300c4001800707ca04e487d8081000201c40f6888081030f9487d80030062001c2728081199617fc02b80070bba1b7436a86db184e0c7c62d84fb1f51020602b8139000e066c459822519961f7c2188c2718f900c626b8003000e0f9409c90fb0062020440b91ef0195020603d8087000e027c0b687f70ff60412018c00309ae029c1f290fb027201ec0438081000e4054042809f02da00c4082c3d709a609ba042c0870102001c40b805723de06dc0b580c30d96021415d85fb08a9029e03d80870102135c001807f022e137c0dd889b020a2aa402b91ef02da05ac0538581103e1082082c2db18ce0414465875883770f9487d8007037615942ec8815013d06ee20e83e91ab6407406b8e68836b013c00041af8d721a7435b84570e5506ae003809f02da0f5a0d4d1fd0317001c01f818a834f38748c886868347097c653419d896e0dc41b7847306520db20c9c31506ad0356297903b0e1610742a085cb099e03542c0418187761cdc063813081530604054416382c632920c5c04501d1060e22b89e282eb05d4087834082f7080c0cf813482eb0fc407c8309021e044c74b415d896e0d3a0abc2d10e220b8a091c3db0a260b8a071c0e303720f4c06540df81be1f4400387231b7e41840918f0b066e0cb4366914c81bf055c06f808d000e1c8c272850d07222d3c1f440dfa106037a0a5c39500a20ebc289835681bf055c21c80df0295055e0ab9135249d055e0468e2d022d052e927808d029213ac003872308f618cc2868dbf076a0c0c03b8ca28247001c880405b868a016c482411b833e0c12038ccc300020754668401f803e01c208cc20503520b42087c711053e082207cc4490e2210f2050c0a1005209f414f85b708b61a5c20040dd83b6079c71540d9800e03a2065c681021a0d32063c1d90699030e06180c71e6e097c79e40c790320f2479840c39e4a3c544068f1c8153048c7914091865a3532038cf1d1e620f34682406b9c22055c682401f803e097c1ee8cf2803f3c543ef8cfc802702d408d8007800e136400f80710026297c0548071003e0144291806b15121c44061406b80e2007c0358a1b0122001c3a185c7150e06bc52840c380e2007c04887f5063201ac038801f14360d4413a83970f5e214c2d88f5b1482093c53a40a98122007c03880130137297c0c489ca8133026c04c87df1032339204dceef19c60f9c77e409999be0e9c778407189a2001a024ce0f0fbe37d200fc049003e0a54048806b000e062c06181890e5e1504255814f1376271c4de831909ee1c444e888970292270409781be8093001c04c80130092299429f806b1426007c14a8a2703fa024413a847f0152296c29080c3138605c41ad80fd013605ec038817c8187001c6ae801e8153062c00f40718ede1dcc3d487e7085a1252024c01300d6284c00f8295144e07f400387290e86270c0038543002601ac509809104ea155c4f485170a5a296c02885fb0185007e00f8071012201ac0038049139e26ec4df85f50b1a0262024c01f012201ac13a80cb0092024c05486f306e61c4406c80c70a4e0c6408740d9948a1de453c40a980d6007c02480930196024406c8a450b1a02a206cc09100d61c6c06c8a0f0a2602a6054805081b31c6c0488007015201442918513035e291c2e38a368093001c27085e5016a02a400380491f55032e00380cb01331364028401f80e2004c0358007003e298c50989c30bea14c412780ad0306046473a835d0c26296c06e88c314ca06ec29f85db11be292451381c302e9007e0388013000e) (ReplayFast.packedGroup 6 0xb407a8d1d005e1b7400b402f90421b4404e401b806e00bc01a82390002170c01083bb000e1b540218ec7018e493c1b580b300ae1dd4100801b0e05015e01a8037004200bc11c800707763b1c063924f04d200a2021c0210daa00dc2608736806f00bc01a823900420eec00385190dba3b1a01ac0010b860084003803518f248ac7e38b991a3a175c39b8707008500d601780210096031c01a86d70e6e023401b82a900120da41c740358042012c063802f0002170c1dd8007249e305c7638369093200d415483810b2a06b2025c00708463b9401440438002170c01083bb000e14642f08597024900be01780d3005e47e4000402f8002170c003802f0a66039a017c02d000203d42e1802107760d34003800317fa2074063873703022dcc77385f5015610d2016c001109a308c018402789ea12040c68021069a21e421a40018002001c44140018002009c0168599032e000c000402d805e010c000802d06c6009c01080071a6608bc28e809101ae02dc3218b2d081a1192017c02d000e00ba021c0011eae00b600082310042001c1b580b30eea237200ec021069a001c1d8807505ed002601081330e6d000636e8007001200841dd80011d8d0026010834d04fe00040258027102e001c00e80091c9a164c5b1860f050a17ac8578474803b00841a6801d0cba074c74c401d80420d3413f8007050a074c23a8e9d06fa164c0214001803a00040f38027102e0084016808700ae24bc06e4057804e205c004c021069a1974004402d80420d341428832800300840008593026e178420a80268003009c40b80070002012c01083bb005a075474a86d71d220b0c0fa8361223a0e72016c027102e001c00081d51d1d00760258027102e00840038f9706ca12943098f7d00ae0e9440486d70da2447401680dd00023a3c172801c80af00840258f970c261294013881700ae39340e98e9c80af001c760404b804e205c0038021018e00041dd804b03aa1b7474a404b8042031c36e802107760282021c13716c622fc135403780420eec36e810480670a04042402780420eec00386dd03b900860038e2d0096008401381c101d100c600380e6804f000c02540218096009c0538021006600dc0678021006600dc018804b1c5a1c2c05980430be2015c5f2803e80af012c0108383006600dc71682390e160314239810b04fa149c12140438042012c00388af019500de0258e2d00b500c630c80330e16031471680070096009c0188297004208e41a7820d08e60d4c13e83970f5a3d8c04186fc8067015c02580c50d8600cc3368e27000e0c0409a8143028200dc12080ed019100ce01080c500ae1b0c003804b008601947de80cb232a01741b580b30a3a08ec17f803302fd017626b80ce8087015c36180270096001c1808143028200dc02e81e9019603b4021405d80ae1b0c2ec917e80b7040c08b4027804e00848ca8e2d00ae03142b8922b0ad2012c0bd83070461009e01380c50ae248ac02b86b90042012c00380cb0086166404840279c5a001c02b80c50ae248ac025802100b619b402e802709f627fc118405d8ad202f40bd824a80b7012c00380c5000615c4915805b00ba135404480af007a08fc335809e80bb012c00180c50ae248ac02b86b9056215dc2b48021000e017405785790912147408d405d809603142b8922b00ae0ac42bb85690042001c0d3805d01660c4408d8033087d01760258e2d0461016e02580031c5a015c22b802100c2019c46685e3075608c202bc04b1c5a1f4401440318e46181c02d40219c5a008406f80288043012c00381f300ae0174043807d0062012c1548fc3014a008403183c311361ae431d40638bbe012c1548fc306ce001c0658601033e0c042e8902b0e8a0092018c05d00fa021c71680c51732210c80e803080bb015c025800703e60aa47e18003009608b4044806506021b0435c857480af012c00381f309ae1354044904700ca4282025ce2d018a001c09c80e101be00a402b86b700ba018c5cc80ad009602ec91585c901960a340cc40bb92c2135440683dd19b102b600385d923f248ac07340638552027c09d832d00c5017626b810f2142044c665803d09aa411a02bc0e11c5a031406f8029000e017402b810f0226332c8f7803d0d0e1c2c0668087069e11ec0568319248602ea066cccb0da60332089c2a900c61b541968fb6821f015c5cc810f03721da40068fbc821f206c40a405d81c238b406281390c8a001c000810f03de07b40908b99022633640258ecf2456441c2e48edf0d0a032c0cc842704a21f6c7f4805d1bb21d9436c82da822703140908007022647e407341219c5a031409c80070002043c0ea81ed013e330c089ce2d018a038406f80290bb248ac36d82db0eca2042087c1130dba038471680c50272001c000811302423344087812309ce1b640b682da8247038471680c501be00a409c80070002044c0908cd1021e021c03e924f013e0da4915884308ee15942b780cb0ab6185c30a41219c5a031400381390dba07c475f41139c5a031406f800702720fbc763410f81c238b406f802909be2ecc92740e19c5a031409c8007036606d2064c32f1aae05a2062c10f000e03144c38e2d0052044c2ee863701a603240708027088d044e00380c50ecd043e062800704a60512070c0070d061b5c06540c587ca)) (q (ReplayFast.packedGroup 6 0x15e003805680ff2c3c1848a7880030454000407da00a000203dc2f9000101e6113800080eb225400040738ce20002037c2cf00010196461800080c718bc0004061900e000202fcd51000101762e3800080b7233c0004059978e000202bcf710001013e71b8000809739c400040478aa60002021c4c70001010626d8000807f134400040378a82000201ac72f000100ce3998000805f155c000402d8aaa0002015c5310001009e2978000804b138c0004021804225ea011c02300ce009a011c001002e00947d5802701ae008a014c001002e1504297800701a605dc2214023a02a2f1a009c01300010086000843b000e008c07480d50002047c21d8007004603a405b80e70182233c06989770e1625a401080f712fa187c4be853f0642259a011c023087610442058027800214bc7d480d7100d008e000843b0a5e001c01184c701aa03ba011c43b0046005c012c0010a5e001c2a08025100e035c5bf883b01dd0096000854100ce101c0a6883a8047000421d852f004615047d4841d01ae119c3d29034804710ec000852f01aa3ea2010c645087602dc088401d89b2000200dc5910001005e00084bb0e160162007d03b000100266f98e010792383a001c4e10003006c0008d3300110006239800900360004001814f0042003c7cb8017128a040200bc01700420eec05f400f801e120c004801b06c6005c0008003029e00841dd834d000e08341ab810b06b2203c46f88510f3600740c68f7d06da010408082a306160b4c26482ed049200aa00ec0210002006c1ab80170012000c1dd894109960db416680508037003c00080090006053c010834d249e1dd400d8297069e042c23981930065006e0048003029e493c1b580b302fe27fc27f817317ca003c014858f008e042200bc00f00020024001802107760d3410683af06ae0684178805106da005c4a2834e802f0024001814f17ca0992007c0010012000c0a780210776005c1648133011a0dac0c88be504d200fc007814b0216064c04240178012001c1cc80091dca0234001814f0002017c0a484eb0042001c28c8dd28003000c0a78021000e005c00e85190002006c24c8025011a13ac6e9401b8002006c2eb806f0b15000600d8009004602cc00e8021002e146400083bb069a001c39b8ee10e2e096200dc009004602cc00d81e08047007429a8002803b001c0108f61080a007400b8009004e03b41e081cb0045009e00480071ec20cdc7e18405002e008c0048027000e101405780211ec2007400b8003029e00041a68c11039247ec2e6870709d60f3c12c8184804f001c2028025802e4174011c00300420d340038473133e0db200ec01d001202dc00d8003029e001c92787a1023a1c5c2ad401d801202dc00b800701ca1014060800300420d34003847306da09fc6b3401b814a002200bc12b0096002600b80d3000e0394004801b000e005c05a801d0046404401440238006053c07a924e803b00840118137000e005c069800300020d3400e826d070a1194039825501ea1ef200ec009004202d401380b10046409c2268017012a034c001814f105e00742cd83a309ba0a6c25440238012107400b8003029e0004010834d000e0694103810d0c7e008c0139141078e009422b80ff06d9009e00b8003029e008492780f50201008e00b81a50006053c0039011249d007606980308013005c0008021069a001c309810d0c7e0024069801d002e41bc004401d802e03d40038079220a039a00dc017000200840038641093a184c0654017802e0026004834e802f0aac01083bb069a001c00b818d08e63dfc10a80f110a2025c3c7801b041a0e34047401b910e013a00bc0a308e5002600b800f01f2000c01083bb05560d440c48009031a0db4239830f03fa3fbc00d87ae80130e2400481330556005c00780f9000600841dd847303fa006c3d783190b59006e010834d0bea0d441dd8853057e203c0408356802f00245fe802101f2000c0a78017055600241a680070bea0b1c24e8612802f4304004c3890042031c01083890e6e0eec00381310006053c1c480210e6e493c05a8537000e000401083bb1dc20d340d28fa91db2408c3278ee8800711ec004807f0006005c0008021069a001c2528613018e3b6c12c808719b607e4760401780123e5c21d836520de00847cb8003094a001c7be80168013006c23d801d0012008c001834f000200841dd834d000e031c3628ee104b207e40438cdc804704cc106401d831a135c001800714d203d401083bb069a00bc0b2401b80360074083811f0de600a200ec18d000e00b40138a6900063f3400e8023000200841a680070576116c2af91af00e9008e26f8022805f218c4298f7f0555008e011802e803b0004003801d235e157a011c02107760d348e08022805f00841dd811905a202e41de402380420eec0118330804f00b408b804b004e0d3a016c00300020084003802d0a32045c26f802f006a429460890a71caa038a01ac00100420d340038ccb1d1a021c12c402f837a00a2016c001000e0e94016855f19960d847b0808700f60cdc84f8586805b072c045856506c23d8436c88e0802f00040108007002e072c0e48565026e00340db81ea802f0004010834d000e005a00dc4d708f5005e04f8ccb010e47bc12c8eaf1db6076c78240018002170c01080070036) (q (ReplayFast.packedGroup 6 0xfc012843b000200440048007005a003400780670016427c0ac843b001e05440098d9b10323652009c067202a10ec7808f031dfa193400d8016801f056404c4007800e1b4c007400780e2000c01f80010ffa004c001803f00021ff40088301002a01c400480250876005c0038067202a0ce40c74017809a2a1a00ac035001d004e0038cca8023000c00083d1002d0026004800d800600fc04080008013001400180330006000401f8067202a002c3c280090ffa015c0068de51032379a006c073000600740068011002620646e78e191c2e0b9437a8b0106122bf2008ce131032386a006c0250876000c01a8011001a004e70781e31b99003640c80151c290026001803f00021ff40028de11b9600240f18df4801300fc012843b056a058a000c003000a0004006801900121b6c6fd80250dba017c00f83930876004c59686e71bed004e36a80051bfa1b6c6fd8057000600fc00e86e71bee19ac0398df90dea2c440098045008100660018009000200140068043000e1b7402f801f07261b5436d8057003a008400c825f0cc23824705807f0dce381433580731c0e1bd4588830916150066012800300321b7400e806f229235cc01e80fa8043375c12f8dd4803f37946f1825f1bc100360048001004a10ec02b803f001a0084013809b0dba1b540028003025e007c0c489c100ba0c044e883bf0e2202a2013c021001a009421d8003003a01441848189138d00860228008803f007c2568eed02aa368200fcef502aa369a006c0090dba01bc012843b000a015c001801d001a12cc02889c314b6017423f80fd02e214a41848a65092a14fc3f187eb06be1ea43bb815902fa10ac777400d804a10ec02b803f0135002600280250002000c014843b02b2002402b800d006a004406180158126013c044400d806e06e421d8079005e01f401580d70076020c06d4001800200fc3b280070002009421d800500ae000c00e801500521b743e1800d07ae012c00f80fb106a27ac1ca8d3e803f36646ca825f1b2d00560038001004a10ec0028003002a0bd40af80470f86491a00ac0070002009421d80050006057c023808b0f8600540f38d7e802b097c0f38d8080272b842c68b14801b1b7403c801e8003000400281b90dba01e40ca80388003000c00281b90dba02a436d80150dce0002002c003003a00140098074800b000c00e8007027e009c00780070006007409f802700ca062c73380310352003402b8025006a0084002810d04ad0016814800500c100360348063007e007400188a300a6003482d91fd1cce1b7c39d805480a7018c01f801d0006228c01387fb07d240542b8856500b21fbc096805309760d0c0a34069800600743ab803f080e1ff454f4063807e007400188a30da6016a021c0431be60584654404380860f743ef8df080bf021c70640458dba01ba020c007006e01040dc86db0daa1b7400a80a90dce00042c98bbd170a018c2308b2d0c2a142c62d823c8083053c00e8019229200f400b8047008205446f8404182a201b4004403d800e1b6c36e83d722d6010401e8815055a087c11e84650b7a3f2201cc03708c1005e01c8cbb003a036402290970ad20edc3e0800701ce005c0348ac500f500e601c81b9097a012600387fd199500e60b58039213208b425e80470876057c014403982d6411c01c80271f51011e0468084806700cc02483e7074e37ca021c1a3194900a601481288037019c00d40298052097c40c8efa80830b6416d8367102d00c60c5909680533bc44068eec803f035c03e401b800e0ad480a8684800b034401440018062000400f8005111647f4022801a800b000400f8031000a01046298042808300c4000801f008200141ee8c610087017c02381a901b2062c24d844503a1010601880410dba345a020c04100022d54018801f000a010c3858041004e39ac0174043808a47f41a5807a8083000400f8031003a222a018c001006233f4682880d1a1500c601883a707ba3cda018cf3d07be3cc2000c001008205bc0bc4001800200c4643803f1055000602083b900021f7c1e8806b008501c636e800e8083001403b80710082000420e8037004e20ec25c805480e331a462185970afd010e012843a8083010404780771e4a0f446fb80250876056c0b34041839a01043fe807104e50106047807707c60f8402187510082222c6d881531c29023e03b8cf31a16165c04783cb079e003402187fa811f165c5aa8005003601ec022849b212d01de03b8cf3011e12f4048875101d60102048c08f096a2d54002807a811f2d542e9800501221ff40e6827280ef023c03b83a7000a01046308095096a01ea04ac00500823184048c055093601ea02ac01b00f6011484b85690aca232424640418876010402a408f874e3c72046c08d101a20646d0408d9b56097c6d2408b9b1e097c6c84031818200c2043cdff04be384a042c0851b59020e00484311be201b64068df48077348c693825f1a4900ce6548ca5103232aa008c035000e0f04008803f07d2019c03680e68023020c309804f006600fc01286dd087606e40458011007607dc04480868117020c369801d004a00fc309804f006610ec06d809b00a202241848f211e223bbc256815f1be63f746d1408984c2036a043c0f305ba02166d483c91b45020e0c58fae8103001c15a882b01cd) (ReplayFast.packedGroup 1 0x400186dd00b5000e001803f000a001c02481b8800f00040028003007e008a000c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31504 : (runProg 6 (evenMask 217) (s31504,get4 s31504 0) p31504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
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
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h62 h72 h79 h80 h84 h92 h103 h104 h108 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s31504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),Z5158,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1844 u44 44),(R Z6461 u104 104),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2764,(R Z7362 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z178 72),Z4082,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1210,(R (R Z5294 u15 15) u79 79),Z1210,Z1210⟩,⟨(R u109 Z2110 109),Z6734,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2889 u104 104),Z7558,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z478,Z4356,Z478,Z478⟩,⟨(R Z1410 u92 92),Z5692,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2317 109),Z6855,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3258,(R (R Z7708 u92 92) u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z719 u80 80),Z4955,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),Z6084,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z7206,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3813,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,(R (R Z5221 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u109 Z1906 109),(R Z6500 u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2802,(R Z7490 u92 92),Z2802,Z2802⟩⟩,⟨⟨(R Z270 u8 8),Z4174,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨(R u108 Z2177 108),Z6763,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z2987 124),(R Z7587 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z507,Z4526,Z507,Z507⟩,⟨(R u29 Z1471 29),Z5797,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),(R Z6921 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3289 u60 60),(R Z7746 u104 104),(R Z3289 u60 60),(R Z3289 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4997,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6212,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2556 113),Z7248,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3853,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,(R (R Z5241 u15 15) u79 79),Z1145,Z1145⟩,⟨Z1950,Z6550,Z1950,Z1950⟩,⟨(R u103 Z2833 103),Z7510,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z300,(R (R Z4213 u15 15) u79 79),Z300,Z300⟩,⟨Z1321,Z5527,Z1321,Z1321⟩,⟨Z2232,Z6805,Z2232,Z2232⟩,⟨(R u124 Z3034 124),(R Z7638 u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z554,Z4606,Z554,Z554⟩,⟨(R u93 Z1494 93),(R Z5988 u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6974 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3326,(R Z7806 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z962,(R (R Z5061 u15 15) u79 79),Z962,Z962⟩,⟨Z1736,Z6380,Z1736,Z1736⟩,⟨(R u113 Z2604 113),Z7314,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,(R (R Z5263 u15 15) u79 79),Z1184,Z1184⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6612 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2860,(R Z7531 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R (R Z4236 u15 15) u79 79),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1360,Z5607,Z1360,Z1360⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6830 u92 92),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7677,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z579,Z4912,Z579,Z579⟩,⟨(R u93 Z1527 93),Z6034,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2503 49),(R Z7087 u104 104),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3385⟩,⟨⟨(R u20 Z997 20),Z5110,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u103 Z1798 103),Z6426,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2677 u84 84),(R Z7343 u92 92),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1091,Z5183,Z1091,Z1091⟩,⟨(R u108 Z1852 108),Z6472,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2776,Z7367,Z2776,Z2776⟩⟩,⟨⟨(R Z191 u84 84),Z4106,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1219 20),(R (R Z5302 u15 15) u79 79),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2122 109),Z6747,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z7568,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,Z4426,Z491,Z491⟩,⟨(R u20 Z1415 20),Z5721,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2321 109),(R Z6862 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,(R Z7722 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z789 16),Z4968,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1606,Z6120,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z7214,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,(R (R Z5225 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1925,(R Z6512 u92 92),Z1925,Z1925⟩,⟨(R u103 Z2816 103),Z7495,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z281,(R (R Z4198 u15 15) u79 79),Z281,Z281⟩,⟨(R u93 Z1281 93),Z5464,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R Z6771 u104 104),Z2187,Z2187⟩,⟨Z3011,(R Z7606 u104 104),Z3011,Z3011⟩⟩,⟨⟨Z511,Z4538,Z511,Z511⟩,⟨(R u29 Z1480 29),Z5849,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2338 45),Z6946,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3298,Z7758,Z3298,Z3298⟩⟩,⟨⟨(R u20 Z894 20),Z5008,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6256,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R Z7257 u104 104),Z2575,Z2575⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3857,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1149,(R (R Z5247 u15 15) u79 79),Z1149,Z1149⟩,⟨Z1968,Z6560,Z1968,Z1968⟩,⟨Z2843,(R (R Z7514 u92 92) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R (R Z4218 u15 15) u79 79),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1328,Z5537,Z1328,Z1328⟩,⟨(R u108 Z2270 108),(R Z6810 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3044,(R Z7644 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R Z561 u79 79),Z4680,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1498 93),Z5993,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7011 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3335,(R Z7810 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5066 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1756,Z6394,Z1756,Z1756⟩,⟨(R u113 Z2614 113),(R Z7321 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1195,(R (R Z5270 u15 15) u79 79),Z1195,Z1195⟩,⟨(R (R u103 Z2028 103) u104 104),Z6656,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2866,Z7536,Z2866,Z2866⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),(R (R Z4240 u15 15) u79 79),(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z1375,Z5620,Z1375,Z1375⟩,⟨(R u45 Z2297 45),(R Z6835 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z7684,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4923 u15 15) u79 79),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1532 93),Z6054,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R Z7122 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3427⟩,⟨⟨(R u20 Z1001 20),Z5117,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1815,Z6434,Z1815,Z1815⟩,⟨(R u113 Z2713 113),(R Z7348 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R (R Z5210 u15 15) u79 79),Z1108,Z1108⟩,⟨(R u108 Z1859 108),Z6478,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2783,(R Z7372 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4124 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u72 Z1235 72),Z5419,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2156,Z6752,Z2156,Z2156⟩,⟨Z2942,Z7575,Z2942,Z2942⟩⟩,⟨⟨Z498,Z4451,Z498,Z498⟩,⟨(R u20 Z1421 20),Z5737,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2325 109),Z6874,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 Z3268 62),(R Z7733 u104 104),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u15 15) 16),Z4980,(R u16 (R (R Z798 u8 8) u15 15) 16),(R u16 (R (R Z798 u8 8) u15 15) 16)⟩,⟨Z1624,Z6148,Z1624,Z1624⟩,⟨(R u49 Z2532 49),Z7229,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1136,(R (R Z5230 u15 15) u79 79),Z1136,Z1136⟩,⟨Z1937,Z6533,Z1937,Z1937⟩,⟨Z2820,(R Z7501 u92 92),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4203 u15 15) u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1293 93),Z5480,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2211 u44 44),Z6776,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3021 u60 60),Z7622,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z528,Z4556,Z528,Z528⟩,⟨(R u93 Z1486 93),Z5958,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),Z6950,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3308 124),(R Z7771 u104 104),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z927,Z5025,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6353,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),Z7278,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1169,(R (R Z5252 u15 15) u79 79),Z1169,Z1169⟩,⟨(R Z1972 u104 104),Z6580,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2847,(R Z7520 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4227 u15 15) u79 79),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1333,Z5573,Z1333,Z1333⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6818 u92 92),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3083 124),Z7659,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4708,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1502 29),Z6008,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u44 44),Z7039,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3352,Z7835,Z3352,Z3352⟩⟩,⟨⟨Z988,(R (R Z5072 u15 15) u79 79),Z988,Z988⟩,⟨Z1762,Z6404,Z1762,Z1762⟩,⟨Z2626,Z7331,Z2626,Z2626⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4054 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1199,(R (R Z5276 u15 15) u79 79),Z1199,Z1199⟩,⟨Z2044,Z6668,Z2044,Z2044⟩,⟨Z2871,(R Z7542 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z4318,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,Z5643,Z1383,Z1383⟩,⟨(R u45 Z2303 45),Z6842,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7691 u92 92),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4927 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z6065,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z7177 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3452⟩,⟨⟨(R u20 Z1005 20),Z5133,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1822,Z6448,Z1822,Z1822⟩,⟨Z2734,Z7353,Z2734,Z2734⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1117,(R (R Z5215 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1871,Z6492,Z1871,Z1871⟩,⟨Z2787,Z7386,Z2787,Z2787⟩⟩,⟨⟨Z255,Z4156,Z255,Z255⟩,⟨Z1242,Z5430,Z1242,Z1242⟩,⟨(R Z2162 u44 44),(R Z6756 u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2970 u60 60),(R (R Z7580 u92 92) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z502,Z4498,Z502,Z502⟩,⟨(R u20 Z1430 20),Z5746,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2330 45),Z6880,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u62 Z3278 62),Z7740,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4986,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1641,Z6182,Z1641,Z1641⟩,⟨(R u113 Z2552 113),(R (R Z7240 u92 92) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,(R (R Z5236 u15 15) u79 79),Z1141,Z1141⟩,⟨Z1946,(R Z6538 u104 104),Z1946,Z1946⟩,⟨(R u103 Z2827 103),Z7506,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z290,(R (R Z4209 u15 15) u79 79),Z290,Z290⟩,⟨Z1309,Z5502,Z1309,Z1309⟩,⟨(R u108 Z2220 108),(R Z6795 u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3029 124),(R Z7633 u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z542,Z4596,Z542,Z542⟩,⟨(R u93 Z1490 93),Z5980,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2381 u126 126),Z6957,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3318,Z7786,Z3318,Z3318⟩⟩,⟨⟨(R Z933 u84 84),Z5053,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1712,(R Z6360 u92 92),Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R Z7309 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1179,(R (R Z5258 u15 15) u79 79),Z1179,Z1179⟩,⟨(R Z1976 u104 104),Z6600,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2853,Z7525,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4232 u15 15) u79 79),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1356 u92 92),Z5589,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6823,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7666 u104 104),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4906,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6020,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2490 49),Z7083,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3375,Z7845,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z993 20),Z5105,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1789,Z6412,Z1789,Z1789⟩,⟨(R u124 Z2659 124),Z7337,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3677⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4071,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1203,(R (R Z5281 u15 15) u79 79),Z1203,Z1203⟩,⟨(R (R Z2053 u8 8) u39 39),Z6684,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2879,Z7552,Z2879,Z2879⟩⟩,⟨⟨Z459,Z4342,Z459,Z459⟩,⟨Z1406,Z5662,Z1406,Z1406⟩,⟨(R u109 Z2313 109),(R Z6848 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3233 u61 61),(R (R Z7697 u92 92) u104 104),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z671,(R (R Z4932 u15 15) u79 79),Z671,Z671⟩,⟨(R u29 Z1568 29),(R Z6072 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),Z7202,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3469⟩,⟨⟨(R u20 Z1009 20),Z5141,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1830,Z6454,Z1830,Z1830⟩,⟨(R u62 Z2752 62),Z7358,(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1077 93),Z5160,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1846 108),(R Z6462 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2770,Z7364,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z180 72),Z4086,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u20 Z1212 20),(R (R Z5297 u15 15) u79 79),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2115 109),(R Z6737 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2890 u104 104),Z7559,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z486,Z4378,Z486,Z486⟩,⟨(R Z1411 u92 92),Z5701,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2318 109),(R Z6857 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3259,(R (R Z7711 u92 92) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z720 u80 80),Z4957,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),Z6086,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,(R Z7207 u104 104),Z2522,Z2522⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1122,(R (R Z5222 u15 15) u79 79),Z1122,Z1122⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6502 u92 92) u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2805,Z7491,Z2805,Z2805⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4194 u15 15) u79 79),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1255 29),Z5439,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2178 108),(R Z6768 u92 92),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2988 124),(R Z7589 u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z508,Z4530,Z508,Z508⟩,⟨(R u29 Z1473 29),Z5807,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6922,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u124 Z3295 124),(R Z7747 u104 104),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5001,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1656 u80 80),Z6214,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2557 113),(R Z7249 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R (R Z5242 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1956,Z6552,Z1956,Z1956⟩,⟨Z2835,Z7511,Z2835,Z2835⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R (R Z4214 u15 15) u79 79),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1322,Z5528,Z1322,Z1322⟩,⟨Z2235,Z6806,Z2235,Z2235⟩,⟨(R u124 Z3035 124),(R Z7639 u92 92),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z558,Z4608,Z558,Z558⟩,⟨(R u93 Z1495 93),Z5989,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),(R Z6987 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3327,(R Z7807 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z979,(R (R Z5062 u15 15) u79 79),Z979,Z979⟩,⟨Z1749,Z6382,Z1749,Z1749⟩,⟨(R u113 Z2605 113),Z7316,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R (R Z5264 u15 15) u79 79),Z1187,Z1187⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6616 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2862,Z7533,Z2862,Z2862⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R (R Z4237 u15 15) u79 79),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1368,Z5608,Z1368,Z1368⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z6831 u92 92) u104 104),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7678,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z582 16),Z4916,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1528 93),Z6046,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z7089,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3386⟩,⟨⟨(R u20 Z998 20),Z5111,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u103 Z1808 103),Z6428,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2681,(R Z7344 u92 92),Z2681,Z2681⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,Z5186,Z1095,Z1095⟩,⟨(R u108 Z1853 108),Z6473,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2779,Z7368,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z195 1),Z4117,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1229,(R (R Z5303 u15 15) u79 79),Z1229,Z1229⟩,⟨(R u109 Z2128 109),Z6748,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2908 49),(R Z7570 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z492,Z4430,Z492,Z492⟩,⟨Z1416,Z5724,Z1416,Z1416⟩,⟨(R u109 Z2322 109),Z6869,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3264,(R Z7725 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u16 Z790 16),Z4970,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1612 16),(R Z6126 u92 92),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2528 49),(R Z7216 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3531⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨Z1132,(R (R Z5226 u15 15) u79 79),Z1132,Z1132⟩,⟨Z1928,(R Z6514 u92 92),Z1928,Z1928⟩,⟨Z2817,Z7496,Z2817,Z2817⟩⟩,⟨⟨Z282,(R (R Z4199 u15 15) u79 79),Z282,Z282⟩,⟨(R u93 Z1286 93),Z5474,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,Z6773,Z2189,Z2189⟩,⟨Z3016,(R Z7607 u104 104),Z3016,Z3016⟩⟩,⟨⟨Z512,Z4550,Z512,Z512⟩,⟨(R (R u29 Z1483 29) u61 61),Z5865,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6947,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3299,Z7761,Z3299,Z3299⟩⟩,⟨⟨(R u20 Z896 20),Z5011,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6272,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z7259,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,(R (R Z5248 u15 15) u79 79),Z1154,Z1154⟩,⟨Z1969,Z6568,Z1969,Z1969⟩,⟨Z2844,(R Z7516 u92 92),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4219 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1329,Z5554,Z1329,Z1329⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6812,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3051,Z7651,Z3051,Z3051⟩⟩,⟨⟨(R Z563 u79 79),Z4694,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1499 93),Z5996,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z7026,Z2435,Z2435⟩,⟨Z3337,(R Z7811 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5067 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1759,Z6398,Z1759,Z1759⟩,⟨(R u113 Z2615 113),Z7322,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1196,(R (R Z5271 u15 15) u79 79),Z1196,Z1196⟩,⟨(R u103 Z2029 103),Z6658,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2867,Z7538,Z2867,Z2867⟩⟩,⟨⟨Z406,(R (R Z4249 u15 15) u79 79),Z406,Z406⟩,⟨Z1380,Z5621,Z1380,Z1380⟩,⟨(R u45 Z2299 45),(R Z6838 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7687,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4924 u15 15) u79 79),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1534 93),Z6056,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),(R Z7147 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3430⟩,⟨⟨(R u20 Z1002 20),Z5118,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1818,Z6438,Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R Z7349 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,(R (R Z5211 u15 15) u79 79),Z1111,Z1111⟩,⟨Z1860,Z6482,Z1860,Z1860⟩,⟨(R Z2784 u126 126),(R Z7376 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4138,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,Z5422,Z1236,Z1236⟩,⟨(R Z2157 u44 44),(R Z6753 u92 92),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2946,Z7576,Z2946,Z2946⟩⟩,⟨⟨Z499,Z4454,Z499,Z499⟩,⟨(R u20 Z1424 20),Z5738,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2326 109),Z6875,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3272,Z7735,Z3272,Z3272⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u15 15) 16),Z4981,(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,⟨(R u16 Z1625 16),Z6150,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2549 113),(R Z7230 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1137,(R (R Z5231 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1940,Z6534,Z1940,Z1940⟩,⟨(R u103 Z2821 103),Z7502,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4204 u15 15) u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1299 93),Z5489,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2212 u44 44),Z6778,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3023 u60 60),Z7624,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z533 u15 15),Z4562,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1487 93),Z5960,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),(R Z6951 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3309 124),(R Z7773 u104 104),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z930 u84 84),Z5037,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6354,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),Z7285,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1170,(R (R Z5253 u15 15) u79 79),Z1170,Z1170⟩,⟨(R Z1973 u104 104),Z6584,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2848,(R Z7521 u92 92),Z2848,Z2848⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z4228 u15 15) u79 79),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1341,Z5577,Z1341,Z1341⟩,⟨(R u108 Z2275 108),Z6819,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7661 u104 104),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z567,Z4718,Z567,Z567⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6010,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u108 Z2467 108),Z7054,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3359,Z7836,Z3359,Z3359⟩⟩,⟨⟨(R u20 Z990 20),Z5093,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1763,(R Z6406 u92 92),Z1763,Z1763⟩,⟨Z2628,(R Z7332 u92 92),Z2628,Z2628⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4055 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,(R (R Z5278 u15 15) u79 79),Z1200,Z1200⟩,⟨Z2047,Z6672,Z2047,Z2047⟩,⟨Z2873,(R Z7543 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z441 65),Z4326,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z5646,Z1400,Z1400⟩,⟨(R u45 Z2305 45),Z6843,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3211,(R Z7692 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4928 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),Z6066,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),(R Z7180 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3454⟩,⟨⟨(R u20 Z1006 20),Z5137,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1824,(R Z6450 u92 92),Z1824,Z1824⟩,⟨(R u62 Z2748 62),(R Z7354 u104 104),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,(R (R Z5216 u15 15) u79 79),Z1118,Z1118⟩,⟨(R Z1894 u39 39),(R Z6494 u92 92),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2791,Z7387,Z2791,Z2791⟩⟩,⟨⟨Z267,Z4162,Z267,Z267⟩,⟨(R u72 Z1243 72),Z5432,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 Z2164 108),Z6758,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z2975 124),(R Z7582 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z503,Z4514,Z503,Z503⟩,⟨(R Z1436 u60 60),Z5749,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2331 45),Z6887,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u62 Z3279 62),(R Z7742 u104 104),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4987,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1647,Z6186,Z1647,Z1647⟩,⟨(R u113 Z2553 113),(R Z7242 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,(R (R Z5237 u15 15) u79 79),Z1142,Z1142⟩,⟨Z1947,(R Z6540 u104 104),Z1947,Z1947⟩,⟨(R u103 Z2829 103),Z7507,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z291,(R (R Z4210 u15 15) u79 79),Z291,Z291⟩,⟨Z1311,Z5505,Z1311,Z1311⟩,⟨(R u108 Z2223 108),(R Z6798 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3030 124),(R Z7634 u92 92),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z546,Z4600,Z546,Z546⟩,⟨(R u93 Z1491 93),Z5982,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6958,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3319,Z7789,Z3319,Z3319⟩⟩,⟨⟨Z934,(R (R Z5058 u15 15) u79 79),Z934,Z934⟩,⟨Z1723,Z6362,Z1723,Z1723⟩,⟨(R u49 Z2591 49),Z7310,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1180,(R (R Z5259 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u103 Z2016 103),(R Z6606 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2854,Z7527,Z2854,Z2854⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4233 u15 15) u79 79),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1357 u92 92),Z5593,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u108 Z2281 108),Z6824,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7673,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z573,Z4907,Z573,Z573⟩,⟨(R u29 Z1508 29),Z6024,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2495 49),(R Z7084 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3376,Z7848,Z3376,Z3376⟩⟩,⟨⟨(R u20 Z994 20),Z5106,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1791 u39 39),Z6416,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2660,Z7338,Z2660,Z2660⟩,Z3689⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4074,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1205,(R (R Z5284 u15 15) u79 79),Z1205,Z1205⟩,⟨(R (R Z2054 u8 8) u39 39),Z6688,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2881,Z7553,Z2881,Z2881⟩⟩,⟨⟨Z471,Z4346,Z471,Z471⟩,⟨(R Z1407 u92 92),Z5675,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2314 109),Z6850,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u61 61),(R Z7699 u92 92),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4933 u15 15) u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1580 93),Z6078,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z7203,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3470⟩,⟨⟨Z1042,Z5143,Z1042,Z1042⟩,⟨Z1831,Z6456,Z1831,Z1831⟩,⟨(R u62 Z2754 62),Z7359,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),Z5173,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R Z6464 u104 104),Z1847,Z1847⟩,⟨Z2772,Z7365,Z2772,Z2772⟩⟩,⟨⟨Z182,Z4094,Z182,Z182⟩,⟨(R u20 Z1214 20),(R (R Z5298 u15 15) u79 79),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2116 109),Z6742,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2891 u104 104),Z7560,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z488,Z4406,Z488,Z488⟩,⟨Z1412,Z5712,Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R Z6858 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3260,(R Z7718 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R Z721 u80 80),Z4961,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1594 93),Z6090,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z7209,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,(R (R Z5223 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6504 u92 92) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),Z7492,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4195 u15 15) u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1267 29),Z5449,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2180,Z6769,Z2180,Z2180⟩,⟨(R Z2997 u126 126),Z7594,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z509,Z4531,Z509,Z509⟩,⟨(R u29 Z1474 29),Z5813,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),Z6923,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3296 124),Z7754,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5005,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6218,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2558 113),Z7251,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3855,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,(R (R Z5243 u15 15) u79 79),Z1147,Z1147⟩,⟨Z1957,Z6554,Z1957,Z1957⟩,⟨Z2840,(R Z7512 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4215 u15 15) u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1323,Z5532,Z1323,Z1323⟩,⟨Z2241,(R Z6807 u92 92),Z2241,Z2241⟩,⟨Z3038,(R Z7641 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R Z559 u79 79),Z4655,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1496 93),Z5990,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6991 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3328,(R Z7808 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z980,(R (R Z5063 u15 15) u79 79),Z980,Z980⟩,⟨Z1751,Z6384,Z1751,Z1751⟩,⟨(R u113 Z2612 113),Z7317,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,(R (R Z5267 u15 15) u79 79),Z1190,Z1190⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6628 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2864,Z7534,Z2864,Z2864⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R (R Z4238 u15 15) u79 79),(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1369,Z5611,Z1369,Z1369⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z6833 u92 92),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7680,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z589 u44 44),Z4917,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1529 93),Z6050,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),Z7092,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3390⟩,⟨⟨(R u20 Z999 20),Z5114,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u103 Z1809 103),Z6430,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2682 49),(R (R Z7345 u92 92) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,(R (R Z5208 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1854,Z6474,Z1854,Z1854⟩,⟨(R Z2781 u126 126),Z7369,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4122 u15 15) u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u72 Z1230 72),(R (R Z5306 u15 15) u79 79),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2133,Z6750,Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z7572,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z496,Z4434,Z496,Z496⟩,⟨(R u20 Z1418 20),Z5733,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2323 109),Z6871,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 Z3266 62),(R Z7726 u92 92),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨(R u16 Z793 16),Z4974,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1618 16),Z6132,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2529 49),Z7224,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1133,(R (R Z5228 u15 15) u79 79),Z1133,Z1133⟩,⟨Z1930,(R Z6516 u92 92),Z1930,Z1930⟩,⟨Z2818,Z7498,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4200 u15 15) u79 79),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1287 93),Z5476,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,Z6774,Z2209,Z2209⟩,⟨Z3018,(R Z7611 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z516,Z4552,Z516,Z516⟩,⟨(R u93 Z1484 93),Z5954,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R Z6948 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3300,Z7762,Z3300,Z3300⟩⟩,⟨⟨Z908,Z5020,Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6350,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),(R Z7266 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3614⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨Z1155,(R (R Z5249 u15 15) u79 79),Z1155,Z1155⟩,⟨Z1970,(R Z6572 u104 104),Z1970,Z1970⟩,⟨Z2845,(R Z7517 u92 92),Z2845,Z2845⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4220 u15 15) u79 79),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1330,Z5567,Z1330,Z1330⟩,⟨(R u108 Z2272 108),Z6813,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 Z3080 124),(R Z7652 u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4696,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1500,(R Z6000 u104 104),Z1500,Z1500⟩,⟨(R u16 Z2444 16),Z7029,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3339,(R Z7814 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5068 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1760,Z6400,Z1760,Z1760⟩,⟨(R u113 Z2616 113),(R Z7324 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3889,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1197,(R (R Z5272 u15 15) u79 79),Z1197,Z1197⟩,⟨Z2041,Z6660,Z2041,Z2041⟩,⟨Z2868,(R Z7540 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4251 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,Z5633,Z1381,Z1381⟩,⟨(R u45 Z2301 45),Z6839,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R Z7688 u92 92),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4925 u15 15) u79 79),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1553,Z6062,Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z7165,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3434⟩,⟨⟨(R u20 Z1003 20),Z5122,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1819,Z6442,Z1819,Z1819⟩,⟨(R u113 Z2720 113),(R Z7351 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5212 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u108 Z1864 108),Z6486,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2785 u126 126),Z7383,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z244,Z4146,Z244,Z244⟩,⟨(R u72 Z1237 72),Z5426,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2158 u44 44),Z6754,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u62 Z2963 62),Z7577,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z500,Z4470,Z500,Z500⟩,⟨Z1425,Z5742,Z1425,Z1425⟩,⟨(R u109 Z2328 109),Z6876,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3273,Z7736,Z3273,Z3273⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u15 15) 16),Z4984,(R u16 (R (R Z802 u8 8) u15 15) 16),(R u16 (R (R Z802 u8 8) u15 15) 16)⟩,⟨(R u16 Z1626 16),Z6152,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2550 113),(R Z7238 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1139,(R (R Z5234 u15 15) u79 79),Z1139,Z1139⟩,⟨Z1943,Z6536,Z1943,Z1943⟩,⟨Z2822,Z7503,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4207 u15 15) u79 79),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1304,Z5494,Z1304,Z1304⟩,⟨(R u108 Z2217 108),Z6793,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3026 124),Z7625,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z536,Z4576,Z536,Z536⟩,⟨(R u93 Z1488 93),Z5974,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),Z6953,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3310,(R Z7775 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R Z931 u84 84),Z5038,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6357 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z7307,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1172,(R (R Z5254 u15 15) u79 79),Z1172,Z1172⟩,⟨(R Z1974 u104 104),Z6588,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2850,Z7522,Z2850,Z2850⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4230 u15 15) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1354 u92 92),Z5580,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6820,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7662 u104 104),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z568,Z4720,Z568,Z568⟩,⟨(R u29 Z1505 29),Z6012,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2473 108),(R Z7057 u92 92),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3372,Z7839,Z3372,Z3372⟩⟩,⟨⟨(R u20 Z991 20),Z5097,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1765,(R Z6408 u92 92),Z1765,Z1765⟩,⟨(R u20 Z2647 20),Z7334,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3674⟩⟩,⟨⟨⟨Z141,(R (R Z4056 u15 15) u79 79),Z141,Z141⟩,⟨Z1201,(R (R Z5279 u15 15) u79 79),Z1201,Z1201⟩,⟨(R Z2051 u39 39),Z6678,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2875,(R Z7544 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z447 65),Z4334,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z5649,Z1401,Z1401⟩,⟨(R u45 Z2306 45),Z6845,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3216,(R Z7695 u92 92),Z3216,Z3216⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4930 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z6068,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z7183,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3456⟩,⟨⟨(R u20 Z1007 20),Z5138,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1825,(R Z6452 u92 92),Z1825,Z1825⟩,⟨(R u62 Z2749 62),Z7356,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1119,(R (R Z5217 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6496 u92 92),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2794,Z7390,Z2794,Z2794⟩⟩,⟨⟨(R Z268 u8 8),Z4164,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u72 Z1247 72),Z5434,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2171,Z6759,Z2171,Z2171⟩,⟨(R u124 Z2976 124),(R Z7583 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z504,Z4516,Z504,Z504⟩,⟨(R u29 Z1469 29),Z5757,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6903,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u62 Z3280 62),(R Z7743 u104 104),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4990,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6196,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2554 113),(R Z7243 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3850,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1143,(R (R Z5238 u15 15) u79 79),Z1143,Z1143⟩,⟨Z1948,Z6546,Z1948,Z1948⟩,⟨(R u103 Z2830 103),Z7508,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z293,(R (R Z4211 u15 15) u79 79),Z293,Z293⟩,⟨Z1315,Z5516,Z1315,Z1315⟩,⟨(R u108 Z2224 108),Z6800,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3031 124),(R (R Z7635 u92 92) u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z547,Z4602,Z547,Z547⟩,⟨(R u93 Z1492 93),Z5984,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z6970,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3321,(R Z7803 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z936,(R (R Z5059 u15 15) u79 79),Z936,Z936⟩,⟨Z1729,(R Z6372 u104 104),Z1729,Z1729⟩,⟨(R u113 Z2602 113),Z7311,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1181,(R (R Z5261 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u103 Z2021 103),(R Z6608 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2856,Z7528,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4234 u15 15) u79 79),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1358,Z5601,Z1358,Z1358⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6828,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7674,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4909,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6028,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2500 49),Z7085,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3382⟩,⟨⟨(R u20 Z995 20),Z5108,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u103 Z1796 103),(R Z6418 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2665 124),Z7341,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3690⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4075,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u20 Z1206 20),(R (R Z5292 u15 15) u79 79),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6719,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2884,Z7555,Z2884,Z2884⟩⟩,⟨⟨Z472,Z4350,Z472,Z472⟩,⟨(R Z1408 u92 92),Z5679,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2315 109),Z6851,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u61 61),(R (R Z7706 u92 92) u104 104),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z696,(R (R Z4936 u15 15) u79 79),Z696,Z696⟩,⟨(R u93 Z1581 93),Z6080,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),(R Z7204 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3472⟩,⟨⟨(R u29 Z1044 29),Z5144,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z6458,Z1834,Z1834⟩,⟨Z2757,Z7360,Z2757,Z2757⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1083 93),Z5178,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z6470,Z1848,Z1848⟩,⟨Z2773,Z7366,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z185 72),Z4099,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1216,(R (R Z5299 u15 15) u79 79),Z1216,Z1216⟩,⟨(R u109 Z2121 109),Z6743,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2892 u104 104),(R Z7567 u92 92),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z489,Z4422,Z489,Z489⟩,⟨Z1414,Z5720,Z1414,Z1414⟩,⟨(R u109 Z2320 109),(R Z6860 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3261,(R Z7719 u92 92),Z3261,Z3261⟩⟩,⟨⟨Z722,Z4962,Z722,Z722⟩,⟨(R Z1604 u79 79),Z6100,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2524 49),Z7212,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,(R (R Z5224 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1924,(R Z6510 u92 92),Z1924,Z1924⟩,⟨Z2815,(R Z7493 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4196 u15 15) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1278,Z5459,Z1278,Z1278⟩,⟨Z2182,Z6770,Z2182,Z2182⟩,⟨Z2999,Z7596,Z2999,Z2999⟩⟩,⟨⟨Z510,Z4534,Z510,Z510⟩,⟨(R u29 Z1477 29),Z5846,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6924 u104 104),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u124 Z3297 124),Z7757,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z883,Z5007,Z883,Z883⟩,⟨(R (R Z1658 u80 80) u92 92),Z6246,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨Z2574,Z7255,Z2574,Z2574⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3856,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R (R Z5246 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1967,Z6556,Z1967,Z1967⟩,⟨Z2841,(R Z7513 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),(R (R Z4216 u15 15) u79 79),(R (R (R Z324 u8 8) u15 15) u39 39),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨Z1327,Z5533,Z1327,Z1327⟩,⟨(R u108 Z2269 108),Z6808,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3043,(R Z7642 u92 92),Z3043,Z3043⟩⟩,⟨⟨(R Z560 u79 79),Z4658,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1497 93),Z5992,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),Z6996,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,(R Z7809 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z982,(R (R Z5064 u15 15) u79 79),Z982,Z982⟩,⟨Z1755,Z6386,Z1755,Z1755⟩,⟨(R u113 Z2613 113),Z7320,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R (R Z5268 u15 15) u79 79),Z1193,Z1193⟩,⟨(R (R u103 Z2027 103) u104 104),Z6654,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2865,Z7535,Z2865,Z2865⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),(R (R Z4239 u15 15) u79 79),(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z1370,Z5618,Z1370,Z1370⟩,⟨(R u108 Z2290 108),(R Z6834 u92 92),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u62 Z3169 62),Z7681,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z593,(R (R Z4922 u15 15) u79 79),Z593,Z593⟩,⟨(R u93 Z1531 93),Z6052,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R Z7107 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3424⟩,⟨⟨(R u20 Z1000 20),Z5116,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u103 Z1810 103),Z6432,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2708 113),(R Z7347 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,(R (R Z5209 u15 15) u79 79),Z1107,Z1107⟩,⟨(R u108 Z1858 108),Z6476,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2782 u126 126),(R Z7371 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4123 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1231,(R (R Z5309 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2136,Z6751,Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z7573,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z497,Z4442,Z497,Z497⟩,⟨Z1419,Z5734,Z1419,Z1419⟩,⟨(R u109 Z2324 109),Z6873,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u62 Z3267 62),(R Z7729 u92 92),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R u16 Z796 16),Z4975,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1623 16),Z6136,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2530 49),Z7228,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,(R (R Z5229 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1936,(R Z6532 u92 92),Z1936,Z1936⟩,⟨(R u103 Z2819 103),Z7500,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4202 u15 15) u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1292 93),Z5477,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2210 u44 44),Z6775,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3020 u60 60),Z7618,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z522,Z4554,Z522,Z522⟩,⟨(R u93 Z1485 93),Z5956,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6949,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3307 124),(R Z7770 u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z926,Z5022,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6352,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),(R Z7267 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1167,(R (R Z5251 u15 15) u79 79),Z1167,Z1167⟩,⟨(R Z1971 u104 104),Z6578,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2846,(R Z7518 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4226 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1332,Z5568,Z1332,Z1332⟩,⟨(R u108 Z2273 108),Z6817,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7654,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z565,Z4706,Z565,Z565⟩,⟨(R u29 Z1501 29),Z6006,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u16 Z2455 16),Z7030,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3351,Z7833,Z3351,Z3351⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5069 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1761,Z6402,Z1761,Z1761⟩,⟨(R u113 Z2617 113),Z7326,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4050,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1198,(R (R Z5273 u15 15) u79 79),Z1198,Z1198⟩,⟨Z2042,Z6664,Z2042,Z2042⟩,⟨Z2870,(R Z7541 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4252 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,Z5638,Z1382,Z1382⟩,⟨(R u45 Z2302 45),(R Z6840 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7689 u92 92) u104 104),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4926 u15 15) u79 79),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1554 29),Z6064,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z7174,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3451⟩,⟨⟨(R u20 Z1004 20),Z5127,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1821,Z6446,Z1821,Z1821⟩,⟨Z2731,(R Z7352 u92 92),Z2731,Z2731⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1116,(R (R Z5213 u15 15) u79 79),Z1116,Z1116⟩,⟨(R Z1867 u104 104),Z6490,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2786 u126 126),Z7384,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z247,Z4155,Z247,Z247⟩,⟨(R u72 Z1241 72),Z5427,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2159 u44 44),Z6755,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z2965 62),(R Z7578 u92 92),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z501,Z4494,Z501,Z501⟩,⟨(R u20 Z1427 20),Z5743,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2329,Z6877,Z2329,Z2329⟩,⟨Z3274,Z7738,Z3274,Z3274⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4985,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1628,Z6178,Z1628,Z1628⟩,⟨(R u113 Z2551 113),(R Z7239 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3845,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,(R (R Z5235 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1945,(R Z6537 u104 104),Z1945,Z1945⟩,⟨(R u103 Z2823 103),(R Z7504 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4208 u15 15) u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1307,Z5499,Z1307,Z1307⟩,⟨(R u108 Z2219 108),Z6794,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3028 124),Z7626,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z541,Z4594,Z541,Z541⟩,⟨(R u93 Z1489 93),Z5978,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z6954,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3314 u126 126),Z7782,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R Z932 u84 84),Z5041,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6358 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z7308,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1175,(R (R Z5257 u15 15) u79 79),Z1175,Z1175⟩,⟨Z1975,Z6596,Z1975,Z1975⟩,⟨Z2852,(R Z7523 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4231 u15 15) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1355 u92 92),Z5583,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z6821 u104 104),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 Z3089 124),(R Z7663 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4904 u15 15) u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1506 29),Z6016,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7082,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3373,Z7844,Z3373,Z3373⟩⟩,⟨⟨(R u20 Z992 20),Z5103,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1788 u39 39),Z6410,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2649 u60 60),(R Z7335 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3675⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4070,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1202 20),(R (R Z5280 u15 15) u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6682,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2877,(R Z7545 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨Z1404,Z5658,Z1404,Z1404⟩,⟨(R (R u45 Z2312 45) u61 61),Z6847,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3232 u61 61),(R Z7696 u92 92),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4931 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),(R Z6070 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z7187,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3458⟩,⟨⟨(R u20 Z1008 20),Z5139,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1828,Z6453,Z1828,Z1828⟩,⟨Z2750,Z7357,Z2750,Z2750⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3811,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1120,(R (R Z5218 u15 15) u79 79),Z1120,Z1120⟩,⟨(R u109 Z1905 109),(R Z6498 u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2796,Z7489,Z2796,Z2796⟩⟩,⟨⟨(R Z269 u8 8),Z4170,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1249 u84 84),Z5436,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u108 Z2176 108),Z6761,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z2986 124),(R Z7585 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z506,Z4518,Z506,Z506⟩,⟨(R u29 Z1470 29),Z5760,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),Z6918,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3284,(R Z7745 u104 104),Z3284,Z3284⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4992,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u92 92),(R Z6202 u104 104),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2555 113),(R Z7247 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3852,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1144,(R (R Z5240 u15 15) u79 79),Z1144,Z1144⟩,⟨Z1949,Z6548,Z1949,Z1949⟩,⟨(R u103 Z2832 103),Z7509,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z298,(R (R Z4212 u15 15) u79 79),Z298,Z298⟩,⟨Z1316,Z5521,Z1316,Z1316⟩,⟨Z2229,Z6801,Z2229,Z2229⟩,⟨(R u124 Z3032 124),(R Z7637 u92 92),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z548,Z4603,Z548,Z548⟩,⟨(R u93 Z1493 93),(R Z5986 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),(R Z6971 u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3323,(R Z7804 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z5060 u15 15) u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1735,Z6378,Z1735,Z1735⟩,⟨(R u113 Z2603 113),(R Z7312 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1183,(R (R Z5262 u15 15) u79 79),Z1183,Z1183⟩,⟨(R u103 Z2022 103),(R Z6610 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2859,Z7529,Z2859,Z2859⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R Z4235 u15 15) u79 79),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R Z1359 u92 92),Z5603,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6829 u92 92),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7676,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4910,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6032,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2502 49),Z7086,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3384⟩,⟨⟨(R u20 Z996 20),Z5109,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u103 Z1797 103),(R Z6420 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2671 124),Z7342,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3691⟩⟩,⟨⟨⟨Z176,Z4078,Z176,Z176⟩,⟨(R u20 Z1208 20),(R (R Z5293 u15 15) u79 79),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u45 Z2084 45),Z6725,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2887 u104 104),Z7556,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z475,Z4354,Z475,Z475⟩,⟨(R Z1409 u92 92),Z5688,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2316 109),Z6853,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3246,(R (R Z7707 u92 92) u104 104),Z3246,Z3246⟩⟩,⟨⟨(R Z718 u80 80),Z4952,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1583 93),Z6082,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),Z7205,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3496⟩,⟨⟨(R u93 Z1070 93),Z5148,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z6460,Z1837,Z1837⟩,⟨Z2763,Z7361,Z2763,Z2763⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31504 ok31504)
