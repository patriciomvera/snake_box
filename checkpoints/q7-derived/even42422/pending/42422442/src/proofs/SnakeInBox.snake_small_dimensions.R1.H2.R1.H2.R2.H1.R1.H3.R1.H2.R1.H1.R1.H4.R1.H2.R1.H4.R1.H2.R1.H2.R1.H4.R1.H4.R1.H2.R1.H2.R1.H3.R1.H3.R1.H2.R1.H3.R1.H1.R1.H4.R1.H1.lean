import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s17115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 747682760227078164) (lf 57349) (lf 57349)) (lf 62125695688749) (lf 712777) (lf 3473693)) (node (node (lf 42333143932939) (lf 1098992668690514000) (lf 42333143932939) (lf 42333143932939)) (lf 8120705081) (lf 6778560549) (lf 3391869)) (node (node (lf 118209782145159) (lf 9076861011850404134926) (lf 118209782145159) (lf 118209782145159)) (lf 46734412161093) (lf 139104127393965) (lf 7379481341585722294300)) (node (lf 12282290311) (lf 8707854107422429315212) (lf 13798705064518622167126) (lf 8265105225299742343240))) (node (node (node (lf 1409392645) (lf 792723704772952100) (lf 1409392645) (lf 1409392645)) (lf 1466419) (lf 2056403) (lf 3326247)) (node (node (lf 2080497675) (lf 7231790284410349322248) (lf 2080497675) (lf 2080497675)) (lf 1548467) (lf 1958119) (lf 100067101294636)) (node (node (lf 466953) (lf 6789194535126662774806) (lf 466953) (lf 466953)) (lf 118210990497927) (lf 131407344877742) (lf 138549069316126)) (node (lf 828759099600830600) (lf 132506252353741) (lf 991289) (lf 138555109113976))) (node (node (node (lf 1105927) (lf 1071947981182058534) (lf 1105927) (lf 1105927)) (lf 93091568025198314593337364) (lf 14832804045) (lf 3506491)) (node (node (lf 14161191059) (lf 8707691939896383438856) (lf 14161191059) (lf 14161191059)) (lf 4094074909) (lf 2040037) (lf 109963242962996)) (node (node (lf 10551960982613777399822) (lf 9076734923155465437220) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 5436416009) (lf 16174948529) (lf 131952938975276)) (node (lf 90673421238059478307602444) (lf 7852433429) (lf 9335178535360133824700) (lf 1062934733338279944))) (node (node (node (lf 13355901063) (lf 1071957876786708536) (lf 13355901063) (lf 13355901063)) (lf 135802102669463) (lf 123709958095056) (lf 3473755)) (node (node (lf 954848892909928580) (lf 7674584201973245181964) (lf 954848892909928580) (lf 954848892909928580)) (lf 4228309023) (lf 62129722466349) (lf 1671244)) (node (node (lf 1315079681447600132) (lf 8707800060372300988486) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 59928820162629) (lf 139104664576181) (lf 7084369478396991160372)) (node (lf 61026184060943) (lf 5839052823) (lf 3514795) (lf 936833944040112140)))) (node (node (node (node (lf 1106053) (lf 891797948303196180) (lf 1106053) (lf 1106053)) (lf 1369155862660497452) (lf 991317) (lf 3440927)) (node (node (lf 9887797121270128132100) (lf 1108015261108060268) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 136902151184567) (lf 1876133) (lf 3383707)) (node (node (lf 963870385950048390) (lf 7674584206371291693076) (lf 963870385950048390) (lf 963870385950048390)) (lf 11953940565911115702276) (lf 9298240007368015970476) (lf 136349911810076)) (node (lf 12416508069) (lf 7449747471) (lf 136905775440055) (lf 116561923440716))) (node (node (node (lf 4630814725) (lf 1130512369127571492) (lf 4630814725) (lf 4630814725)) (lf 12148170899) (lf 6510321741) (lf 3211569)) (node (node (lf 96217938911367) (lf 8781316786604770230280) (lf 96217938911367) (lf 96217938911367)) (lf 1564851) (lf 16577847527) (lf 131952938975276)) (node (node (lf 1286299) (lf 8707745990788493377558) (lf 1286299) (lf 1286299)) (lf 1035945575462789254) (lf 62129856716849) (lf 7527082324569524437036)) (node (lf 15772000427) (lf 131956429430984) (lf 16712114361) (lf 698139315229851656))) (node (node (node (lf 2617368583) (lf 891809493645049904) (lf 2617368583) (lf 2617368583)) (lf 134702322458773) (lf 14832738461) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 8707745983091911983112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953559221) (lf 1974473) (lf 112162400469046)) (node (node (lf 122606218043535) (lf 8707746005082144538672) (lf 122606218043535) (lf 122606218043535)) (lf 14027399367) (lf 16443662547) (lf 8855301942174068244526)) (node (lf 130304007577741) (lf 134705007206597) (lf 8389533793) (lf 1098963530357309448))) (node (node (node (lf 13490004103) (lf 936856485035114564) (lf 13490004103) (lf 13490004103)) (lf 7010591510958326464662) (lf 1892581) (lf 3514795)) (node (node (lf 1237015) (lf 9076861010750892507148) (lf 1237015) (lf 1237015)) (lf 12953575583) (lf 132507057873069) (lf 136353804124246)) (node (node (lf 12148121765) (lf 9076897092324469669996) (lf 12148121765) (lf 12148121765)) (lf 100344827939109294114947084) (lf 136905641205973) (lf 136351522422836)) (node (lf 91277957943850287122169870) (lf 122609976533143) (lf 3227913) (lf 698140415144149006)))) (node (node (node (node (lf 1204359) (lf 1098963531162615828) (lf 1204359) (lf 1204359)) (lf 106114751783085) (lf 778333) (lf 3227941)) (node (node (lf 112711552966797) (lf 6493893499862860808200) (lf 112711552966797) (lf 112711552966797)) (lf 16711688377) (lf 16443547845) (lf 116558702215196)) (node (node (lf 3825393685) (lf 8781478922788425629716) (lf 3825393685) (lf 3825393685)) (lf 1026937276964864197) (lf 7449960495) (lf 8855211861385427648542)) (node (lf 1515687) (lf 12322920488879407054862) (lf 1117028513516142774) (lf 136353669906516))) (node (node (node (lf 13221568645) (lf 1071946881670430756) (lf 13221568645) (lf 13221568645)) (lf 1089971177462849682) (lf 6241820701) (lf 3424565)) (node (node (lf 95668115988618) (lf 7674521149379438624776) (lf 95668115988618) (lf 95668115988618)) (lf 1466523) (lf 16577781927) (lf 105564793733166)) (node (node (lf 1286173) (lf 7674638258362913259556) (lf 1286173) (lf 1286173)) (lf 4899528773) (lf 16175194349) (lf 7527091331768779194412)) (node (lf 24741897609229) (lf 16309199059) (lf 2056435) (lf 1130494775062216712))) (node (node (node (lf 9597689991) (lf 1098975076504469552) (lf 9597689991) (lf 9597689991)) (lf 9002857884217955877012) (lf 6376054815) (lf 3342661)) (node (node (lf 3557007381) (lf 8781541966586139164680) (lf 3557007381) (lf 3557007381)) (lf 12685058221) (lf 7449976939) (lf 1572928)) (node (node (lf 15101075615) (lf 9076689898154307928120) (lf 15101075615) (lf 15101075615)) (lf 13490495625) (lf 9224480056519836713138) (lf 8855337970971087274030)) (node (lf 8707709976289488486564) (lf 990909030104334484) (lf 8121098305) (lf 698139315498287116))) (node (node (node (lf 1006739467) (lf 1098986071620747332) (lf 1006739467) (lf 1006739467)) (lf 9076653869361651826838) (lf 1990891) (lf 3482023)) (node (node (lf 30238650327059) (lf 8707529813608332689422) (lf 30238650327059) (lf 30238650327059)) (lf 1581121) (lf 139104396091621) (lf 136355548954736)) (node (lf 1026919682631049348) (lf 130305886871693) (lf 139104664330421) (lf 109964048269376)) (node (lf 7010555477762724118670) (lf 999917328870719638) (lf 3195149) (lf 828747553117241358)))) (node (node (node (node (lf 872488965) (lf 936833944711200790) (lf 872488965) (lf 872488965)) (lf 132504104607919) (lf 1827027) (lf 3162407)) (node (node (lf 918828892453707914) (lf 8781289765007005958152) (lf 918828892453707914) (lf 918828892453707914)) (lf 516139) (lf 7449927719) (lf 136350046027806)) (node (node (lf 466967) (lf 8707754996888236507156) (lf 466967) (lf 466967)) (lf 1630279) (lf 1080995317913796782) (lf 9298077834343338311710)) (node (lf 1351817) (lf 7583965261) (lf 1112522164304265398) (lf 136354475212896))) (node (node (node (lf 11074183301) (lf 882796796832153638) (lf 11074183301) (lf 11074183301)) (lf 31339638464533) (lf 15101305045) (lf 3359035)) (node (node (lf 1543675923) (lf 8707610875103090622472) (lf 1543675923) (lf 1543675923)) (lf 9224227824150015983770) (lf 2040039) (lf 117659421818926)) (node (node (lf 14832345229) (lf 7674737337554715590692) (lf 14832345229) (lf 14832345229)) (lf 4899528713) (lf 132507191877809) (lf 7822338316140471222316)) (node (lf 59926403915789) (lf 1744981) (lf 1139548161054703836) (lf 1130504670667014152))) (node (node (node (lf 10134610055) (lf 891813891691561016) (lf 10134610055) (lf 10134610055)) (lf 65424767508519) (lf 1843297) (lf 3342663)) (node (node (lf 117108525670547) (lf 5534689831825006821388) (lf 117108525670547) (lf 117108525670547)) (lf 16980091037) (lf 9224444023324234301610) (lf 136352864600136)) (node (node (lf 123158188507292) (lf 8707800059272789360708) (lf 123158188507292) (lf 123158188507292)) (lf 15772262603) (lf 112434528969722038816768052) (lf 117659421818926)) (node (lf 8707709976289488437388) (lf 1098999269653250196) (lf 3195139) (lf 792718755963994124))) (node (node (node (lf 13624270987) (lf 1098987171132375110) (lf 13624270987) (lf 13624270987)) (lf 4362543159) (lf 7315693637) (lf 3342711)) (node (node (lf 118209782145171) (lf 8707691943194918322190) (lf 118209782145171) (lf 118209782145171)) (lf 12953559217) (lf 132507057627309) (lf 2031736)) (node (lf 1324114369164140550) (lf 130305886822541) (lf 9298262528114529304756) (lf 131954281152576)) (node (lf 8781505959783715618958) (lf 6510272597) (lf 3424531) (lf 1062934733740933134))))) (node (node (node (node (node (lf 90117) (lf 792718756500865044) (lf 90117) (lf 90117)) (lf 62126769446959) (lf 991319) (lf 3490077)) (node (node (lf 42334217805837) (lf 1071986464089030764) (lf 42334217805837) (lf 42334217805837)) (lf 106115288719541) (lf 1941733) (lf 3416479)) (node (node (lf 819742003734659206) (lf 6493929535256949604372) (lf 819742003734659206) (lf 819742003734659206)) (lf 11953868503918762827780) (lf 9298240007368016167116) (lf 105563585773596)) (node (lf 100617059360903) (lf 8707854109071898083468) (lf 136905775538391) (lf 131954818023496))) (node (node (node (lf 2483134469) (lf 828752501791981604) (lf 2483134469) (lf 2483134469)) (lf 3691421747) (lf 1728667) (lf 3457325)) (node (node (lf 3154370575) (lf 7305577260705321746440) (lf 3154370575) (lf 3154370575)) (lf 1548459) (lf 2023655) (lf 105564659515436)) (node (node (lf 1269787) (lf 7305739397988488773654) (lf 1269787) (lf 1269787)) (lf 126458200129735) (lf 1974385) (lf 6715398563727063498796)) (node (lf 3154485291) (lf 132506252353737) (lf 16712130805) (lf 129752774959212))) (node (node (node (lf 1006706695) (lf 828759098861748272) (lf 1006706695) (lf 1006706695)) (lf 101716973625493) (lf 16980353237) (lf 3350935)) (node (node (lf 12013723795) (lf 8781478916191355863048) (lf 12013723795) (lf 12013723795)) (lf 4094009373) (lf 1876169) (lf 116560312827956)) (node (node (lf 10671546511) (lf 9076861023945032040484) (lf 10671546511) (lf 10671546511)) (lf 114912455614661) (lf 1990771) (lf 136350985551916)) (node (lf 97318390292645) (lf 64327135043605) (lf 8389599345) (lf 1130533257969762312))) (node (node (node (lf 13356032135) (lf 1130534360702631992) (lf 13356032135) (lf 13356032135)) (lf 100617327796375) (lf 843877) (lf 3490139)) (node (node (lf 954862087519248530) (lf 8707691942095406694412) (lf 954862087519248530) (lf 954862087519248530)) (lf 4228243487) (lf 68726792233005) (lf 136353669906516)) (node (node (lf 1315106069726666756) (lf 9076861042636729712710) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 44535388872717) (lf 139104933028069) (lf 9150404814656219037748)) (node (lf 25841409253391) (lf 7986667543) (lf 3547567) (lf 1062934733606715404)))) (node (node (node (node (lf 1138821) (lf 936833944576983060) (lf 1138821) (lf 1138821)) (lf 1369155863667154990) (lf 794697) (lf 3473695)) (node (node (lf 95118293049483) (lf 1108015258960576620) (lf 95118293049483) (lf 95118293049483)) (lf 16711622839) (lf 16443613413) (lf 94568469331996)) (node (node (lf 963870386419851398) (lf 6789194534027151147028) (lf 963870386419851398) (lf 963870386419851398)) (lf 117111747322053) (lf 9298240007367613317292) (lf 138548935098396)) (node (lf 11208532105) (lf 7449698375) (lf 136905775308983) (lf 136353133035596))) (node (node (node (lf 9463472261) (lf 936838892849070116) (lf 9463472261) (lf 9463472261)) (lf 12282388627) (lf 6510321693) (lf 3244337)) (node (node (lf 783713206178758790) (lf 6493929528659879837704) (lf 783713206178758790) (lf 783713206178758790)) (lf 1564843) (lf 16040911047) (lf 138550008840236)) (node (node (lf 1302683) (lf 8781532967083465801750) (lf 1302683) (lf 1302683)) (lf 126458200121478) (lf 7584194609) (lf 7822230229749414133804)) (node (lf 15772016811) (lf 1728595) (lf 136905708437688) (lf 698140414741495816))) (node (node (node (lf 2617434119) (lf 936845489918836784) (lf 2617434119) (lf 2617434119)) (lf 6936804533563976614036) (lf 16980353181) (lf 3195205)) (node (node (lf 1220629) (lf 8781532959386884407304) (lf 1220629) (lf 1220629)) (lf 12953559213) (lf 2040009) (lf 1490998)) (node (node (lf 8191210140077751713934) (lf 8781587024572645507120) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 114912455614601) (lf 16443662515) (lf 105564793733166)) (node (lf 103915460010125) (lf 121510330671253) (lf 8389533761) (lf 1107970729612066824))) (node (node (node (lf 13490004101) (lf 1062957274601717828) (lf 13490004101) (lf 13490004101)) (lf 9076653869361651925158) (lf 1925349) (lf 3195235)) (node (node (lf 3691241495) (lf 5534689832924518449166) (lf 3691241495) (lf 3691241495)) (lf 12819292335) (lf 139104127639757) (lf 1753174)) (node (lf 11611185285) (lf 114912724082885) (lf 136905641074869) (lf 138550545711156)) (node (lf 131403519221903) (lf 135804653068439) (lf 3293449) (lf 738675560569667598)))) (node (node (node (node (lf 1204363) (lf 747682760361295894) (lf 1204363) (lf 1204363)) (lf 132503030849709) (lf 104576584825608356753915930) (lf 3260709)) (node (node (lf 774704907278172292) (lf 7231763262812585050120) (lf 774704907278172292) (lf 774704907278172292)) (lf 1116998273120780468) (lf 15369543845) (lf 1277980)) (node (node (lf 188437) (lf 7305793440084505690132) (lf 188437) (lf 188437)) (lf 954875284611965060) (lf 132507192090799) (lf 9297933719155262193694)) (node (lf 1368201) (lf 1712209) (lf 1117028513516011702) (lf 9150593984532266614870))) (node (node (node (lf 10000375941) (lf 1098968479434702884) (lf 10000375941) (lf 10000375941)) (lf 1482805) (lf 8389369933) (lf 3522869)) (node (node (lf 95668115988614) (lf 8781325793804024987656) (lf 95668115988614) (lf 95668115988614)) (lf 2056371) (lf 15503777959) (lf 109962840309806)) (node (node (lf 10478164998020038606868) (lf 7674674287159932289060) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 40136939708425) (lf 132507192107217) (lf 8855301941074556616748)) (node (lf 26941055082509) (lf 16309215443) (lf 2056427) (lf 792718755695558664))) (node (node (node (lf 10134560903) (lf 1107982275759226928) (lf 10134560903) (lf 10134560903)) (lf 1499191) (lf 778271) (lf 3162439)) (node (node (lf 5704491029) (lf 8707800026287440527368) (lf 5704491029) (lf 5704491029)) (lf 16980091061) (lf 16040960235) (lf 112163608428616)) (node (node (lf 15101075613) (lf 9076861034940148318264) (lf 15101075613) (lf 15101075613)) (lf 14027399305) (lf 2007157) (lf 109962840309806)) (node (lf 8707655931444491223180) (lf 1098999269653364884) (lf 8120967233) (lf 698140415009931276))) (node (node (node (lf 9597722763) (lf 936857584546742342) (lf 9597722763) (lf 9597722763)) (lf 9076653868811560468630) (lf 133056612319460) (lf 3195253)) (node (node (lf 47832447049751) (lf 8781316789903305113614) (lf 47832447049751) (lf 47832447049751)) (lf 4362543153) (lf 132507057823917) (lf 138554572243056)) (node (lf 1368103) (lf 130306155323589) (lf 9298276040563618513108) (lf 112163071557696)) (node (lf 8781505959783715651750) (lf 1108007568553951382) (lf 3244301) (lf 882790748645785614)))) (node (node (node (node (lf 1409359877) (lf 1062934734277804054) (lf 1409359877) (lf 1409359877)) (lf 12953460909) (lf 1827019) (lf 3211559)) (node (node (lf 7527046286980775231620) (lf 5534689829625983565832) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1007667) (lf 7986798663) (lf 1294366)) (node (node (lf 3825377289) (lf 8781587009179482718228) (lf 3825377289) (lf 3825377289)) (lf 5839069255) (lf 1080995317913796782) (lf 9298239963929923944478)) (node (lf 1515697) (lf 7584096337) (lf 2039929) (lf 138553498501216))) (node (node (node (lf 13221666949) (lf 891803996086911014) (lf 13221666949) (lf 13221666949)) (lf 64325255864357) (lf 15101305037) (lf 3391803)) (node (node (lf 82814444134824463330082835) (lf 6789194527430081380360) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4362575925) (lf 1892553) (lf 131953073193006)) (node (node (lf 8117414155484147122316) (lf 8707800041680603316260) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 5436416069) (lf 16175177937) (lf 8265060173910305767468)) (node (lf 90673421184014633310388236) (lf 6241820741) (lf 1139548161054703804) (lf 882790748243132424))) (node (node (node (lf 11208351879) (lf 1130512370469748792) (lf 11208351879) (lf 11208351879)) (lf 65424633159703) (lf 794705) (lf 3457357)) (node (node (lf 117108525670533) (lf 8707529812508821061644) (lf 117108525670533) (lf 117108525670533)) (lf 4362592311) (lf 1941613) (lf 1638472)) (node (node (lf 15033958558) (lf 8781713136357328388164) (lf 15033958558) (lf 15033958558)) (lf 15772246155) (lf 139104933028083) (lf 131953073193006)) (node (lf 1433647) (lf 1761367) (lf 3219847) (lf 828747552983023628))) (node (node (node (lf 13624500363) (lf 1107994370387132486) (lf 13624500363) (lf 13624500363)) (lf 8120639543) (lf 7315693605) (lf 3449251)) (node (node (lf 100615985488007) (lf 8781478919489890746382) (lf 100615985488007) (lf 100615985488007)) (lf 12953526449) (lf 139104127590605) (lf 2064508)) (node (lf 12282355879) (lf 8707854109071898132676) (lf 2023543) (lf 136352327729216)) (node (lf 8781505959233624260750) (lf 8120885333) (lf 3375389) (lf 1071941932995690510))))) (node (node (node (node (node (lf 90119) (lf 828747553519894548) (lf 90119) (lf 90119)) (lf 62126769446957) (lf 794709) (lf 3522845)) (node (node (lf 9887652997285959254020) (lf 1099008061853302892) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 136901614297269) (lf 2007269) (lf 3506557)) (node (node (lf 963857191810515078) (lf 6789077440436839301140) (lf 963857191810515078) (lf 963857191810515078)) (lf 11953940561512800755716) (lf 9298240007368016167084) (lf 109961632350236)) (node (lf 127005875364007) (lf 7449747527) (lf 136905775538359) (lf 136352864600136))) (node (node (node (lf 2483200005) (lf 882795697320525860) (lf 2483200005) (lf 2483200005)) (lf 3691405331) (lf 1663131) (lf 3457327)) (node (node (lf 9961448981879698046982) (lf 7674512142180183867400) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1548443) (lf 1892551) (lf 109962706092076)) (node (node (lf 237595) (lf 7674674279463350894614) (lf 237595) (lf 237595)) (lf 117661167575174) (lf 62129856946225) (lf 7379481350381815316524)) (node (lf 11745468587) (lf 131955422757064) (lf 136905775554745) (lf 698134917183275016))) (node (node (node (lf 2617319431) (lf 1130504673351368752) (lf 2617319431) (lf 2617319431)) (lf 134702591025317) (lf 14832803997) (lf 3408193)) (node (node (lf 14161207443) (lf 7305793433487435923464) (lf 14161207443) (lf 14161207443)) (lf 8389107757) (lf 16712081609) (lf 1474612)) (node (node (lf 14966579351) (lf 8707745999584586399782) (lf 14966579351) (lf 14966579351)) (lf 13490512069) (lf 7986913395) (lf 7379517380278345973806)) (node (lf 103915728511141) (lf 134704470319301) (lf 8389599329) (lf 1071941932593037320))) (node (node (node (lf 1122313) (lf 1130538758749208632) (lf 1122313) (lf 1122313)) (lf 135801968418967) (lf 942181) (lf 3539291)) (node (node (lf 954862087049461892) (lf 8707745985290935238668) (lf 954862087049461892) (lf 954862087049461892)) (lf 12953575607) (lf 110016382146554406048989228) (lf 1736788)) (node (node (lf 1315106070263537668) (lf 9076861048134287851600) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 59928820162573) (lf 139104933028053) (lf 9150449850652492824628)) (node (lf 34637770711055) (lf 65426780905495) (lf 3178761) (lf 1071941932861472780)))) (node (node (node (node (lf 1204357) (lf 1062934734143586324) (lf 1204357) (lf 1204357)) (lf 1369155863667154988) (lf 991329) (lf 3178789)) (node (node (lf 95118293049477) (lf 1130538762238869612) (lf 95118293049477) (lf 95118293049477)) (lf 12953526453) (lf 15906676933) (lf 98966515908636)) (node (node (lf 7896026205551422750854) (lf 7674638249566820237332) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 112713432342661) (lf 1957999) (lf 7527046288075924013086)) (node (lf 1368229) (lf 7449862215) (lf 135805189939383) (lf 138552156323916))) (node (node (node (lf 10000343173) (lf 1130517866685792292) (lf 10000343173) (lf 10000343173)) (lf 16308953267) (lf 6241820749) (lf 3309873)) (node (node (lf 86871016292486) (lf 6789077433839769534472) (lf 86871016292486) (lf 86871016292486)) (lf 1564827) (lf 16040911015) (lf 1409068)) (node (node (lf 1269907) (lf 9076861016248450646038) (lf 1269907) (lf 1269907)) (lf 1646665) (lf 62129722499121) (lf 8855247897879028072492)) (node (lf 1417261) (lf 5839167571) (lf 1024123) (lf 738675560167014408))) (node (node (node (lf 4764917767) (lf 1062946279485440048) (lf 4764917767) (lf 4764917767)) (lf 9002857885867424759972) (lf 6510338079) (lf 3227973)) (node (node (lf 1946329107) (lf 7674737322161552801800) (lf 1946329107) (lf 1946329107)) (lf 12953559197) (lf 1117024664420122824) (lf 109964048269376)) (node (node (lf 12953313437) (lf 9076861030542101807152) (lf 12953313437) (lf 12953313437)) (lf 13490512009) (lf 16577880243) (lf 7527172397661583638574)) (node (lf 130303739076749) (lf 134704470204565) (lf 8389402689) (lf 1130538755527983112))) (node (node (node (lf 109960357789828) (lf 1130533261996294212) (lf 109960357789828) (lf 109960357789828)) (lf 9076653869361651925142) (lf 1925351) (lf 3309933)) (node (node (lf 5838725143) (lf 6789068429939049660430) (lf 5838725143) (lf 5838725143)) (lf 12819292319) (lf 139104127639725) (lf 136354475212896)) (node (lf 15369347237) (lf 130306155323595) (lf 139104664461525) (lf 9150449851752004452406)) (node (lf 105015105872015) (lf 135804116066455) (lf 3326217) (lf 747682759824424974)))) (node (node (node (node (lf 80273610948740) (lf 792718756635082774) (lf 80273610948740) (lf 80273610948740)) (lf 12953460911) (lf 1810643) (lf 3309861)) (node (node (lf 918820095354028164) (lf 7305550239107557474312) (lf 918820095354028164) (lf 918820095354028164)) (lf 499755) (lf 1892455) (lf 109961766567966)) (node (node (lf 3825393673) (lf 7674728321559367811092) (lf 3825393673) (lf 3825393673)) (lf 1026932878649892996) (lf 132507192058031) (lf 100066161770526)) (node (lf 1450149) (lf 5436448841) (lf 9150697582724241866934) (lf 131955757547606))) (node (node (node (lf 11074117765) (lf 792724804284579878) (lf 11074117765) (lf 11074117765)) (lf 31339638579237) (lf 6241755165) (lf 3359031)) (node (node (lf 783713206178758790) (lf 7674584199774221926408) (lf 783713206178758790) (lf 783713206178758790)) (lf 1400987) (lf 16712081639) (lf 112161863598126)) (node (node (lf 10478164998020038606860) (lf 7674728330355460833316) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 5436416071) (lf 16175194321) (lf 7527172396562072010796)) (node (lf 59926672416805) (lf 14430134419) (lf 8389566573) (lf 1130500272620437512))) (node (node (node (lf 11208302727) (lf 882806692436803640) (lf 11208302727) (lf 11208302727)) (lf 34638441930791) (lf 15101321431) (lf 3211591)) (node (node (lf 5704687637) (lf 9003074032256896827400) (lf 5704687637) (lf 5704687637)) (lf 12684992669) (lf 15906726091) (lf 117661166649416)) (node (node (lf 12886196380) (lf 8707755023276515573828) (lf 12886196380) (lf 12886196380)) (lf 936859236700815496) (lf 68727329169461) (lf 8855355985369596788782)) (node (lf 8707709976289488486540) (lf 1098995421161226388) (lf 7584096321) (lf 738675560435449868))) (node (node (node (lf 11476770955) (lf 1062958374113345606) (lf 11476770955) (lf 11476770955)) (lf 3825655861) (lf 1876069) (lf 3277173)) (node (node (lf 100615985488019) (lf 6789077437138304417806) (lf 100615985488019) (lf 100615985488019)) (lf 11806208975238779568176) (lf 139104396091597) (lf 1966192)) (node (lf 1324087980348203014) (lf 114912724033677) (lf 9298276040563618513076) (lf 116561118134336)) (node (lf 8781442908838841073806) (lf 1108003719927611542) (lf 3162383) (lf 891797947900542990)))) (node (node (node (node (lf 2483101701) (lf 1071941933532561430) (lf 2483101701) (lf 2483101701)) (lf 16174817457) (lf 1826971) (lf 3227943)) (node (node (lf 918828892453707908) (lf 6493920521460625080328) (lf 918828892453707908) (lf 918828892453707908)) (lf 94905178124558540946620442) (lf 7986798631) (lf 95669054717996)) (node (node (lf 172041) (lf 9076861015148939018260) (lf 172041) (lf 172041)) (lf 12027736550504451858438) (lf 131957436268718) (lf 131951999451166)) (node (lf 1450121) (lf 12396716473473078755400) (lf 8121147509) (lf 136355548954736))) (node (node (node (lf 13221798021) (lf 936839992360697894) (lf 13221798021) (lf 13221798021)) (lf 64325255864341) (lf 16980386013) (lf 3440955)) (node (node (lf 10134659219) (lf 8707655911099364409352) (lf 10134659219) (lf 10134659219)) (lf 4362575917) (lf 1974501) (lf 136351119769646)) (node (node (lf 1302559) (lf 8781587017975575740452) (lf 1302559) (lf 1302559)) (lf 44535120437257) (lf 16175177905) (lf 9150503889449974857772)) (node (lf 90673421238059478307651596) (lf 7852433477) (lf 1139548161054572732) (lf 891797947497889800))) (node (node (node (lf 13355835527) (lf 936849887965347896) (lf 13355835527) (lf 13355835527)) (lf 93696104730989123407855638) (lf 15101321425) (lf 3457359)) (node (node (lf 117110136348821) (lf 6789077436038792790028) (lf 117110136348821) (lf 117110136348821)) (lf 4362592287) (lf 68727060930637) (lf 131955086458956)) (node (node (lf 15033958556) (lf 9003074065242245660740) (lf 15033958556) (lf 15033958556)) (lf 128656552321162) (lf 136905641320661) (lf 136351119769646)) (node (lf 26941189316623) (lf 5839151175) (lf 3350935) (lf 882790748511567884))) (node (node (node (lf 7453250302387237781643) (lf 1062963871671484496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4362543157) (lf 7852564549) (lf 3187075)) (node (node (lf 118208171532423) (lf 7305793436785970806798) (lf 118208171532423) (lf 118208171532423)) (lf 869299194305118384) (lf 139104127590573) (lf 6641602571436743295004)) (node (lf 11745419399) (lf 8117504253868195217548) (lf 66528440148023) (lf 138551351017536)) (node (lf 1450033) (lf 712789) (lf 3391773) (lf 1130534357884059662))))) (node (node (node (node (node (lf 1161938600137375748) (lf 882790749048438804) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 1369129474381430828) (lf 696393) (lf 3408159)) (node (node (lf 9887797112474035109892) (lf 1108015258624950299) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 12953526455) (lf 1876165) (lf 3539325)) (node (node (lf 963870386419851410) (lf 7674521155976508391444) (lf 963870386419851410) (lf 963870386419851410)) (lf 11953940565910847266820) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 1035927981531652230) (lf 5436399631) (lf 136905775440087) (lf 138551887888456))) (node (node (node (lf 4630683653) (lf 891802896575283236) (lf 4630683653) (lf 4630683653)) (lf 12282405043) (lf 9224371956932425629850) (lf 3178801)) (node (node (lf 96217938911371) (lf 8707529810309797806088) (lf 96217938911371) (lf 96217938911371)) (lf 2056381) (lf 1892519) (lf 112161729380396)) (node (node (lf 253979) (lf 9076626829067826954262) (lf 253979) (lf 253979)) (lf 126457260597382) (lf 7584210993) (lf 7527055302971760164908)) (node (lf 11611234443) (lf 131956429430988) (lf 16712130745) (lf 698136016694919176))) (node (node (node (lf 4764803079) (lf 882802294390292528) (lf 4764803079) (lf 4764803079)) (lf 134702591025301) (lf 16980353229) (lf 3522881)) (node (node (lf 14161436819) (lf 7674728314962298044424) (lf 14161436819) (lf 14161436819)) (lf 8389107741) (lf 2040049) (lf 109963377180726)) (node (node (lf 14966579343) (lf 9076861025044543668262) (lf 14966579343) (lf 14966579343)) (lf 110514274869385) (lf 16577896691) (lf 100067235512366)) (node (lf 97318390243469) (lf 117112149942421) (lf 8389599297) (lf 1130534357481406472))) (node (node (node (lf 1188989884648439812) (lf 891820488761327684) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 135801968320663) (lf 1594336947366314084) (lf 3318163)) (node (node (lf 954862087519248516) (lf 8707800028486463782924) (lf 954862087519248516) (lf 954862087519248516)) (lf 12953575599) (lf 139104396091627) (lf 131955757547606)) (node (node (lf 10773348927599370608644) (lf 9076870070726705397868) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 59928551661581) (lf 139104933028021) (lf 105565196386356)) (node (lf 61026049777679) (lf 135804116164759) (lf 3211529) (lf 698139315632504846)))) (node (node (node (node (lf 1138823) (lf 1071941933398343700) (lf 1138823) (lf 1138823)) (lf 11879702701) (lf 991305) (lf 3195173)) (node (node (lf 112711552835717) (lf 8707493781512778776584) (lf 112711552835717) (lf 112711552835717)) (lf 136902151184565) (lf 15906676901) (lf 109961632350236)) (node (node (lf 1543675913) (lf 7674674278363839266836) (lf 1543675913) (lf 1543675913)) (lf 125908377247941) (lf 7584210991) (lf 7895981169550786134046)) (node (lf 1450151) (lf 7449665551) (lf 1117028513516142806) (lf 131955623329876))) (node (node (node (lf 11074084997) (lf 1062939682415673380) (lf 11074084997) (lf 11074084997)) (lf 16308920467) (lf 8389369941) (lf 3391797)) (node (node (lf 95667109314694) (lf 7231799291609604079624) (lf 95667109314694) (lf 95667109314694)) (lf 2056383) (lf 16577781959) (lf 100067235512366)) (node (node (lf 1269899) (lf 7674593222366639472676) (lf 1269899) (lf 1269899)) (lf 44535120453701) (lf 7583965233) (lf 9297969755648862617644)) (node (lf 26941055131685) (lf 14430150867) (lf 2072827) (lf 747682759421771784))) (node (node (node (lf 4765048839) (lf 1071953478740197424) (lf 4765048839) (lf 4765048839)) (lf 9002857885867424759956) (lf 778327) (lf 3293509)) (node (node (lf 46731190509587) (lf 8707754990291166740488) (lf 46731190509587) (lf 46731190509587)) (lf 16980123837) (lf 1925227) (lf 131954281152576)) (node (node (lf 15100797085) (lf 8707746009480191049784) (lf 15100797085) (lf 15100797085)) (lf 14027399365) (lf 16309182643) (lf 7896107279136445759534)) (node (lf 6936768500368374268044) (lf 1098999269653364932) (lf 8121098337) (lf 698136016963354636))) (node (node (node (lf 1138699) (lf 1071964473856475204) (lf 1138699) (lf 1138699)) (lf 9076626847213796245654) (lf 1990887) (lf 3285391)) (node (node (lf 5838921751) (lf 7674512145478718750734) (lf 5838921751) (lf 5838921751)) (lf 12819226783) (lf 130307900154029) (lf 1835104)) (node (lf 12148056197) (lf 112713566560397) (lf 139104664461493) (lf 8855401025763917086774)) (node (lf 131403384938639) (lf 1108007568553951430) (lf 3178765) (lf 792718756098211854)))) (node (node (node (node (lf 1089541) (lf 882790749182656534) (lf 1089541) (lf 1089541)) (lf 16174686383) (lf 1810587) (lf 3326245)) (node (node (lf 918828891447050372) (lf 8707502788712033533960) (lf 918828891447050372) (lf 918828891447050372)) (lf 516147) (lf 7449927751) (lf 112160789856286)) (node (node (lf 188425) (lf 7674737328758622568468) (lf 188425) (lf 188425)) (lf 1026937276696404100) (lf 131957436268774) (lf 8855355976573503766558)) (node (lf 1515685) (lf 6510223437) (lf 1117028512710705334) (lf 131956428636256))) (node (node (node (lf 13221601413) (lf 1130504672680280102) (lf 13221601413) (lf 13221601413)) (lf 64324987412517) (lf 8389369885) (lf 3424567)) (node (node (lf 1204243) (lf 8707601867903835865096) (lf 1204243) (lf 1204243)) (lf 2056363) (lf 16711999689) (lf 116559910174766)) (node (node (lf 10537312397) (lf 8707745998485074772004) (lf 10537312397) (lf 10537312397)) (lf 44535120453641) (lf 16175194289) (lf 109962706092076)) (node (lf 59926672416781) (lf 16309182611) (lf 114852565098911132447113276) (lf 828747552714588168))) (node (node (node (lf 13355786375) (lf 1130511270958104632) (lf 13355786375) (lf 13355786375)) (lf 31339772698647) (lf 14967038111) (lf 3293511)) (node (node (lf 46732801187861) (lf 9076861008551869251592) (lf 46732801187861) (lf 46732801187861)) (lf 16980091053) (lf 16040943819) (lf 131954818023496)) (node (node (lf 15033680028) (lf 8781541999571487998020) (lf 15033680028) (lf 15033680028)) (lf 630859) (lf 112434676557187077582389332) (lf 116559910174766)) (node (lf 8707709974640019669132) (lf 9003002017000365523092) (lf 3162371) (lf 747682759690207244))) (node (node (node (lf 13624254603) (lf 1071965573368102982) (lf 13624254603) (lf 13624254603)) (lf 66524279136309) (lf 7852630117) (lf 3252619)) (node (node (lf 118208171532435) (lf 7674584203072756809742) (lf 118208171532435) (lf 118208171532435)) (lf 12953575609) (lf 139104396091565) (lf 138555109113976)) (node (lf 1324114368627269638) (lf 130306155323533) (lf 9150688575524852891828) (lf 123158187999296)) (node (lf 8781505959783715651726) (lf 1108007568553853078) (lf 3244303) (lf 936833944174329870)))) (node (node (node (node (lf 4630585349) (lf 747687708499165220) (lf 4630585349) (lf 4630585349)) (lf 1080969475564880044) (lf 1728715) (lf 3309863)) (node (node (lf 1171471) (lf 6789068426640514777096) (lf 1171471) (lf 1171471)) (lf 1564861) (lf 6912794663) (lf 98967589650476)) (node (node (lf 466965) (lf 7674584207470803320854) (lf 466965) (lf 466965)) (lf 127008023060679) (lf 131957436235950) (lf 136350046027806)) (node (lf 1515657) (lf 123709085556937) (lf 991349) (lf 138554572243056))) (node (node (node (lf 7231862348606289805445) (lf 1062940781927301158) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 64324987297813) (lf 15101304989) (lf 3473723)) (node (node (lf 12013707411) (lf 7674674271766769500168) (lf 12013707411) (lf 12013707411)) (lf 4094074925) (lf 16711983305) (lf 1425454)) (node (node (lf 10551960982613777399830) (lf 9002947946860493013028) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4899512329) (lf 132507057660081) (lf 9298077842039919706156)) (node (lf 90673421238057828838834188) (lf 5704818709) (lf 1139548160517701820) (lf 936833943771676680))) (node (node (node (lf 11208417415) (lf 1062950677531951160) (lf 11208417415) (lf 11208417415)) (lf 101717107859607) (lf 15101305041) (lf 3244369)) (node (node (lf 810733704834072708) (lf 8707538819708075819020) (lf 810733704834072708) (lf 810733704834072708)) (lf 4228309039) (lf 68727060930605) (lf 138552156323916)) (node (node (lf 1351717) (lf 9076861041537218084932) (lf 1351717) (lf 1351717)) (lf 1679437) (lf 139104664576213) (lf 138550143057966)) (node (lf 61026184060967) (lf 7986667591) (lf 3482023) (lf 891797947766325260))) (node (node (node (lf 1155085) (lf 1071971070926241872) (lf 1155085) (lf 1155085)) (lf 8120639541) (lf 7852564517) (lf 3219847)) (node (node (lf 118209782210711) (lf 8781532962685419290638) (lf 118209782210711) (lf 118209782210711)) (lf 1613893) (lf 130307497500845) (lf 7527046286976412385308)) (node (lf 15503581351) (lf 8707854109071898132620) (lf 65428660084791) (lf 8855392028460266979400)) (node (lf 35737416622125) (lf 794711) (lf 3440925) (lf 738675560972320788))))))
set_option maxRecDepth 524288 in
private def p17115 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24fa23bc93b08f224d43fe893908ee14f625384a3028a24ba23bc047127611dc49f853d0bda190c32c849b1282099e2a382668a7b019c0908117023a005c4f98933123e242409b82470a15099e23185ed0bd6190c33386590c3e0c7450383db07c2099c497446780e602ba1dec3bd08ce12942cb81211266169c4a08191125e011424e83e90bd6199c30f817902ee045c08e825303b6247c48480db028623dc0ee81e7126224f429e85188b2f165c4a08121126606444978045093a0fa42f586670c3e05dc288c51103b612940cd893103be146449e466f893a19ba335c4d30a0d165e2528a03125e01141f485e70cfe192c09089330b2e28422bfc3450999119e1de8a03125e119c0a285438b4e27fa288c5310a7a20ac49e44cf8c3e282a233c9390906119c00b801f13e624d40a28379062a045c1f5891e88cf127c02380670bce17b42f5867f0c86199c33586590c3e0c74505817703b6150c4a0857f08ce133c288893d0a62128428d4543893e05dc0ed8542938b0f6c416c253021119ce2988996840f0bcc10345a18a8e16422a1c4a3140e11c42a184670a2224f42abc5310a35099e2ca8267123d0ef649d85a1140624bc022812112660fa42f3867f0ce6285c41685a70b52250449f85450b6a155c1dc83bd078224d44e28908905b179c33f864b1059285e2f3867f0c96166c416ca1713360d1449a801f060e0c141fb83bf0b2e0ee41b3893f12122504470824704b600cc4ed891e9057077c49843e9894a20b44158067022e047400b801f13e6247c4848935068a121c18b831506520ebc1e5836f07d2109a50bc0450bce17ac33f86670c96187c0bc849d1282266c1a289350b2f007c18383f7077e165c49f8247121127161a28487138928562fe8606942712941948595068a151c49a8a0f127d284649a8345064d272e4e5864a941f007c1fb4597803e0c1c1fb83b9127e12142cb4a0b893e05e2502c2f30415168650285a11266282c0c8892e941724e40a28a010b4224cc5058a0d833624c2505c5a11266098424f8047023a100c484831d01b6195c0a1866711ee187c504c1dd02ed281e24f8179063a094c1ed8594940b24ec4ff8a03125e28140a2465383b602d20a2c939093e011c4a0849b0cae194c333867d0c3e17940bc806704a6096c08e8017003e27cc48f8909126a04dc05e80db013a04240a283c707dd28162d386d90992066c378852b1261280e0c889fe9403045c48f49ff824224ca4fec1370066027224dc49b07be0c724f8c115123d000e333861e8003017c49780611272127c02c88f7000600040ee85f702ee04f431086430cb20c741ed83df020e09844a043eb8036242405e801f126a27cc00b882d105604dc07083c707960c2c04a8077084e0fac4f849fb83be05da1fbc47d077a0c1a1fac3f508320fda4cac063132927e61d783f293ef00cc09b89d893eb0bec0aa49f3803a006447043e589360f9418e49f1828a277a138c6670bd509be13782a904e117de0ee8177014a187433b85f693df0034004810293db002408245a58a8e16942ca49eb80ba0c9a085c34f090e1332083c10b0022041a285c0bd01bd1426285846b0a110e0e1cf843b0705188e338862293d30f1c213451989a614624f3c073012527962a3857493c70bb4177818693c30bac13449df817a04124eec0230372058a4edc0bd01c9165e2a385768b27164c23785968c6f19ec31b49d980e602524ebc12f025202522a8c3b10aa1275603980ac8ceb069c00a466f84b205e2309c6130cde19d24e9c2a5056a073a4e8c03b01c1273e2568472939b14742f2460f80ce183c4e5c67f0bcd18ae33b862a8c4f19f431349c980ce194c33e85e4935b00444d649c7834a07c24e2c03b062d270e33e86529383105c212837c937f014c03649bd83e2146a4ddc5b10a92109a2b8c5710b79027605e80e081330264005809c9373049c17080eb027d050609382e3014605024dbc56d0abe11ca2dfc7770f2e172c3cd4447888e16fa073c5af0b7a16fc2a3848b08e5038e071800d01cd26d601d83128bb7001c2ed85d89367135c1ae43c9890e0c421e2c3c50792109a4d8c2cd02ad26be08289ad802602b24d5c22d057126a61a484a50651269e113826a934b00f400a49a3875e109a3fec34513351fee3fe87fb084d2686249803d0629193e333864e933f19fc307499d8692266e2528326933302fc15c4617828626622eec5dd0c2d01f6097807c896712ac25981f28c1705ac00a410d802604322efc5df0c15266605680130205265e2698516932b12cc19349938186040a06dc0bd0205036606d80d9002926460988156865712cc195463388760e7c1be45f38cee17ca2f1c5e30c65263e2d785be8cbb19fc32545df8bbe19724c6c21505f9262e32786670c2918c616589708bff18c433d85fe931304ac09780ac930f134c2824985834a07ca4c1c4a30999260623784710a2d25fe234846b0a2d25f62f0868492e306940ea46d792e21b5a4bdc0590159191632285fd8d0617f24bcc16905a2073a4bbc2410c8a18be341862e92eb01841934973824a10dc0994971840a1a924b7c0a30d29147e24883168a3b19f430c40b38a3a11b428f40b18162003c05946478bc6191a312c6710c4925b61d783d28d031a0c3404603854209aa2f0c5e10c0525ae26c82b5084d) (ReplayFast.packedGroup 6 0xcb4503826711ae24d448e8033032e250c324895f0682121c5014649926a2474240816502c608cc0d68648940f099c46b801d032e250a501c66312c9277624c84e4847708ec4ee4a0180c2266a4ffc2670672235a4f9c95313e3099c09088d693d30d7c4efc481060924e6252893893bb11fc0b249c58902199a26cc35909b125ae1df88289283099c46b819b125d24fe49a891c927b126402281e700ce24ee4e6817692730d244f5493584ce047446b493384ce235c0c8892f8242254a48fc99d12c91bb61a283148dd311640ae4655804606cc0b14027804e08e40b245f7805212044988239069b19442ee816484cf06744a6834d12c606644a18267002e00c4016802b12be24744748331077e06cc41442678dda014c2fb86ed069a258c0cc894300a6099c240891e84cf250c133892f0caa257c05e8029123a24c432885dd02ca08e43744267928608cc1334931877e0c1a133c05300da064c1a98351128e25944af804f093e0e1c014890102ca099c306465580a624c430d86550326251c027849f11ee271418e493180a61974498891f923e257a498c029060e0ee41df80e5123924be029891f86a201b2133c9c304ce0f6c18e434d8dda014c0ce894d069a005c018802f005a00ac4af8943123a23a41df81b313360cb4414434d8dda0d344df4909826e055a416c3e1066a0c72414c48102c6262c18346ed925a0464374c19f12a51b6615581d486970d2c036446783d6119a33cc029060e05941dc867884cf147413388f7002620b233dc0270cf5099e24f804f0a3a099c0bb43f98dd21bb41fc86e28d131664341c3b70a9a03220a2c3b90466038a026c04d028919fe2ad84728cfb0b9417e41ab835611ca330c4a90cc119ee1df83028cef10f42dc451f8872109a139c29f04e5106620c8460879b0f3428f4671904e20a4213466786c60c121b7c07706de26ca332c2f30c4d19864c0858e8cbf12844cb465b809e281a324c0330db1185e02c86168c8716cc4b544d18a4a1342272c0451411012e02584e487cb013c1f243d5809e0f522b8c5af0ae104ce09281328b6f16b42db4135824a04d209fc127027d181632486048bdb190c2f646578cce195a31fc6710cb502ee33d80ba8baf1a0c2eb46358d1218d231ec6770cbd17c633f85f0800f19f400344138cca104a31dc66108250a7631e829c8bf318fc14e45d78c760a7205dc5f90175001e2eb800691ef013c50543eb86720faa2a8c5b10aa1238623d89dc888f16bc223414188a60502064c12d019104ee094813a89b316cc26c45bd8b5e16f22ddc5af0b7516e62d785b8829704ac0a545c18b5e1702194c4af0651198e1ba831483b30ebc1f741d383a60a8c0ec464188260a743208662916b12bc193482b80ae01b236cc13701be004c04946c189560c9a334c4d30a05119624684648c8319a4320467984660392310c6430c411916028806c899f191417a43ed879627a2195c0630655000626784a500020cb41f68639116917ae2f582090cce18b22ecc4a50bb10fb626784a500020cb408b8975123d0ca603083ed065118e602b83268bb30cb419344cf8c7222d40cf8639116a24cc2ec84ce8c970bc40aa463992720ce400045f58cfa17d2268c1b708f20d9c26846198b020822267c4cf127117de196806c899f00041968331126a0ce426788b4820b050c08244cf806201b2001c6890c720a72000c0030002015c45a806114010fa625283e88003000c267819f000116d62da873e8003000c49c85f7125e127c45a84cf0c96283402c88f70082282430c867d0bca0004033464b940222d22fbc191099f133c49985d980a6046448f44cf9266048445a43d98906134c298850687ab095c505414587c20c72001c145116a000c252834d064d01d62c5826e8007051445a8003033e132c03a43bd87aa10541ec40759266047c484806f805a01b2010c58b07e9000e0a288b5033e24e44998193033a24bc498804f093e17640358119023e247c48480bd0006005403788e1004223dc0a184cf01b60ef432b406f80de24c4497813700e601d447b81dd0bee1af409e81f105ce0552001c49f009e09ec2018a0b00060c722ecc9330db201b413d828104fe00b432586c6816f107c20d83ee8043127c02781dd00e205dc2fb861b0c4204f433f86430bb2196418e83db13be041448480b70042001a325c6c10d9a089c164824a8c4f05dc10585818c4e18622bfc2a303e1150e015806c821b043405544e588c6095c0bc4465806e1192268c4d109c914f609b81548a23050c05644cf863a0f6c4d743e584b60f9450580038006195a23bc483006e0d14232c37906290fa6243857e877b199c12984ce84cf076c0574145877a119423182670b3611dc4a08a03125e011409089330b52051449f84a507d211f42f689350c860d1433c832907b6160223bc54304cd0fae023849a84cf118c23b826707d62504501892f008a0fa42f586670c3e05e40bb82590a2224ca23ac54b05710fae231847704ce280c497804507d2179c2f5867f0cce192c30f817902ee094c2888a1312660fb44f842678a7a099c0a28a03125d099e49c8477140624bc090893304ce24d40238475033624c44158067022e005c4f9891f06f20fac18a482b88c617ac333861f02ee076c0ef893d0b2f14c428c4267808e007c23e806704ce)) (q (ReplayFast.packedGroup 6 0x112c1d641f583f20aac0fa446782f609ba227c43d131d0fde1da80c887bb0b3c4c7425f84be017c06d40bf8a9a02fa1e5c1a3040206f21d6c2d9131d0a5e14b824086d30d5c1b443a98ace16f21c8c4f309d211ca11ac2d704690e36113824e86df0b5c21e85bc853b18dc3044235887a08d2133c491062909561d783f0846f0d5c1c8423589ee263a0f4c0d1026506fe17381f6836308dc0df41878c7e18020a4c35d084d05160bd81f08287120432a40e9890a121c4ae404b81d2012c0a1808712c6051424f8186828b099c46b838d089e0eb41d480e90096050c0438963053a027c2868887111601640f485e70bca267c28e816302ca052415f894d031e066c233894712a623a447b8177046a06c412a8144829303a40258143010e258c0f485e50a3a0f2c2f3899f0cba24d448e80bd00b2113c1fb83ad07520a7413388d7111a22241dd88e900e600cc05a814912ce00cc243836f07b9113e49a891d075a050c240847f12be0f344b441e987ee0ea414e81e887ef03a40258143010e27fc4b143dd87da0c5a0a1c32d053a099c46b814300ce0ea613388d7140e24ba0a1c3a9068a258c2f2851d0796270c1a78965065a0a7402589f112a606444a3849f11ee20b40a143cb853a012c07481db03de251c1e3c49f02ed050e18e814312590eee307865487530ea44af414384a60f6c0a143a984ce235c00f832d053a07a42f3865d133e0ea41d6c943032e27ca1d4c26711ae007c19683f712d2132426584c301d212040b2830704660ee44c08576853b099c2f788d6817f02fc11841438286043602c810c844b03bc47b41e984ce019c46b414583d218942fc40bb893e007402280670bce179432e899f0a3a270c182830702c6059447b8177063a0d5c1d683bb057e088c16f81a3089e1902043c05d0d81012e499894704ce235c4808043044a02ec4af801f00ce179428e8087141225340cd804a810f012c112826711ae240402180bb12be007c03385e7133e197449f8463060e0ee40cb894302ca08cc071819b129a195409b88e88097089413388d71202010c05d895f003e019c2f3865d127e24cc4a3829d0096118c24f8307060a258c1dc806113fa23a41b1891e8097012c112826711ae240402180bb12be007c03385e50a3a179c4cf8933128e03a45048177129a076c0438144853b19244a941458a6e279a043c22504ce235c48080430176257c00f80670bca1474499894708c612045048943032a2532025c9530096089413388d71202010c05d895f003e019c2f4862b0bce17c449f80e9026204dc0a988e900e2021c1af836312ca0e9c29c89fb1299012e112826711ae240402180bb12be007c03385e7133e197449f804b0072250c2408307028a0592025c22504ce235c48080430176257c00f80670bce267c32e893f0096045449680bd013a19e41dc8943060e092423e89688097089413388d71202010c05d895f003e019c2f2851d0bce197449f8933128e038c28583b9125a012c183422584ce235c05d8a0a83cb01c40ba80a503c703c42ed40bb817623a4480826711ae08e44b2838712c60d144cd8061071902ee48083a912c602ec1a7838712c902ee49f826711ae0ea44b183391266251c24f8487120201c400c803b0196010c443888b062a0d7c28885e70bca17c42ed851d13860224043817711ee013418e82c303c6079411283dd01760a721d4c487127e03a4250803b068a0c5c1e383a90836266c191806107e50ea649f848700760d1418b83cb0dda03a4250807f111a22241bf83ed0a6a0c8c22a83a89263006c19f893093f7148c49989471202077450249e7843e06540d68163128500f6249803c93c714d408549b388b60e724b3c95f0cf3120433c454b8572152c118494180ee26ca331c62b041119264968267022a235a31dc47108d615da288c0190086019a01ec03d062d0e3608b892c869b00cc09b89fd0a160ee4119834d060d090e12180de871701642884239890e0d3c1c640e984ce235c07489630672259c0748963092e099c46b8047128225341c5895f090e08e44a381df070a05dc4b2861f069e09c41c68067003223a211cc38b12be259c074896304ce235c0238941031a08e41c289648473121c1a7838d11d2253413388d71286007403385e7133e06cc32a816108fe06444b48953047224741e6c03b07990e3601b86628717259c0748963092e099c46b804712822534443888b003e019c1c5838d070a179c2f2865d133e14744e189dd063a251c0c68943090219541838305085a0eb41b4863f0c7503a613388d701d217be02281879266251a074c93f0bde24e44b2805d04ce235c0c380e9003e1ff44af418784ce0d0446b40e9928225344b385ef1272259402e826711ae019c2f385e50bd2197428e862b13ba251c0c388e900e600cc0748015017a24b20c3c99b068a257c4e2818d128503a60748967128225344ee89470bde01742528073006619240c380150456064413689e30169277624c89fa8c9300cc4a0894d12ce17bc49c89650a52076c10481ad026e279a2f7c941129a259c13388d7120227c44a985ef0a3a27740c889468bdf27c44a98a0704ce235c4a0894d008617942f7860d00ce19244748071127e1924474832d04ce235c5018a0b867e257a501ca07090e00ec0cb831512860d7c0d980888c93) (ReplayFast.packedGroup 6 0x14ec0b78039039e2084240823d0bce19744cf8a0f060a0c1c0b1816510a20d7c04183b90466141c238857709961c1211ec12d083a108c09585110fde048408b89391086205408280db04c20fba0b7c16f019b06e44238417084600b440183d1077e064c42782b5055a20d40f986c10fde079c35b403f807e05ac28340818c8202040668847037300c43d9803b0215033604087d9109a190406681b9104200bc01c816f8f66042e08e8802819b105c21282ff070202043ec884d06ce190415282b503aa033401780390f66200c08581678236210a085c10b100609142ba87288217200c17f8417084621441eb83c2819b105c21282ff070202043ec884d06ce11e43208017054a0ad40ea80cd0f6620841b3847911c218543278305065a0ccc4cd8848819b208409486ff002e00b440180d10252059c30a864f04a20c22040c641054a0ad40ea8425082e02043f1810b070221ac06687c1005e06d40b7823d04ee0d4c43e427786c61a9a11ec87506621a920b7c0810c8203343e0802f105e042c4358017036a00b440685d912d503360408641021621ac00b87e302de20bc01c80cc82df050c30a827102de21d4023833300cd05be0a186150c9e09c42ec8511138a1fe449c887c821700c43e0803b019b047440640818c820a9415a81d5084a105c2688081019a06dc0b78031070208f41a9810a847b105c0188425070208f4066425181a61bfa11ec031036e042c106c535074905be15282b503aa19042688081019a06dc11e816e811301c4044416f836e0a9415a81d5084a107420b837f0f7e0d94230845b0e75042e1b086a6819b109420b87a5006200bc0168381036a03341b087d10fba105c21183d1077e1ce2066c7d10fba105c21183530a6a26743ef83d10a560cc41df877e8103020408587df0c82005c096812f133a1f8429680cd134a1f741b08479067a0c14326863d1365033604087e10a5a190400b8129025606d43ea847b019a1844315864b0419042e040864113121f3c19c8017008e019c2f385e5133e1474085818d0fae127c504410b8faa11ec066c1b502c61f52040c1b709a2190400b82a5056a07542128129082e0ac4085815f08f61954306816f0cda0dfc13b804707760ccc19b8869110200ec128880b047e1bf43948081019a001a13bc425082e0dfc23d86550c2217cc30681b7002e0a9415a81d50e4e0cb413b801702521a9c345836506c2020401d8007019a202a13bc005008602241b282768e4f11ec32a861504e218442f981b707761444002808906ca0d843fb8873068a021a336c10b08f6195430a827109a2190400b812f0256267433683bb0a22011c02287f5104620ea336c16f06720a940db82b503aa21e40af82a5082e0ac4211833f10ce00ec128880907a608fc1e0872a82df11ec32a86110be612840db8017090a05bc044800500e20eec196866d0a6a13342d483390242216404387f08cdb06dc15282b503aa109420b837f0d4d16d619c834110e505be00b82a5056a07540b7803b06ca06dc11e811d101509de3fb808710e508f629a852b0e8105be1b3848508f612840db82a5055a0d8429a816f099a16a417e88550a560bcc399416f865a0d241dd804710cd042e26881b70c820a9415a81d5084a04b420b812f0cda042c4d28039091205bc0cb8381047a09dc1b388550236201a13bc2a5082e263c13b45758252034437f427782521bfc39480d10e520ab41588807100a16d439e857504ee151c13587308b6b132c19f8734847b105c2128381054a04a421185c107ae08f439486ff0e7e1ce42aa80d7102108f61b3836110aa21c44038535047a1cb426e872e821706dc0328017054a0ad40ea84170846207c0d080450216170441985b506be0d9c4468825099600ec1e983c88b6b109420b85b5070200ec08e87fe821706dc24285a9111a1c9c250853502161334412832d08f20c1446bc9cb00cd2236250836706ca20944f1800087870f0c39c466d831a19b2445c12f0256208e0f780b48e4f0a9415a81d5084a105c1bf800106ca1a9a268c2b5055a13444c481f68cdb0644090882289a313440da82a5056a0754356462582421f6a30dc1e10411149605a87fa89a30a9415a81d5084a04b420b812f134a0e04268886f0fca0d9c0db86a689a3105c212812f025a26941c08641054a0ad40ea8525007200bc097812d134a005c0b7861b036e13443dd88070c4a20e42c0c1df09320114104858102ed1896097812d134a062408d885489a306dc094836708f2134439386ff0e5219b40ef864f0612035c0c688008c3700e4017812f025a26943ee87a50fa211e430d86250fad186e0ef8499008a05dc30d865d126106d644581b50fc5222e0d981b7105d221e44381e103ba2102443c425083a105c21187ed03be1fea360c12f025602d22fcc3870bf119e64e6806686c319e41b283610fb919e63f0836710d119ae28d8649931207c2320c12d025e00520dac1b50fa9189601780390f4a1f4408d81890fb517e64c487ce8ae3110c16985708bdf020c09a456f85b2112c261898f0ab614e207ec5b309ae109a07bc0f701fa00522b0c3af07a110a621483688a7313c42738472883715842b78472852b11bc23485768383107c20d83f28377070414a81ba8a1b14cc33544e9888a1594261c2d90b790eb64a0842683f3))) (q (q (ReplayFast.packedGroup 6 0x4bc09581b904060014439808510fe11ec0f980b5071e1fda042c08109a614c4250851b056a0ab4324808103720ad41528085031a073a042c53109a6120c1ec85050c2a2702002c2610406001401383630a49009e12f8866800b0984186837d07320e54013835f0406020421282b5025a0a9420e8417084604bc4d281cf07b214342ee867110ee06cc2ba86290c5a17c44cf827102c2019c0028085002a034401d88088bbb109420e8417084604bc0958047070a0e1c41887fb036602d403381db0bd5143628687de86fb04b40978277134a08f2186c26106be080c04082b5025a0a9409787a50f7a0d8c3dd89a5039e0f642ee4261810206e41018425025a105c0978261061a1eb44d2837d0bf20f64096812f0c1517e62ee87bc861b098410187bd061a17761c287c4861b0a9415a815f039e02040dc8483025a04bc269853109420f6428289c10c2a09141868014848b0a9420b84cd048a0682130c1b9040616d41304575825e04ac294861b0412194c3fa426184060984292c5f90fbd14361c287e484c3009c0dc82030102109415a82a5082e0064130815f0836073c286837d10ce0f641c2886e8a1b143413082a5056a057c0e786a7025a04bc00a82a5056a057c0e7830d0d4909861018425083a105c211852504c219c2292c50d0032009c0dc8081040610940968417025e26941be8575031a20ec02280670bce17942f8851d011227742924575808e10940dc8417025e04b44d2837d0a1a00640408067070a179c2f880890a4b0634096812f0a4a182c1ec4525884a0ad420e82ad082e108c097812b03e61492286c50d0bca147401381b30372020410185750bba1844130c38704c11856250812d054a105c09789cf002a0c3424684cc8c230e140d68425025a107420b8423025e26941be83d9070e26243fd45dd836606b4212812d082e04bc41389a506fa0f6443b89dd0bb3063441d4575840615d2286c0270366080c2868575808e011441d818d104d14b642c811b1011143600c8066860720c40cb8860819f19742ed80cf0605106e19e841a8407080c23dc19108f5134619f834110d111ee0dc8159854a0ab417e8417083a1184094812b02b10d960908854840717640dc8425025a105c097847b040626941be83648407020423d853109a6009c0dc8483084a0ad41528417039e080c1be850688f711ec3d781b90f7e1e9401382b5025a0a94156812f03e61f140ef8529093626941a281cf0f5a06cc392449b8f7e1e94212841706fa1eec1b1874d09921d5223dc0270372109420b847b0fae0114268849b06fa08f403385e50a3a27741b287e48937134423d87d7008a009c096812f134a0d1424d82770fca019c4e689dc89a311ec0dc83410fc111ee2ec847a89370a9415a812f025a26940e7802701020ab4298808707d207c40d0829103fd0d960408483056a04b4152812f06c911ee01381b90102120c21282b5025a0a9420b812f0ffa0df423d836589a614c41b28506891b156c2de447b803204b409783fb002a00e423d804500ce179c2f2865d0a3a277443f886f101e0d8c33d447b87f604bc0968015007211e608e880087f700641fd883d1072207c20dc143131627121fdc019008a019c2f385e5133e14744ee8831028621ba101c3450a620fa40d0829104050fe6420883b07730e3c3f643658c16073a1b0c1f30d8108f600c801f0fb9080e36b86cc84030a9415682fc83ff08f40ff86a304021b3a0ffc1ff04061aa211ec69d0d76081435841b9825e04ac056823d004e0ad415681f70372064444386be86131edc15282ad05fa149c1798748848b16a42de423d804e0204269853306ca0914241850d06be0d840c6823d0f4a1eb43dd81b30286008c30885f30112222c3d3423d8102134c2998361031a26741228277060e08f213bc01d00321f5211ec12f02560204241850d09a614cc1b080ad031a0d7c122802704ee011c11e88250fba06cc03387f30bce17c4044423d84ee011c04084830a1a0d7c1228425061218cc26580670bce179432e89c3060a0c0c23183b9047a0f6c1fd83f88613020426985330906141425082a5082e13342de867f0a0909de04084830a1a0d7c2698533133a128412288670fbe09dc32883050902209c0c6830884ef17b413b85110d821fd21ebc41b0b790f0e02389c907d50d9e299851886cb020415282b5039e063429984d306c31284184c2b5055a19aa183c33f0672219a13bc0190a22019c3fa804503de20ea122c48d048909864c487ea84bf0e1c4c487f284a300ec285424586e6143211ec047063908ce0968129007203820dcc2a502520ab409582fd02a905be423884b019b12341b98314804f04b40978027002900fe2b285bc805f0cfc2f385e50cba270c50783eb10a2168c42940278372211c00b808109060ad415280cd0a62134c01f87b3005e00b40e788211006141c24083bf06be0c2432885dd033e009c421403f819a1284040848309a611cc29881b9108e1f6419f803f133a2124085811d047a200a085c047067e179c2f2865d1386283c24d88510a8e214a01fc065108e1f6442589c1046600fa066c1b9108e1f6406687b302de212c0858233867e005c09580391042271432885ed00ce048408b80451086205412f883482df06e442380cd0f660cfc00b808109061f6415a82a50252) (ReplayFast.packedGroup 6 0x20bc24080e9033605c2074c07f00120dec41f882f00c2206c02e87f900820ad4152884d03a2077407487e300e21954003860c81d301fc0048129025e024a067c07f00c203a205ac07f00ae0cc443a40a1806e0dd44eb407f80d621f40968129025e04ac4ce807f10ea1f0402380b5047221ac199801f13121fe41c788830a6a0e941af8067002a1a3c34a85e700660284067880c816b01ac43e807f0f82267443a804702561f8c040818f107e127c4c487f9016a02964b780a4817301ac43e823910d61204094812f012600cc498880c816b0ce43e0807f856a0a94094812f0332067400281d10056024a035c0b5033a0e4c03587e300fe0ad415281b6816b01ac3f180b5006e07ac3fc807f105e1f0400e804302ea02e41bd883f035e217c0868067127a179c2f28883133e147429b823b0cde0fa444285a3111106be0cd8174817302e443a41758f820d04097806b0fc602d401b8129056a01fc15281d101360d7c417884d03d61fe4021801d0f46048c15680670bce17942f4899f0a3a18ac31e80b910ea14bc1ce837b107e07c450481dd08c605d41058209068a059411182bd05b606bc3808003085617ec09a437b825a04bc0318014817307ac05c43618056025205ac393082e10941bd886b03d61fe403f882f00d61f8c05a89d7035a00ac3e0833d00860ca624080290c1e058a0f5c36106522134095837d03d602c21bec875070a220a1b0c06b0fc60e4c194884d016a04bc095805d041e02aa194c07f00d61f8c1c982b5054a07f40dbc1d1016b10940948417025e0264049803706f501fe03587e3072610940968417025e00d403f80b5036e206a05ac0b510ea02e402881c7822e1f020dbc0b510ea016405cc3870ff102d602080b9016a20fc03587e3006a0e4c2128129082e04bc02b805d00c21f043fc881b036e21ac1bd801f0136071c42681dd00ce179428e817504ae065c42f41b780c2017405c80b510361fe441f82b5055a0ac41a28195032e21340f8885f04d2077412b87448173066408640b5816a015402f87c1103606240b840b580d61f8c09780350726105c212812d00ff26941bd89d680d702d405c87c100d61fe403f81b7032a02020dbc05901d3065c0db40b580d61fe403f80b5107e063c02d8004816b20bc074886b06520ad403f82a503ae02d2194c0b9021b0d043e040b581721f04022801900d61fe41c98425082e01fc1bf812900ce179428e89c3016a04ac1a28875093e23dc416831d02ee094c40d83db03b60432074c0b90f82006419e841b138a2134328818f0bda20fc0228066817301ac1b087f880d704b409780b90f820e241c3888310ea12ac02b832700d6005205cc07f017203a40028063070e21d20bcc117103503a60c780b9868201c4021883f02f2206c00c85110bce179432e899f000e0e1c0ee8875109a176c05c819b101a217c0748195105d03a61c98425082e01fc1bf89c5047621ac074803b0dd905e641f801900860d0428885e70bca19741c38875065214740bc825306f90ca6231849d11120ca41a2866710d50df6096812b070e21d40308102814b24ec28840078bea14740ba80a501e2001a1b3c1dd0d690d860288988861b212c43f89dd10790986101838904b70e1c43b420787121f92101c425083a105c21187f70ff60e143fa41b7903605c608a885e813f001404f87a700b61ebc02c87ab0406065c3db82570f4a1ecc0b887c1036e0a9415a81d505620ab413486a08407001404f87a700b605c402087c10f4a01743de87af093e1eb4470860d0a3a080a0b8c7b304b605c429387c482e3134c250825b0a46120c002809f0f4e01643d5805b0f5e01743de82b5054a105c0b88197039e1414122832d07ca039c3e5417189a61284241805b0f66155c0d08171035a01643d5805d0f7a016c3d787b707aa187431581db040d05c62698009054a105c28283d702e1096e002809f0f4e01743de805b0f5e127c02c87ab0f4a1ecc020841d055a0ac4211825b03661eb40cb87b704d2095c130853107e20f843b742618f5e1ecc3e281df0cc9096e002809f0f4e01643d5805b0f5e01743de87b30082107421182430f8a14c41f883e10dcd090e0ef861913b9027e3d9800504861ef403187af03ba0ab404f82b503e21e94152825b03aa1f040db869c84b7096c298853b0f8a0e243df425b84861ef425287b3000a018c3d781dd055a027c15a81f104b60cb41a483450a321efc24d85290f89096e130848304861ef425287b3000a018c3d781dd00c21eac156809f056a07c402082a5099a0c343db81970b4e0a2c0e787cb04b61c8a186c1dd0f56095c0ba861d0c56081a130c2430f7a1ecc00280630f5e077403087ab055a027c15a81f10f4a0ac40d987ad032e1edc13482570d5d097e0c887b68487090c1c387be8487001412187af00be1eac1f0841d08460c641f887a50f660ad4152812b04be076c0f087c504c207543e081b701461c3a130c4ad06cd097e12187af04be05f4002425f800a017c3d583e1083a108c18c83f10d71090e04f8173055a0ad40f88387071e1efc3e285350165006e0968129003609dc12187d0840704ac0bb81db016106e608b8814800b0a940028129055a04ac0aa819f05f90586212841d082e108c3ef81b30ce102d6369868f01061a92042c2b5055a0d82002c2b5055a)) (q (ReplayFast.packedGroup 6 0x207c1948838800f00040178017009a120c0028007008e00641bd805d0dda01c44e983d907f6081c3e74019802e00bc0008005000e010402687df0032019c2f2851d010a016c41d89dd036a21da042c0a104c101c600b802f0002001400380470082013424182b5055a0dec030805d0dda07c411e80670bce065c03880a50fa501c615882ad04d204ac042883910261fb41b180710d2e078c3644085816a045440b80850fd102d642a87f1010b0d8c1b34007808221cc1bd806100ba2064003811510b9011e002802f002e013415a82ad010a011c252837b00ba07c43598597110d011e0028041000200bc02687df036a006403385e50a3a011a042c9c106be00140208001005e0d143ef801900ce17a431e852f1365011e020887713ba20ec02d82608003000400c804704ee065c3124047809a005c000801d003e011c0918824808f013400b8129025e033a013c01d003e04a409780cd047a20941bb80b48003005c026808500c600040428319005e009c023820304c20e3c43f40478256016c4ea4027856a0ab409581f301620c64101826102ea20f2000c085009a120c2698531094202ec281850506ee06b40e68001009a0de41bb84a10a62134c28d81db008e05f40134047809a0de402380670652179441c851d078d0006023800100ce179428e83870a361fac0ed81ef078e207a05dc04d010a005c05d4027808e0c64194802710d102ee094812f012a14040494085809a06d404240a18942134c29882b5055a26f4250853109a602840024085808e019c2f2851d000a00bc05d808500be042c23184970fca20741dd81150605042e02380670bca270c18e810b07c22072085c38f07c21fa205dc04700ce17944e1851d000a016c02c80bb063a042c4ee83e11025042e02380670bca270c002805b01760c7402c851d1082089440e40bb892e127c420408586320fe444383c6805f00bc425804d010a21241c281b5109d00be0268017010a212405d80cd108e018c00f8849008e1074211800500ce0f0c2f2802f0216214c28e89c30946196c41a818100be0fc42ca40cd869e033205dc32d06660cdc0b74085810a01840dc4085802e1902032c35f0175005e0048005006e0194423833f0012001401980651006005c0c88166802f019404288490012001400b804d106a0434427893d01d21fba086c4a50ce50216004800500660194401804d0236210c0c881b5109e0214047c38f0fdd0196004800500660434032808f02e6064429681af023600240028033101e0e3c3f341af90c20e3c3f84173801203a4002408f80ca129c339804c80cb0194086804d036a002441d8841010a0ee2032c10d0012001401b804d02e601141838065011e021444381af0bca14744ee8177093e21da0d7c01700cd023e29d865e80cb00240028037021a0c1c0b98035009a120c03281af06aa134c29884a1048a023a0dac5310cbd06be0b98017001202141018175808a05cc03385e50a3a277412d830c821b00240028065009a05d40b98171008a00d40198037002e0134268810d023a1ffc03383290bce17940d6865d0a3a277c4ee835f07b2203a047c503011e14120bac11d02e905e606a80d30d1905d6004800502ea00cc0908191100905d60048005006611e20b8c4a50012001401a8483025a1074211812b0a760d244d484cd0342169c145810307e5058e01a801482470de44eb410d823a201a078c063009903a609589d4819f073404940bb835a026a05cc4250252107420b8423025e19c44338379016b073404d40a5822a1f6a050c17d0a3502061a180cc80ff12644ee817703ce1fba00dc4d3095614cc28d40078fee20643f0883d0036006403881dd000d006e0338511003501ae0e483770131018e1bb89d6809b0134035887d00c60d4c3e0406382f20134040806310ea011c435807f105e1204014832d0f46048c05d8067065220fc2f381ad00be19740c780b900090206031886b00fe20bc2408029009a0cb4094812b023a203408b81211036217c0aa8061069a0bec040407f809a01ac43e83530f82065c074406380d621f41a7804d809a01fc050881b00a6018403140a1838e04640cf885e80c721d419c87c0809b01fc052805f1036016c3fc80630f820134435804100d621f409580a10fc6006428880710d2a179c0c085db01e21b1a052c0630f8201fc05287f900b205e2052c83f00c61f04095804d10d601fc020806b10fa02d440d806110ea127c05080a50fc502d605a883e800f001c2f240b580c61f04026886b00fe0104035887d025602843f180190a2201c42f2896f000d018e03f841d08460432026c07f02e201543e0801f019e213405a804100120ad41528129025e019c2f3865d133e0134231830506be063441781d102c6026c0da404d80fe05c40318875016a01543e0801f0082019c2f289c300be013440d4171819e02d403f81710f82007c0d7884d107e1f040ba8874835f033c426883f016a01fc15a82ad00ba1fe40f881dd0d6505d6020849f022e206c02c87f90cf213920b8c83f019e213405a807f056a1074156842300a2015c02987f903e221d440d83f103ba0f843a740cf816a01fc20e8423019e1f04086c05700a621d440d83f107c21b52067c0cf01d3048442f40cf825604a44fa40b580fe02d43e08333003e21d4030881b019e) (ReplayFast.packedGroup 6 0x18dc0a242ad83460afc2eb429d89f202920a2c22304ea0512020c28b0081090613a8240852b162c2d5428792fe19a213bc2d7091909c616b82b884db073c269848f0a0509a603c835c815f004c00880ae84bb09d412e42618bfe01c212fc22d04d5096e107817b05d6261212bc013001a0252125c2cb0475006e16b801a848b0a2417e403f888600fa121c21b0596082a11ec2cf04770b9c10a822985220bf2112c2cf0b79082e1728209850e0bf2103c4a508e5080e2b285b8835f002405740e985da06ba02dc3cb01d2016a0fbc547052a16420f7c48903a504ce242857881af0b0421880d70265027e170809e81e703cc228825d053a04fa0f5c6850bc201c20bac56908e5007621b82c702ea00720f4c00901c1025e0078009012d079e173898c83cb27bc03641e393de26fa0eec05113a9076e0bf81f4838f0ebc220830b079d03ee236850481eb03ec07a8014837b11044d140a181421e6a0ddc3b5084d0566176815881bb15ac22280dc814302843bb40dd81ba25b20dcc43309ba16da0dbc2fd05d2055a0dac0e9037904be0978776835f115c07f814a835712c42c841758c0a05d20cfc6010c4606ea097c12f0f3105a60d2820f03a1059e168821b051a0bf40b4828d04360b4415482ab05d2059a0c0c2e704220bf20bbc2c712e505d634385b682e7014c0814171801602aa0b7c6350bf5059e125890912f1058604681ce82b3162c07f826c828b03ac12e41438c26156209cc229049904d627b81f8825f17443cb412389ea111a086c17b04d5042e20a841f07010416154824a81e316cc0d482b88177024405d40cf8152033a074c6230c01034e09c80910759033e05380148177112409d40b983560ae205ac3b1079d029616a809103a902862e38798813f03cc228813e813716142c48472811f06940e840858a2614542394029842600a203fc397085101c616081e880cf0164082404980922822032c2c300b50076163801c80c70b3c22740618896130a02dc4350bdd015621a84cf0bdd011e4d08465039d010e21780d3058e04ca020c17b13c100be21d83a108c100a60bf85151309009e22880ed027d007e1758144803b10dc09a401b8a02111a00cc12d025e058a003c009064d000602682b5055a000400380190f4e006c3df801d0f7a129400f81f10712165c3e2401f8002001c00d87bf013e013400e87bd08ee1eec19d837b031a00cc3d687a90bee097a00ec0070002006c3df8019070e1e9a00dc04d00320ad4156801d03ee07c400d8001000e027c1bb812d025e063411c899d07b21eb43dd87bd035a00a41988829077e1ea40198014803b00640008007009a007429d84a70b2e06443d387b30f8a0784184401d8002001c026801b00321e9c00e87bd0a760e3c3e284a10a310076096812f02e2005200dc0070002027c026800900c500660008007013e013400c800900c60004003801900ba1ef402c87ab07c2016c3d7849f083a108c1f88041082e1efc19a8385105a0f943e286590f96188425488f707aa094c3db85a508c21f2422d859f0f02132c3c940198002001c074809e800f001c00d8640800f01a400e800500ae1074211805307e201340da800703320062003c057000d0066002805700a20ab402a82b503e2221c00c86b30d720c6c0b0401d809a006c031819f02b1006e004802b0009006615a82a50d3a005e0cc81ce800f21244278051011d000602680170002001c18380cd0b69001e000832d005e005c02682b5083a0ab421184a506f6001c002806100ba07c4023888700320c8c00d83f3003a0d0443f401d855a0ad40f882b1003a09a4357801f0712206412b885c803f1fa412b87f0803b169c20786bc8037021441e40198002005c003800500c201340668483094a0cb429d84cd083a108c00c85a707e60c8a00cc33f06c9001e000832d009a1194268804d002e018a000c02f002e013415a812d055a04bc003853b004e00041bd8349127207c400d88870ea20054020806100c6221c03385e70bca14742fa8527084a107420b84230fca21043fd81e5103900060268017000e009c29d8001005e03c4002804100ce179428e801900b620ec4ee865f10ed006620e8001082e1094211804d002e001c066886701e21f7c0178027000a010403385e7133e050c33885e50a3a028443b807f0bb1001e000802f002e04ac003801910e6007c0c68827003a01c443b85290136219c0328041008627543fa409b809a04b4094812f06f2005404d804100b606b403387f50bd207843314071836a013200fc02f000200640038017009a120c094812f10760114038815f039a02e40cb809b003e21641af80670bce179432e851d060a2774337847d10ee21ec43c84d30942151c23940718032000441d8045000e005c026882700ca048c4334065803a019c2f3865d025204bc194806513bd006600b812f025a0054003804d08ee005c1bd802f056a04a4156812f0082018402e81f1008e221c00c81cd032e026c1af8071003e019c2f385e50cba1474182830d08c605dc042c7ed07122102038c817022a2152023c4a50b2d0066023801910d20c3400f8678808f04a4097883110de00741948067035a179c04d865d13d10066094812f0a5200640d6809b06be011c4ee861f04e2019c1c4801f0fe5011e40f8839003a235c4ef40198486)))) (q (q (q (ReplayFast.packedGroup 6 0x5d42d5447594020fba184c3090242047c44e424182160fba0eac12d133104ce26a85028203075424781ce80fb26ec09940758306040403a4015802a023403e413588ea04d423b84590141088e11180d1048104d609a86e888f313143c34477898e11d2232c4650baa17343cf447588ee118c23b84750776119223bc5d30baa1e742e685d508ea0eec3cf447586161754233c4050f1d11963bc85c90ef9118e3bc85cf0ef5116e206877a872f0e5c370444f881a1e2a224c4a507e90ece16b8415076616f4218898e888f00d44ec41bb825a06ea222c5770a920fba0bcc1790d220344361439b87360e5c36e41a983520752140c4ed0c760c72134c4d704d109d61408275088a1db2140c275050209f43b1444584fe1d8213dc4050dc903c616a8129057203c40d2852084eb09ec13a444189fe13bc2394437834a083c0e74433896e12fc239430387660fca0b7c30302de12bc1564161834a083c0b0413b805a04ea045c0e5002a022c09d41d78352075a0a4c013076a05220b0c2d502c10236045808c886313f42bb442f881a10143c8422b845609c21a5c057069510ae0d28213039d10a621486f70b9e1bca214c5c90b8a1bc2212c71d0b921c82211c6f90b8a1bea20ec6fb0b921bd220dc6d10b9a1bea02ec05d00290bde17b828d0a950eee16b803e811b023400a41c589fa0eea0e1c1c3038a0ae21bcc5b113550a76109829c82370e4408d414188960de208ac4530a1e028c0a085df022905160a289b8814b069410780a48733080c1cc84f109ce105e2c3858308e5039e073842709aa263a07bc45701ee052a1fdc48509060c721fcc42700ee07e21f5c2e5059b0b3418c43e581a209721f1c45513f1020621c83af011202042b2825087b70c8c192846900120c521e9c31506e10e3e25789ea852f191c2f1829705e90afe22a83d2846f10ec11b416f88ae09520b1c137057e0392050c0a102c617342e987a082c702843be85c50ef5046e0d282a1045607440b1838e80e301c40b7811a84f313ac239427584ea09e43b2401f841e007a11fc3e307be248a0b2c92307be249a0a1c23f028605921ecc48b09aa11ca1ebc4750b790f5627480e487a710fc23043cb8226047c49043c78226047445541c78aca071a15ec455005d05b60b68168815302a4053801501ea0af21e1c22b07ed0e662218565040613c427385bd054212d42a88472871f084c4b8431d85b20c72084c00d001204221aac43906a90606165818086e310e41c742d3890a0b4a03bc37100ed0ade15382b681a704a4069420985ca082214ec1a5053909c62d78270811f0b5c047434d887a118219ec5330a7e07d209dc44b02750cde15382fc8667241408e88ac865f10e4230425d84ba0cbc48b833d12250cbe19983371229097645188a1065e229211bc39f08c1023e109808e8237088c12e4115873208da088c34d0d4e1aa426e86aa821f043c45889250236241a087c10f114a0454487410f8222043c45f43bf801e002404a40a58a020292128c3d304a20f3a040c43d08aa1184101856502ee0e3c12a803b01010ad616b8277056a263c1ddc4ed08e50ee602e8324875b134c255847283b311540ec407789aa01dc1ae4105859204121d4c32708da0d721cec285134d0e562d985af0906140a1c9c7590a1e1e521c7c3af079d00660ea81d100e6182a002c01900090e2600689ec870f1dcc2e9878a870b162c1c24229859e08a215bc2b7070d087610e8291036d0a0e1648282870f013c0e8405b8586016a1b3c21106cd0e16145846686ff0b2414782fc820b041417e437d89ea07e21b4c39906d10dee221837989ee0f72047c4f7011d04ee16c813a85070a0c33e4377842218c21bac45507e10d9e17389c686c710f41aac45508c10c6610e822884d71174213426788d211b4283425987a2099c1e94225887a0892027c18d032e013a0efc9ad00cd013e0ef804f0332065424483650f621ed415b82af0566128c250826b0f9a07cc12c87c6840f16cc2d8820683bf0484027c1df10ae0d5402784a510b5013e0ef885706aa06643dc8319032a128c250884510ca013c30f865707d5077e0cc87b906c6216c1998837056e0abc0ca8489108a0d9425d84a103e6218c0ef875286cb16cc2d8847286c716cc2d88489040d096612c81df0e8d013e41b886313ba216c027883686ab16cc2d8849308e50d4e2488176869b0d3437984e30db90d3627084df0dbd0b4e2d189e481130b4c21e83a88093012404485f30c390d2622a825483d300440f44345887e04ea0bbc43912d904fe0bb8a15027d009e0388a15004d048e1678122860b129419142b585ae0c12152c2b50002136c15281d480ab0b0c02a40e1802603821a1c00f0012024a196c40b0e6d0ca606080e0863b112c2e0431b83be1264313430d890e0c5a185c4050ee902ae005800901550c2645d811d121505d62ae81748407110c101419f810613840cf806480b7020c270805a855b110c4db85bc84cb088c1564209859a08220a2c2e1028905c6028817100d905860b58160818709940614307805627620d7c00b035d02b6005800901590c1627e85630b75030e061854d046103ce17080f281770b5405d405f80be264a181c45713f10bb6167824585ca091216dc2cf007d0afe01c81ce857b08ac02042b18b060ecc1f741458c12) (ReplayFast.packedGroup 6 0x26c4ec8361006e00cc29a84c9010e0254381876707ca1dc204ac0950e16171c3844095821a034412e87850b8e1e1a01ac01f00e6083c0d281db03c2074401a809483c3136c27980010009076e107825b003e06941df8257050e00620e3c1a504da25c20e2c3f1116a0fca07ec0fd0a2d070e21e82b4830f0a7c36c418585aa19d404681ce8007000c377410d821a1daa0a0c7a10ef6172c3ce412f8b8e170c3bc41238efa17443cf410d8b8e1da206ec58b021902be25989ea800b06941758379010a084c0d282eb06f2061c0c280050722074201fc1c502d1000e01f80dd0baa048c0018459015e11941ff812f0dd500fe09180dd08ca1164057814105b200fc20281c2836f09f414b414188b2057406ec14101ba06da0e1c1230f1d06de091841c82df0d0c2a141238246000a0adc16f0df1048e0ad845906fa048c0ae41b5843608220c3c213130904be20584050ee2071c3ba412d809e070a057c0af025d03de09680f6818f031c0c3416382c6038a0a4c12d029102e62d883d6804b009405c41b1854606fa0c4c1890dc1068e08f8119027d061e2a7823082df15f43654159854209ca0abc03b062905360a6811f024222a20a6c911023a230a0a2c3c71206045c44e41098212142a0a1c4fd0ada0c7200ec2c3003904f61d782508137026c239413b93720514303859d0c5e059a050c27d12ee028206bc2c70aaa035c4be81b881370bac0bd828b0136097a095c0ad0c8903a60748322810714e44c74065886a13840418065030e0da2092c2d709fa12142e0411b85ae13f40b640e9877203a207bc1a505d608aa074c4ab132a07d205cc47f0285028613e82bb05e9000e00183ff0dd501fe15182fc80f70584054801e801b03bc076871480070034001807b070e01fc2e6878d05b200fc07b407f800600343b9407b8dd200360068159098e00362278003872e116408d807b00fe055c2d7800d08ae000c177812b01421ba403081f908960b642b185670ab6099c05c83d9037604f411840a180f602bc03fc00300fe08f403d841c80ff01ec22c811b074e0034214814d01320494074818900ca180431f80a109b601fa050c3dd11ce110c270846680f701ec001811b014204ec0b784b50add04ee37481f909ce0b6409d842e82df01ec374413b855a05bc0d180ff0c2d028603d840b08b2028423c84590142173409d407b8236000c10c82ef02b601ec114842e82b7131c211413d81fe0e1203dc5af08ae04ac221807b07ba139c0a4411b88b2056c09e80030362046c11e84248363000c173813d08b206dc4d88318835f0b2414681e68347085c28a81da827b11640ad813d04160566001823d083904f60018459043205040d182e7027a113436589b90c0e17f40328158834726c4122413d801a1ab209ac71109c61c6a002c04f000902be23185d30baa1e72001c0af027a068c16d80030269068e00181a30ebe17243ad41a3800604f420584c50ea504f600181ae824b1d042e78742800702bc001814101bb0b6c13d40038dc2107406e8003015e07843494003815e0374211813d03620b0c0d181250df61a6c36584e305d20b7c00e800303fa0dfc36241b1801a108c262832c827b0b9409e8159859a1a4a09ec1310512116434d81590542087206ec42308b202bc226813d0d2606c436589b90c0e10140da80dd0dc906d600686ad05c6049c37d86c50b5a09920d8c459027a0fac349413d827a2642074c7070b9e1c2200ec065010606d2001c2c509c616b403280830bf6180400e80030c4606c203dc2cf0b5e115c174812b075e15c4221898f0b7a109c273835d00f201ec074854a83c3053434d41b7881a1c7a0d7c40d0eb9069e26e84e10e25062634980830d59005633a801482f30ebc1d941678582088a0abc4650b7d017e131805e803f069400f40af872e02ba09dc4c50ee102be057841a826b10143ab40f7880a1e22057c0af0ba61ba416c86f9007e09ea057c41b015e116c1cc830a815f04d422c80b3074e1d2c10f80af03fe252a057c50f0ef1023e415802b805604ea006c08f003604d4006824b0845023e0b38157026a11640578135001a084416582e705fa055c0b3808f029a03dc27b8422811f0d9c0c4808f0845059e006824b0269055e09a800d0496082a002c1a50009003609a800d04f60dec0ab842281471afc051869a82af131c0064141881a1be2057c1570282108a009c0a30d79003609a82cb08b2086c00681af015e02c4095845705d2053417e81670026037c0598179075e069c214417988b210a40bc86f500360e9c1cd891b0a4e2432006c45905ee055c22c813505ee086c16581b702ce04ac22b82e9001a07841d7841d034f006c0d341e1816611640718179083a006c1d3839b121a246c477852703c21aea17bc135029a0f0c00d841c84171bd42e786f8834f0b2c10d820b0b5e110c21383dd0b7a13540d382f687870f0c35f4137811a04dc1fb43c38dea1a6c08a86e0808f268402381d083070fec266411b8e3a173c38f40058306046c00282b881ef08440d282cb01ed046e116818502350dde24181ee835314640d4406d875e0f0c1bb806c878700c401683d0835306a428d437780a6015c12a40f981f20f0a07bc377088e0742009c2cb0522086c0db400d8026003405780f6834f069c1ae44778b62110415b4175882e)) (q (ReplayFast.packedGroup 6 0x2a401b825501c9022e37581070b26029a02cc003007e08d41f484a50006016400280cb007e02940a78161052609d402e807b8dd6041c2c9800d82b60034493405d800616bc21f845506420174033c2810292022a02ec00308aa16bc21f812902860ebc05a8561084e11cc1ad80d880b3000c01f8235094a060a01fc003007e12940e1403f8006070c23680a5087e09dc11a8005029e128c219801f021e041a00fc3f5003306d43754005800606940a782eb000a00640e1801f015a12840fd401f8006006400281c303f203dc17582d5034a01ec1a281c9094207ca00cc003000a03dc1758129034a09c416a8379087e096c0b0801f041e046c00c80b9000603dc0b0801f04b60b5411a85af02520694175837900ba19841378197094200fa00cc00305aa0164033801901160eb4060400581de04a40d282eb05aa0de4002820f012225c425c844081e7000c21f812906da09aa077c0cb000a0a74043405d8006115402e40eb8462133206bc58504bd032e0a9800281530ed41ba409f8462260a041c98f010602a41d2409b88121b9202ac4030dd500d614482c90ad6089c02a8282804f00d4144802705b6131c37a86e1086a1bec16384dd00861bac14a82190aa61b140f585b68087132c0da4027804e1b2c02184c70dea1b8404d82ed013d026e04d86eb07fa1b9204dc0030dc2131c37a80430262027c21e83dd06c601ac0ca86e5000608942ad84c70dea1b840a3843301360194356409f81ae1b92021c4c70dea1b84164828f011200d412280430df501c6164824505ca063c10d404385ca0b2426e82c703fa089c21a86e50086181434385b70aa60e34126815f046604b40cf86ac806b1b2c013c2570006032c16d84390dea0544370802705920a3c2b585ab0d3600d41b88355069e082201ac57b0dc21bac04f86fa804f1a6c001843904a610d409882e101d61b1401380f900e21bac2a9857b12da00d41f140cb81961b9206bc6c501ae1bea02dc05b0d59032e2658146813f0b1c07782e108a2027c09f860701961a040dc8553049e08840d180f280df07a4037425d8ba21bd212cc5c30de9095e26481cb098e1be2041c43d0105094629a853b12b5092e1b5803b07da0c3211fc8df0232238a11ec1d111a908c611880028027072c0094231897a1bd426082310b861be2118c483090a19dc37d422d9132074447f422b871226fa10fc21703cd0876293831a825f074444b411387920874089812f118e28040bb88cc8227061c0ae88c51142280408988ae82af055c1f68469043e003c193422992ae069c46542238446233c0bb88c8844707440d38954843f11ac187835c843b04740e881b70792245210dc58b07390866142856b0529085e14f857e842303140b9420b927214d40fa420992da05ac1b840fb867a069407d41ff912a05dc44941ef83a2069c4cd88fc80bb10e41d7825500ba109a0f0c3550005076e1ef800303b21baa0dec455037905960908374814f05941f080a682a3054400141d7887209620e8c33f0db5072e20786da836f0d0436d41b588021b6a0d3c3390db5061e19a86da82ef0cc436d416d857606da060c455018102062748080816b110c05a4029890e00a2044c0890005028615d80a082d7121c0ab41678712142a0aec33b0db505664fc83af08e9051e20386da82770b840758147082204ea0a3c0f90b3a01c20a2c583060504f61cf80028213051437a403581c6042421c813c806300d401841458a1e1afa009c0130d310506476811311e90046008800901bf037c01bc141023200da0a0c0370226045c44f40b58abe02d2097c12f0226047445841359152044c459412f920e045c452404f809e268401e836b0379048e37d86f90b8e1b4203cc3010db5017603c805c80ab0654126401d80aa0a6400e407d80fa16aa090c4150831043e1d28362804b0f04012410d862a0d4c18940fb830e07c207cc26102cd03d606783d281e31bd406ec6d10b961bea061c0c30df103461e589030232242a067c371007605da061c6f50ba21b4205cc5bd131e02e421840c183b2030c12a40a989f609e2053c23f12a1026e16b84ed03ad02561d783b501c902161aa82250abe0ebc22a843d07ba16bc213836d07b216340ec831f074901ee04483d480eb0e7c1a6407391b6047c4714051842a1afa020c46901f500de1998121023e226a01ac1a70e1a137c38c4031826a1c5a014c35100620c5a002c17b04b6083c0028029006a01440e384cb05aa0b2c15382a5034a25e400f82690082029c06780f502b200dc07180c1028e147c0ae4041800a096c1078029038e0b541658154806b083c002825b005201cc1bb81c705421284266801f0082016414580a9006901ce12d8005041e00a4028c16b050e074a01bc4a90d0603e42c7403582f6278417580dd135d00a612d853105d6083c00282a5034a096c01a808506f20b2c0148365045a03c400f8037014e055201bc20f000a074c0b5825b006a0214116801f02f6065c4f080f512f500d627981ee800b083c00f8073006a04a416a803703c205b40024037806a00dc03d828b041e007c4ea805900a201d426586eb074a27dc0a2810f0a5e10043c14037806a06d40434035806e05ec01a81cb041e007c18381a105960a2c043c141025e048a01bc4bd04b6144c1758029006a0b44165801f00e6) (ReplayFast.packedGroup 6 0x27c24a84a70336065c0258013117222f445b83df061a06cc01186eb00160124041838b112d006e0078007044608e444789a1116e066c45e81d303661ab2009c1db0095003e460800704461f0c026811f114e00ac004c24b02d5001e0038009005a05740224009811a006c1828057094a27ac5008995000e02542a086e1041604bc03c800f0012263c263829f0296004a007c305075e1b92004c007014a1b8403c899b0012003c18280571402265417f804d07e6109c1ae80970b460f3c37240a583a21f0a04bc6e100f20bfc04b80a700ce0b4c12482470341025e23584710dc615cc2cf823c812b02e4182408d80360254182401b93360024007830500ae12944f58a01132a001c17f80eb007204bc1d2808b0702006c07881510196024c1b380a28037002400781f90036024a013c02701961a4a022c1d111a5001e003804501b20134182899b00120c34052836b03c1001e5008929022e001a045c057028a0d642608472808b0364003804d132a022c4a2899b008a06dc4ac4045808a0e94291854104a225242c0821d035a0bcc04b894f11ca065c0d9893681170f6c02b80d3011a002c0048327075211a418883c5011503664368487040d001e4648487094a0364003831481b3005c24387c3009a0c144cd805700120c5c052836b0071034e0ab89b4819f0ebc19440c1818228042938135022e074449540c9829a149c18440c788d2130407540c58a56149c11189970175030629380bb817605dc11440bf803e263a05ec057008e01b205dc22903a22342034c069003102e602b8038816f015c00b8038810703ac04f84488007020c00140b58692000a054c3750005029e0eb8002814b06f40014095857a000a048c2370005023e0678002811b0434001408b81ea000a043c32f000502060408002810b0214001407580ea000a03dc34d000501de0e1800280d30764001406786e2000a031c225000500be017800280bf018c001405d86de000a02bc4550005011e21c80028087053c001403f8742000a01cc461000500b622f800280571174001401f887a000a00bc43b000500564ce80b6801b000c22a8383132a0902002c00502fa083c0b0800d031a0612006c003000a05ec0068015002e131c0d585b108e2115414e843f0291005e001801508aa0034002817d02f6058416a814f002e0d1404683b507de13244ca40178006115406d802c802b003400282d5002a0634215401580060014006814f02f6041c0be80cb05aa023400a817b020e05fc0c5816907220edc117853d019100560c8801e801b000c0a7800502f60034083801502fe05f40658017011a14f4344401f8a7a00da00bc00505aa063421b400d80060054002817f001a070c0be820f02c20b540d28583003e005c015897102021104099402b82c200140be801f002e0b5403b818d02d1007e0bf820f056e11dc1ca40178006115416a843f0252109c0dd8095011a0d1200ac003000a05fc0be820f02f605840a78015002e000c22a843f025202ec23b80db012a07042134017801a005400b84cb0749005e15f8002802b000c0a7800502f6041c006817d09960c9400f400d800600140bf817d02f6058406582d5034a053c0948275052600ac00b841f08420ae40f68015076a03141db85990019005e001814f019600140bd817f02fa0b5421f80170b4216f4043401780060a4c13a82d5087e04a400b810701b611541a280870b5e0fe200bc017000500ae001800502f6032c149827502fe05f410782d5034a053c15482b3018e017c01581d5017e058c1f1832b011500ae00182d5029e0d14046822f0b22005e006845507e5003600686ea800b032c002802b02450016001804308aa011c00b800501960b540a7843f08c200e430b820f000600140a782d5019600ac00b8047008610fc22a8461007227bc01f81a503ea07c415780570176132c10640578006032c16a814f0a7a02544b880f3038d00e60018455034a051401b853d00ae083c0e7810112e207d401c83ad014d015e21b8037007224e4053403f8006084c1d180570c2e02b401b803f014d015e00183a304260af410681f48087010c3754047802e015c05d804700b3132c26383a4808f02ec02384cb0b520ef4089404781760b5410781a50996011a02bc0030196083c16a81a5029e14f40cb81ce807f000c22e853d01f603a430b838f005b02541f94017841e0b5400b819902d1005e0018017005a001401f802b01960b540d2814f033210dc048853d03ba07c41548287067a0484064808d00d2006200bc00305aa06940a781f503ba005a016c003000a00fc21f845500ae00b404a83f10696118202bc20f00060b541a2814f03ba02ec002803f034a07c4154813700ae01a400181f5041a059201fc00305aa06940a78107042205cc1078455017a26b41a281f503e20abc069402b8006001416a814f087e04a42d780a5007e016403d8455041e00ac108817300a6109c05e834513aa25040fa402b8006029403d802b011e02a2015c003005601a40338349068e0c7c02e4067800611542d7843f00cd02a60bc837480f7000c065829304ea053c03d40598006016400280cb007e0a4c13a82d50b5e053c21f8129011611540928161041e068405380a903b20ebc25180e68153000c22a82d513b60d140e6831d03ee1112053c00308aa))) (q (q (ReplayFast.packedGroup 5 0x20c05580688007130400d802302a227bc18b800300360094500821501660122001c4c10046006c0a8804b019600a400b802d002a009c0018343030202cc01740038036000c011802502a2012c26089ef062e0c2401380cb0dea001c06082cb030201fa00ac00d020606ec00a841706b20e9200bc00d002d0096029815103c9008e0068023002f00e400b8026804700dc0ce815100560b9c0b8804e800712e400680630ab601ec167801f0005006e006801b0b16132c0ac800d0036162c2658071098216ac012818f05da15e401182b0804b003400d858b099601c426084b90b560b9406b80450af20be400f800300f5006e006801b0122006200dc0250036131400c40258196090c04c401b8486006c0658025006214240c48111047d00c606582db009900960a8801b019600dc012819d05d900963758509031201cc01880ed11b2047c46e401b8996095c0a8801b0456077c019814d004a06d41c940338166009610a817b043d006e1c480cb02ce00d404e4013847608540d8400d801a015c37584030df100362658057003100264ca829f054602bc10b400780ae005c01c80910052002402b80910a46001c03780e3006607a4141837f004a0b9c08580b1014601040f78891064e0312003c01700ae00e4048800702de003406881e305ca00aa006c0570122001c095803f0a4614ac293801312fe261c0064013837e028c00d400d802e0e0400983590146105c006821e800f148c18480c90a5625fc4c3800680570bf4167837f005a00ac12b80c702a2064c25c801900da18e415885790b56162c0f181510256087c027c0a300f100a61578336801300b40158201007e095c0638151074a0dac1b98427001204ac0c980290972087c1d8847301661362004c257040200b40158009074a0dcc02f836b084e00b40158201006e006402783af07ce041403e4083819e02a203fc4a1035100ce01980e1012501e60a0811f023223aa01ec13d016d002e01e83cd001501a605181ef03fd00960f48024809b0224071404b82a2041a017c15113de0c3450089bf020e015c0178049821202ea022c2e50c06091201fc2ab00fd00ee12b83a4804b036c007402388de25d40a2401b91e6047c47d401391f2047c478400f80ae0712005c0e313a20b2409c4007800e069c0074007801e001c00581b712c1003e003800b119e061c469400b800e088c02684870026128c1b2802b0012002c00381a7001d004e005800700d2069c186803b001f047448c400b800e233c111800f0016166c2d485a711aa012c0098545007a0c3445b803b004a229a005c0070446006c01f835f001e08e444788cf01d6) (ReplayFast.packedGroup 4 0xb6409486e106ae0bc4003842d0b5e007c37a808900c202fc2a9855b04ce0f6421383ab0d5a1b1410280d5014205b414d8412800b095c004800f00161b8437a869b0df204540448004802b0bc40aa801180220ff4375401184ae0034004800f00161b8437a801101fe010c34986f900ca01ec01086ad00760c7c03b401184ae0024370842d001e0bc437a80430d96030c349808900ca1b1435680f90aa60172007c2570029002e12b825c8013095c007800b05e2004400480c301020062002c0050d7d003e12b800f001a1b9403a8146802b0bc4078401385e2030a005c00b0da1004612b800f8dea0374005c0030df2015401e81ca8013003404840078d360b7436840038522003400d800302a2001c004804b001602440f1800d012202c404380a3001a095c05983af008e0424116836b0ff5002e006800300b2021a004c00d0012024401340098032000c004856b01960ebc05e8011001d00260068003010e095c1d28007008e16ac26084a300320ebc0ba8067011e022c05980cd0c85001e0a8801b000e26b430b80ad099604ac06581af01bd001e26580070006085411d8009016a0062003c00d0006095c023801b00960ebc10a8013040212e407e40038996032c263800300de038c0f4800b059205440f3801909720c9c00d80db0196)) (q (ReplayFast.packedGroup 3 0x1bec02f84db00061be400480cb08061bac00686c504fe003c372808503c2000403582fb0fb6090c0c4400f8006102437c400d84ae0014065869300121b8400586f50506090c02d80508017001400386fb02a21a6c00186f90d96032c349813b0d8a15c404d400784ae000c12c86f8800b00143684003800a000c368400584ae1bd40078007000a0eec00582050d59002e004800d000e003c00284e900161b8413e820309b60eec00e86ac801b001c007800509d21a4a002c0050dc9002e12b800f000e0eec04480090dc21bd434680650d3d001e12b8012800b002c37c8257001a00440048015000a1a6c2298127001e) (ReplayFast.packedGroup 0 0x95c0058005000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17115 : (runProg 6 (evenMask 217) (s17115,get4 s17115 0) p17115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h63 h64 h72 h76 h80 h84 h103 h108 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4045 u8 8) u63 63) u72 72) u127 127)
  have u81 := (R (R (R (R Z4046 u8 8) u63 63) u72 72) u127 127)
  have u33 := (R (R (R (R Z4047 u8 8) u63 63) u72 72) u127 127)
  have u97 := (R (R (R (R Z4048 u8 8) u63 63) u72 72) u127 127)
  have u39 := (R (R (R (R (R Z4882 u8 8) u63 63) u72 72) u103 103) u127 127)
  have good : Claims4 f s17115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6182,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1205,(R u44 (R u12 Z2251 12) 44),Z3455⟩,⟨⟨Z256,Z6618,Z256,Z256⟩,(R u12 Z1432 12),(R u49 Z2532 49),Z3874⟩,⟨⟨Z558,Z7165,Z558,Z558⟩,Z1723,Z2780,Z5105⟩,⟨(R u84 Z970 84),Z1975,(R Z3020 u63 63),Z5774⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6354,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1254,(R u109 Z2323 109),Z3506⟩,⟨⟨(R u39 Z315 39),Z6754,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u93 Z1485 93),(R u116 (R u113 Z2602 113) 116),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z7332,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,Z1800,(R (R Z2839 u103 103) u127 127),(R (R Z5312 u63 63) u127 127)⟩,⟨(R u84 Z1036 84),Z2070,(R u64 (R u44 Z3071 44) 64),(R (R Z5872 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,Z6434,Z88,Z88⟩,Z1330,(R u109 Z2360 109),Z3595⟩,⟨⟨(R u65 Z441 65),Z6834,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u29 Z1506 29),(R u116 (R u84 Z2669 84) 116),(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R Z748 u16 16),Z7544,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u44 Z1836 44),(R u116 Z2885 116),(R (R Z5505 u63 63) u127 127)⟩,⟨Z1121,(R u44 Z2152 44),Z3209,Z6010⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6518,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1396,(R (R Z2482 u108 108) u128 128),Z3738⟩,⟨⟨(R Z507 u76 76),Z6951,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u29 Z1565 29),Z2750,(R (R (R (R Z4875 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z7771,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,Z1936,Z2979,Z5587⟩,⟨Z1158,(R u44 Z2198 44),Z3337,Z6070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6198,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1224 u8 8) u20 20),(R u44 (R u12 Z2258 12) 44),Z3463⟩,⟨⟨(R Z270 u8 8),Z6682,(R Z270 u8 8),(R Z270 u8 8)⟩,Z1446,(R u116 (R u113 Z2552 113) 116),Z3881⟩,⟨⟨(R Z562 u76 76),Z7207,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1737 u33 33),Z2784,(R (R Z5191 u63 63) u127 127)⟩,⟨(R u84 Z1017 84),(R u39 Z1987 39),Z3034,(R (R Z5801 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6368,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1286 93),(R u45 Z2331 45),Z3546⟩,⟨⟨Z343,Z6760,Z343,Z343⟩,(R u93 Z1489 93),(R u113 Z2612 113),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z7357,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R Z1815 u97 97),Z2850,Z5434⟩,⟨(R u93 Z1077 93),(R (R Z2081 u72 72) u103 103),(R u116 Z3093 116),Z5962⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6458,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1353,(R u109 Z2364 109),Z3620⟩,⟨⟨Z455,Z6843,Z455,Z455⟩,(R u93 Z1527 93),(R u116 (R u84 Z2673 84) 116),(R (R Z4840 u8 8) u72 72)⟩,⟨⟨Z768,Z7647,Z768,Z768⟩,(R u116 Z1850 116),(R u113 Z2927 113),Z5538⟩,⟨Z1137,Z2179,(R u64 Z3278 64),Z6018⟩⟩,⟨⟨⟨(R u84 Z177 84),Z6538,(R u84 Z177 84),(R u84 Z177 84)⟩,Z1407,(R u113 Z2506 113),Z3763⟩,⟨⟨Z512,Z7029,Z512,Z512⟩,(R u93 Z1582 93),Z2764,(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R u84 Z920 84),Z7846,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1948,Z2986,(R (R Z5651 u63 63) u127 127)⟩,⟨Z1172,Z2233,Z3353,Z6106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6222,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1229,(R u45 Z2297 45),Z3491⟩,⟨⟨Z293,Z6736,Z293,Z293⟩,(R u84 Z1457 84),(R u113 Z2556 113),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u12 Z568 12),Z7244,(R u12 Z568 12),(R u12 Z568 12)⟩,(R Z1759 u97 97),(R u39 Z2803 39),Z5218⟩,⟨(R u116 (R u84 Z1024 84) 116),(R u39 Z2001 39),(R Z3047 u127 127),(R (R Z5851 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6386,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1304 u81 81),(R u45 Z2336 45),Z3566⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6771,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u93 Z1494 93),(R u113 Z2616 113),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z671,Z7504,Z671,Z671⟩,(R u44 Z1820 44),(R u116 Z2867 116),Z5445⟩,⟨Z1101,(R u109 Z2115 109),(R u109 (R u93 Z3150 93) 109),Z5980⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6482,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1358,(R u45 Z2395 45),Z3641⟩,⟨⟨(R u12 Z471 12),Z6852,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u93 Z1531 93),(R u49 Z2682 49),(R (R (R (R Z4858 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u80 Z813 80),Z7703,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u116 Z1860 116),Z2942,Z5547⟩,⟨Z1143,(R Z2184 u108 108),(R u64 Z3282 64),Z6034⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6558,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1411,(R u113 Z2515 113),Z3830⟩,⟨⟨Z524,Z7048,Z524,Z524⟩,Z1606,Z2771,(R (R Z4898 u8 8) u72 72)⟩,⟨(R Z934 u81 81),Z1960,Z2991,(R (R Z5716 u63 63) u127 127)⟩,⟨Z1195,(R Z2237 u108 108),Z3373,Z6126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6262,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1236,(R u109 Z2318 109),Z3498⟩,⟨⟨(R Z297 u72 72),Z6744,(R Z297 u72 72),(R Z297 u72 72)⟩,(R u29 Z1474 29),(R u49 Z2588 49),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z7260,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,Z1765,(R Z2835 u127 127),Z5283⟩,⟨(R u116 (R u84 Z1031 84) 116),(R u39 Z2033 39),(R Z3051 u127 127),(R (R Z5867 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6410,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1321,(R u109 Z2356 109),Z3589⟩,⟨⟨(R u1 Z408 1),Z6813,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1499 93),(R u116 (R u84 Z2663 84) 116),(R (R Z4820 u8 8) u72 72)⟩,⟨⟨(R u80 Z712 80),Z7531,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u44 Z1827 44),Z2876,Z5474⟩,⟨Z1114,Z2136,(R Z3205 u128 128),Z5988⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6498,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1369,Z2435,Z3651⟩,⟨⟨Z492,Z6901,Z492,Z492⟩,(R u93 Z1536 93),Z2731,(R (R Z4865 u8 8) u72 72)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z7743,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,(R u109 Z1905 109),Z2970,(R (R Z5576 u63 63) u127 127)⟩,⟨Z1147,(R Z2188 u108 108),Z3319,Z6054⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6590,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u12 Z1419 12),(R u49 Z2528 49),Z3857⟩,⟨⟨Z554,Z7123,Z554,Z554⟩,(R u80 Z1646 80),Z2776,(R (R (R (R Z4902 u8 8) u63 63) u72 72) u127 127)⟩,⟨(R (R Z960 u17 17) u20 20),Z1969,Z2997,(R (R Z5749 u63 63) u127 127)⟩,⟨Z1199,(R u44 Z2243 44),Z3405,Z6150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6186,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1210,(R u44 (R u12 Z2252 12) 44),Z3456⟩,⟨⟨Z267,Z6674,Z267,Z267⟩,Z1440,(R u116 (R u113 Z2549 113) 116),Z3875⟩,⟨⟨(R Z559 u76 76),Z7176,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1734 u33 33),Z2781,(R (R Z5147 u63 63) u127 127)⟩,⟨Z979,Z1976,Z3028,(R (R Z5785 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6358,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1255 29),(R u109 Z2324 109),Z3531⟩,⟨⟨(R u39 Z320 39),Z6755,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u93 Z1486 93),(R u116 (R u113 Z2603 113) 116),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z618,Z7344,Z618,Z618⟩,(R (R Z1812 u97 97) u103 103),Z2840,Z5419⟩,⟨(R u29 Z1044 29),Z2073,(R u116 Z3080 116),Z5935⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6450,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1347,(R u109 Z2361 109),Z3613⟩,⟨⟨(R u65 Z446 65),Z6835,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1508 29),(R u116 (R u84 Z2670 84) 116),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u80 Z755 80),Z7559,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1845,Z2893,(R (R Z5507 u63 63) u127 127)⟩,⟨Z1122,Z2156,(R u64 Z3275 64),Z6012⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6520,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1400,(R u49 Z2490 49),Z3739⟩,⟨⟨(R Z508 u76 76),Z6987,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u29 Z1567 29),Z2754,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z7789,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z1937,Z2983,Z5595⟩,⟨Z1160,(R u44 Z2199 44),Z3339,Z6082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6202,(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1226 u8 8) u20 20),(R u44 (R u12 Z2260 12) 44),Z3464⟩,⟨⟨Z281,Z6683,Z281,Z281⟩,(R u84 Z1448 84),(R u113 Z2553 113),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R Z563 u76 76),Z7227,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1749,Z2786,(R (R Z5192 u63 63) u127 127)⟩,⟨(R u84 Z1018 84),(R u39 Z1989 39),Z3035,(R (R Z5815 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6370,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1292 93),(R u45 Z2333 45),Z3547⟩,⟨⟨(R Z347 u72 72),Z6767,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u93 Z1490 93),(R u113 Z2613 113),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z7358,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R Z1817 u97 97) u103 103),(R u64 Z2855 64),Z5436⟩,⟨(R u93 Z1083 93),Z2083,(R (R Z3101 u108 108) u128 128),Z5966⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6462,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1354,(R u109 Z2365 109),Z3633⟩,⟨⟨Z459,Z6844,Z459,Z459⟩,(R u93 Z1528 93),(R u116 (R u84 Z2674 84) 116),(R (R (R (R Z4848 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z776,Z7663,Z776,Z776⟩,Z1851,(R u113 Z2928 113),(R (R Z5541 u63 63) u127 127)⟩,⟨Z1138,Z2180,(R u64 Z3279 64),Z6022⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6550,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1408,(R u113 Z2507 113),Z3767⟩,⟨⟨(R u12 Z518 12),Z7037,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u93 Z1590 93),Z2768,(R (R (R (R Z4893 u8 8) u63 63) u72 72) u127 127)⟩,⟨(R u84 Z921 84),Z1951,Z2988,(R (R Z5652 u63 63) u127 127)⟩,⟨Z1184,Z2234,Z3357,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6242,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1231,(R u45 Z2312 45),Z3493⟩,⟨⟨(R Z294 u72 72),Z6738,(R Z294 u72 72),(R Z294 u72 72)⟩,(R Z1462 u76 76),(R u113 Z2558 113),(R (R (R (R Z4767 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z7248,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R Z1760 u97 97),Z2817,Z5220⟩,⟨(R u116 (R u84 Z1025 84) 116),Z2030,(R Z3048 u127 127),Z5854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6390,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1307,(R u45 Z2337 45),Z3570⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z6775,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,(R u93 Z1495 93),(R u113 Z2617 113),(R (R Z4816 u8 8) u72 72)⟩,⟨⟨(R Z694 u16 16),Z7514,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1822,Z2869,Z5460⟩,⟨Z1107,(R u109 Z2121 109),(R u109 (R u93 Z3151 93) 109),Z5982⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6486,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1360,(R u45 (R u39 Z2397 39) 45),Z3642⟩,⟨⟨(R u12 Z472 12),Z6858,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u93 Z1533 93),(R u113 Z2708 113),(R (R Z4859 u8 8) u72 72)⟩,⟨⟨(R u80 Z819 80),Z7725,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u116 Z1863 116),Z2946,(R (R Z5550 u63 63) u127 127)⟩,⟨Z1144,(R Z2185 u108 108),(R u64 Z3283 64),Z6038⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6570,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1412,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3843⟩,⟨⟨Z531,Z7049,Z531,Z531⟩,(R u64 Z1624 64),Z2773,(R (R Z4899 u8 8) u72 72)⟩,⟨Z936,Z1962,Z2993,(R (R Z5724 u63 63) u127 127)⟩,⟨Z1196,(R Z2238 u108 108),Z3375,Z6130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6274,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1238 84),(R u109 Z2319 109),Z3500⟩,⟨⟨Z298,Z6748,Z298,Z298⟩,(R u29 Z1479 29),(R u49 Z2589 49),(R (R (R (R Z4783 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u12 Z579 12),Z7268,(R u12 Z579 12),(R u12 Z579 12)⟩,(R u39 Z1770 39),(R Z2836 u103 103),Z5308⟩,⟨(R u116 (R u84 Z1033 84) 116),(R u39 Z2038 39),Z3052,(R (R Z5868 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6414,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1322,(R u109 Z2357 109),Z3591⟩,⟨⟨Z429,Z6818,Z429,Z429⟩,(R u29 Z1501 29),(R u116 (R u84 Z2664 84) 116),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨Z722,Z7541,Z722,Z722⟩,(R u44 Z1829 44),(R u116 Z2878 116),Z5476⟩,⟨Z1118,(R u44 Z2147 44),(R Z3206 u128 128),Z5990⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6500,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1380,(R u64 (R u44 Z2452 44) 64),Z3675⟩,⟨⟨Z503,Z6912,Z503,Z503⟩,(R u29 Z1554 29),Z2734,(R (R (R (R Z4867 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z7759,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,(R u109 Z1917 109),Z2973,(R (R Z5583 u63 63) u127 127)⟩,⟨Z1148,Z2189,Z3320,Z6058⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6594,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u12 Z1423 12),(R u49 Z2529 49),Z3861⟩,⟨⟨Z555,Z7124,Z555,Z555⟩,(R u80 Z1649 80),Z2777,(R (R (R (R Z4903 u8 8) u63 63) u72 72) u127 127)⟩,⟨(R u84 Z967 84),Z1971,Z2999,(R (R Z5751 u63 63) u127 127)⟩,⟨Z1200,(R u44 Z2245 44),Z3451,Z6154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6190,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1216,(R u44 (R u12 Z2255 12) 44),Z3458⟩,⟨⟨(R Z268 u8 8),Z6678,(R Z268 u8 8),(R Z268 u8 8)⟩,Z1443,(R u116 (R u113 Z2550 113) 116),Z3878⟩,⟨⟨(R Z560 u76 76),Z7177,(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1735 u33 33),Z2782,(R (R Z5156 u63 63) u127 127)⟩,⟨Z980,(R u39 Z1983 39),Z3029,(R (R Z5787 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6362,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u29 Z1266 29),(R u109 Z2326 109),Z3540⟩,⟨⟨(R Z321 u8 8),Z6756,(R Z321 u8 8),(R Z321 u8 8)⟩,(R u93 Z1487 93),(R u116 (R u113 Z2604 113) 116),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z7345,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R Z1813 u97 97) u103 103),Z2844,Z5421⟩,⟨(R u93 Z1070 93),(R (R Z2079 u72 72) u103 103),Z3082,Z5954⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6452,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1348,(R u109 Z2362 109),Z3615⟩,⟨⟨(R u65 Z447 65),Z6839,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1509 29),(R u116 Z2671 116),(R (R (R (R Z4837 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u80 Z757 80),Z7592,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u116 Z1847 116),(R u49 Z2895 49),Z5522⟩,⟨Z1132,Z2170,(R u64 Z3276 64),Z6014⟩⟩,⟨⟨⟨Z141,Z6528,Z141,Z141⟩,Z1402,(R u49 Z2492 49),Z3741⟩,⟨⟨(R Z509 u76 76),Z6996,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u93 Z1580 93),Z2757,(R (R (R (R Z4888 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z7810,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z1940,Z2984,Z5605⟩,⟨Z1165,Z2209,Z3351,Z6086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6214,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1227 u8 8) u20 20),(R u44 (R u12 Z2261 12) 44),Z3488⟩,⟨⟨Z290,Z6684,Z290,Z290⟩,(R u84 Z1450 84),(R u113 Z2554 113),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z564,Z7230,Z564,Z564⟩,Z1751,Z2787,Z5213⟩,⟨(R u116 (R u84 Z1019 84) 116),(R u39 Z1994 39),Z3045,(R (R Z5816 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6372,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1293 93),(R u45 Z2334 45),Z3550⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6768,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u93 Z1491 93),(R u113 Z2614 113),(R (R (R (R Z4812 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z7390,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1818,Z2856,Z5439⟩,⟨Z1095,(R u45 Z2084 45),(R u45 (R u29 Z3115 29) 45),Z5974⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6474,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1355,(R u45 Z2386 45),Z3635⟩,⟨⟨(R u12 Z460 12),Z6848,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u93 Z1529 93),(R u116 Z2675 116),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨(R u80 Z806 80),Z7680,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u116 Z1854 116),(R u113 Z2934 113),Z5542⟩,⟨Z1140,Z2182,(R u64 Z3280 64),Z6024⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6552,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1409,(R u113 Z2511 113),Z3816⟩,⟨⟨(R u12 Z519 12),Z7042,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u93 Z1591 93),Z2769,(R (R Z4895 u8 8) u72 72)⟩,⟨(R u84 Z922 84),Z1953,Z2989,Z5660⟩,⟨Z1191,Z2235,Z3359,Z6118⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6246,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u84 Z1232 84),(R u109 Z2314 109),Z3495⟩,⟨⟨(R Z295 u72 72),Z6739,(R Z295 u72 72),(R Z295 u72 72)⟩,(R u29 Z1470 29),Z2575,(R (R Z4774 u8 8) u72 72)⟩,⟨⟨(R u12 Z573 12),Z7249,(R u12 Z573 12),(R u12 Z573 12)⟩,(R Z1761 u97 97),Z2820,(R (R Z5257 u63 63) u127 127)⟩,⟨(R u116 (R u84 Z1028 84) 116),(R u39 Z2031 39),Z3049,(R (R Z5859 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6402,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1309,(R u45 Z2338 45),Z3572⟩,⟨⟨(R Z352 u103 103),Z6798,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u93 Z1496 93),(R u116 Z2659 116),(R (R Z4817 u8 8) u72 72)⟩,⟨⟨(R Z695 u16 16),Z7523,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u44 Z1823 44),(R u116 Z2872 116),Z5464⟩,⟨Z1108,(R u109 Z2122 109),(R u64 Z3169 64),Z5984⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6494,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1365,(R u109 Z2409 109),Z3644⟩,⟨⟨(R u12 Z475 12),Z6875,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u93 Z1534 93),(R u113 Z2713 113),(R (R Z4862 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z7736,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,(R Z1866 u108 108),Z2965,Z5555⟩,⟨Z1145,(R Z2186 u108 108),(R u64 Z3284 64),Z6046⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6582,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u12 Z1416 12),Z2522,Z3847⟩,⟨⟨Z550,Z7057,Z550,Z550⟩,(R Z1627 u16 16),Z2774,(R (R (R (R Z4900 u8 8) u63 63) u72 72) u127 127)⟩,⟨(R (R Z957 u17 17) u20 20),Z1963,Z2994,(R (R Z5737 u63 63) u127 127)⟩,⟨Z1197,(R Z2239 u108 108),Z3382,Z6134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6278,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1245 84),(R u109 Z2321 109),Z3501⟩,⟨⟨(R Z299 u72 72),Z6752,(R Z299 u72 72),(R Z299 u72 72)⟩,(R u29 Z1483 29),(R u49 Z2590 49),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z7285,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R Z1789 u33 33),(R (R Z2837 u103 103) u127 127),(R (R Z5309 u63 63) u127 127)⟩,⟨(R u116 (R u84 Z1034 84) 116),(R Z2056 u8 8),(R u44 Z3055 44),(R (R Z5870 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6418,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1323,(R u109 Z2358 109),Z3593⟩,⟨⟨(R u65 Z434 65),Z6824,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1502 29),(R u116 (R u84 Z2667 84) 116),(R (R Z4823 u8 8) u72 72)⟩,⟨⟨Z724,Z7542,Z724,Z724⟩,Z1831,(R u116 Z2879 116),Z5478⟩,⟨Z1119,(R u44 Z2150 44),(R Z3207 u128 128),Z5994⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6502,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1383,(R u80 Z2470 80),Z3684⟩,⟨⟨Z504,Z6921,Z504,Z504⟩,(R u29 Z1556 29),Z2748,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z7760,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,(R (R Z1920 u97 97) u103 103),Z2975,(R (R Z5585 u63 63) u127 127)⟩,⟨Z1154,(R u44 Z2191 44),Z3328,Z6062⟩⟩,⟨⟨⟨Z244,Z6610,Z244,Z244⟩,(R u12 Z1425 12),(R u49 Z2530 49),Z3866⟩,⟨⟨Z556,Z7128,Z556,Z556⟩,(R Z1654 u128 128),Z2778,Z5089⟩,⟨(R u84 Z968 84),Z1972,Z3009,(R (R Z5752 u63 63) u127 127)⟩,⟨Z1201,(R u44 (R u12 Z2246 12) 44),Z3452,Z6156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6194,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R (R Z1222 u8 8) u20 20),(R u44 (R u12 Z2257 12) 44),Z3462⟩,⟨⟨(R Z269 u8 8),Z6681,(R Z269 u8 8),(R Z269 u8 8)⟩,(R u84 Z1444 84),(R u116 (R u113 Z2551 113) 116),Z3879⟩,⟨⟨(R Z561 u76 76),Z7180,(R Z561 u76 76),(R Z561 u76 76)⟩,(R Z1736 u33 33),Z2783,(R (R Z5189 u63 63) u127 127)⟩,⟨(R Z988 u81 81),(R u39 Z1984 39),Z3033,(R (R Z5788 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6366,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1281 93),(R u109 Z2328 109),Z3545⟩,⟨⟨Z340,Z6759,Z340,Z340⟩,(R u93 Z1488 93),(R u116 (R u113 Z2605 113) 116),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z7351,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R Z1814 u97 97) u103 103),(R u64 Z2849 64),Z5422⟩,⟨(R u93 Z1076 93),(R (R Z2080 u72 72) u103 103),(R u116 Z3087 116),Z5958⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6454,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1349,(R u109 Z2363 109),Z3619⟩,⟨⟨(R u65 Z452 65),Z6840,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u29 Z1510 29),(R u116 (R u84 Z2672 84) 116),(R (R Z4839 u8 8) u72 72)⟩,⟨⟨(R u80 Z759 80),Z7625,(R u80 Z759 80),(R u80 Z759 80)⟩,Z1848,(R u113 Z2921 113),(R (R Z5531 u63 63) u127 127)⟩,⟨Z1133,Z2171,(R u64 Z3277 64),Z6016⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z6534,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,Z1406,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3756⟩,⟨⟨(R Z511 u76 76),Z7011,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u93 Z1581 93),Z2762,(R (R Z4890 u8 8) u72 72)⟩,⟨⟨(R Z908 u17 17),Z7844,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1943,Z2985,(R (R Z5607 u63 63) u127 127)⟩,⟨Z1167,Z2231,Z3352,Z6102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6218,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u84 Z1228 84),(R u44 (R u12 Z2262 12) 44),Z3489⟩,⟨⟨Z292,Z6726,Z292,Z292⟩,Z1452,(R u113 Z2555 113),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R u12 Z567 12),Z7240,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1755,(R u39 Z2797 39),Z5216⟩,⟨(R u116 (R u84 Z1022 84) 116),(R u39 Z1996 39),(R Z3046 u127 127),(R (R Z5849 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6382,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1299 93),(R u45 Z2335 45),Z3564⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6769,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u93 Z1492 93),(R u113 Z2615 113),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z7493,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1819,(R u64 Z2860 64),Z5441⟩,⟨Z1096,(R u109 Z2110 109),(R u109 (R u93 Z3141 93) 109),Z5978⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6478,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1356,(R u45 (R u39 Z2393 39) 45),Z3639⟩,⟨⟨Z466,Z6851,Z466,Z466⟩,(R u93 Z1530 93),Z2681,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R u80 Z807 80),Z7692,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u116 Z1856 116),(R u113 Z2939 113),Z5545⟩,⟨Z1142,(R Z2183 u108 108),(R u64 Z3281 64),Z6030⟩⟩,⟨⟨⟨Z194,Z6554,Z194,Z194⟩,Z1410,(R u113 Z2512 113),Z3823⟩,⟨⟨(R u12 Z522 12),Z7045,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u93 Z1593 93),Z2770,(R (R (R (R Z4897 u8 8) u63 63) u72 72) u127 127)⟩,⟨(R u84 Z923 84),Z1957,Z2990,Z5694⟩,⟨Z1193,(R Z2236 u108 108),Z3372,Z6122⟩⟩⟩,⟨⟨⟨⟨Z35,Z6254,Z35,Z35⟩,(R u84 Z1234 84),(R u109 Z2317 109),Z3496⟩,⟨⟨(R Z296 u72 72),Z6743,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u29 Z1473 29),(R u49 Z2587 49),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z7257,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1762 u97 97),(R (R Z2834 u103 103) u127 127),Z5281⟩,⟨(R u116 (R u84 Z1030 84) 116),(R u39 Z2032 39),(R Z3050 u127 127),(R (R Z5865 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6408,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1316,(R u45 Z2339 45),Z3575⟩,⟨⟨Z406,Z6801,Z406,Z406⟩,(R u93 Z1497 93),(R u116 Z2662 116),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨(R u80 Z708 80),Z7526,(R u80 Z708 80),(R u80 Z708 80)⟩,Z1825,(R u116 Z2873 116),(R (R Z5472 u63 63) u127 127)⟩,⟨Z1111,(R u109 Z2128 109),Z3183,Z5986⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6496,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1368,(R u109 Z2421 109),Z3649⟩,⟨⟨Z478,Z6876,Z478,Z478⟩,(R u93 Z1535 93),(R u113 Z2719 113),(R (R Z4864 u8 8) u72 72)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z7737,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,(R u45 (R u39 Z1873 39) 45),Z2967,(R (R Z5571 u63 63) u127 127)⟩,⟨Z1146,Z2187,Z3317,Z6050⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6586,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1417,(R u49 Z2527 49),Z3854⟩,⟨⟨Z551,Z7087,Z551,Z551⟩,(R u80 Z1638 80),Z2775,(R (R Z4901 u8 8) u72 72)⟩,⟨(R (R Z959 u17 17) u20 20),Z1966,Z2996,(R (R Z5746 u63 63) u127 127)⟩,⟨Z1198,(R Z2240 u108 108),Z3385,Z6138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6350,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1251 u72 72),(R u109 Z2322 109),Z3505⟩,⟨⟨Z300,Z6753,Z300,Z300⟩,(R u93 Z1484 93),(R u49 Z2591 49),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z7312,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,Z1799,(R (R Z2838 u103 103) u127 127),(R (R Z5311 u63 63) u127 127)⟩,⟨(R u116 (R u84 Z1035 84) 116),Z2067,(R u64 (R u44 Z3064 44) 64),(R (R Z5871 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,Z6430,Z87,Z87⟩,Z1327,(R u109 Z2359 109),Z3594⟩,⟨⟨(R u65 Z440 65),Z6831,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1505 29),(R u116 Z2668 116),(R (R (R (R Z4825 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R Z747 u16 16),Z7543,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u44 Z1833 44),Z2882,Z5479⟩,⟨Z1120,(R u44 Z2151 44),(R Z3208 u128 128),Z5998⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6514,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1394,(R u80 Z2476 80),Z3691⟩,⟨⟨(R Z506 u76 76),Z6927,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u29 Z1564 29),Z2749,(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z883,Z7761,Z883,Z883⟩,Z1924,Z2978,(R (R Z5586 u63 63) u127 127)⟩,⟨Z1155,(R u44 Z2197 44),Z3335,Z6066⟩⟩,⟨⟨⟨Z247,Z6614,Z247,Z247⟩,(R u12 Z1429 12),(R u49 Z2531 49),Z3868⟩,⟨⟨Z557,Z7133,Z557,Z557⟩,Z1712,Z2779,Z5093⟩,⟨(R u84 Z969 84),Z1974,Z3015,Z5770⟩,⟨Z1203,(R u44 (R u12 Z2249 12) 44),Z3454,Z6178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17115 ok17115)
