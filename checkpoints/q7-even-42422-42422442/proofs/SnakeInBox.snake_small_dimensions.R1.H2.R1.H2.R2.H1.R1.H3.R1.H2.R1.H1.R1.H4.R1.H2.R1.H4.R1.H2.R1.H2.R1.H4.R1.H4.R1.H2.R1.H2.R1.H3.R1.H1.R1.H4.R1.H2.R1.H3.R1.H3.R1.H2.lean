import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s18931 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774711505488019486) (lf 155653) (lf 155653)) (node (lf 12953575599) (lf 17181138952) (lf 12953575599) (lf 12953575599)) (lf 7449927751) (lf 3195219)) (node (node (lf 1220629) (lf 131955623788628) (lf 1220629) (lf 1220629)) (node (lf 15638012101) (lf 140748495478820) (lf 15638012101) (lf 15638012101)) (lf 9298226494919463764140) (lf 1008913529384468508)) (node (node (lf 1843357) (lf 8265060175009817395246) (lf 1843357) (lf 1843357)) (node (lf 9002984002601856041108) (lf 891820483057057800) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204310323415) (lf 12885540899)) (node (node (lf 61026184060943) (lf 131956429291616) (lf 61026184060943) (lf 61026184060943)) (node (lf 16980353181) (lf 1153049061244076102) (lf 16980353181) (lf 16980353181)) (lf 3293443) (lf 7895918118056491204636))) (node (node (node (lf 1089541) (lf 105565331374110) (lf 1089541) (lf 1089541)) (node (lf 1728707) (lf 17181138956) (lf 1728707) (lf 1728707)) (lf 1908841) (lf 3408225)) (node (node (lf 1237015) (lf 1008906383632629804) (lf 1237015) (lf 1237015)) (node (lf 13758980293) (lf 130852286480432) (lf 13758980293) (lf 13758980293)) (lf 9372026984762366017710) (lf 1134993975838007326)) (node (node (lf 774711505958748292) (lf 123158188703840) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 135804653068487) (lf 140753058463752) (lf 135804653068487) (lf 135804653068487)) (lf 140753999036632) (lf 918844288233209928)) (node (node (lf 12282388627) (lf 1144046260170244168) (lf 12282388627) (lf 12282388627)) (lf 2105569) (lf 3293455) (lf 864786796436111388))) (node (node (node (lf 2617319431) (lf 918821190637289502) (lf 2617319431) (lf 2617319431)) (node (lf 8412670172895966150788) (lf 747682760227078164) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638012073) (lf 3252619)) (node (node (lf 5972877321) (lf 9371864818334892130348) (lf 5972877321) (lf 5972877321)) (node (lf 1843401) (lf 1130522267014070342) (lf 1843401) (lf 1843401)) (lf 7852679251) (lf 783720904101576748)) (node (node (lf 127005875364007) (lf 131955758121046) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510288981) (lf 1153040261795479572) (lf 6510288981) (lf 6510288981)) (lf 9445872513899808129212) (lf 123158389325902)) (node (node (lf 1007679) (lf 1008923970718318670) (lf 1007679) (lf 1007679)) (lf 1925315) (lf 3309861) (lf 900825489059938332))) (node (node (node (lf 42334217674757) (lf 783720904437121068) (lf 42334217674757) (lf 42334217674757)) (node (lf 57729259987013) (lf 1130522263792844822) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091627) (lf 711654507528044572)) (node (node (lf 1279055281468424212) (lf 918839888777412654) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 64327135043605) (lf 1071984265065775208) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513980628) (lf 105564793757742)) (node (node (lf 11745452171) (lf 131955087114316) (lf 11745452171) (lf 11745452171)) (node (lf 2056413) (lf 1153052357631524902) (lf 2056413) (lf 2056413)) (lf 141304359002305) (lf 1144031961552699459)) (node (node (lf 499741) (lf 10401988616) (lf 499741) (lf 499741)) (lf 15906709733) (lf 3178821) (lf 963856087936253980)))) (node (node (node (node (lf 1138821) (lf 131952670916638) (lf 1138821) (lf 1138821)) (node (lf 17114325175) (lf 85222217662476) (lf 17114325175) (lf 17114325175)) (lf 6912794663) (lf 3424597)) (node (node (lf 5704491029) (lf 1144037461929738336) (lf 5704491029) (lf 5704491029)) (node (lf 5302231115) (lf 972868789379727398) (lf 5302231115) (lf 5302231115)) (lf 69826438324271) (lf 1135014318951071772)) (node (node (lf 319523) (lf 7896161322331974303790) (lf 319523) (lf 319523)) (node (lf 65426915254343) (lf 972886377069330440) (lf 65426915254343) (lf 65426915254343)) (lf 16577896681) (lf 117660629778499)) (node (node (lf 131403384971431) (lf 139654084427902) (lf 131403384971431) (lf 131403384971431)) (lf 14967038111) (lf 3482023) (lf 9371657643955939688476))) (node (node (node (lf 4630585349) (lf 918839887703670814) (lf 4630585349) (lf 4630585349)) (node (lf 46734412128261) (lf 91269867290638) (lf 46734412128261) (lf 46734412128261)) (lf 197919140266056) (lf 3162467)) (node (node (lf 47830836371475) (lf 1008911881190768684) (lf 47830836371475) (lf 47830836371475)) (node (lf 1062970472097464516) (lf 891820488761327684) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192107241) (lf 95668786282531)) (node (node (lf 1026915284114751620) (lf 109963377229896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8191327264458147414166) (lf 17180262414) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072827) (lf 963880277192015939)) (node (node (lf 958485) (lf 1144026463994495052) (lf 958485) (lf 958485)) (lf 843811) (lf 3473693) (lf 7895990175650529263644))) (node (node (node (lf 4764852231) (lf 9371864810638310735902) (lf 4764852231) (lf 4764852231)) (node (lf 98531217785703672605851654) (lf 972862741596012564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040960235) (lf 3449251)) (node (node (lf 729109) (lf 9371954890327439704108) (lf 729109) (lf 729109)) (node (lf 5839167571) (lf 1098987171132375110) (lf 5839167571) (lf 5839167571)) (lf 16443662547) (lf 900827139401121836)) (node (node (lf 8486285992611741450374) (lf 138554572718204) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119311441764553) (lf 140747555078166) (lf 119311441764553) (lf 119311441764553)) (lf 1720444884832141374) (lf 1008922877850550356)) (node (node (lf 1548459) (lf 1144037459110920270) (lf 1548459) (lf 1548459)) (lf 8929278100447367282850) (lf 3309863) (lf 963875883843239964))) (node (node (node (lf 25840603750411) (lf 131952939434028) (lf 25840603750411) (lf 25840603750411)) (node (lf 57729259986953) (lf 140747891458070) (lf 57729259986953) (lf 57729259986953)) (lf 139104396091621) (lf 878297595318222876)) (node (node (lf 1302559) (lf 1008911881324986414) (lf 1302559) (lf 1302559)) (node (lf 12544308436063486509076) (lf 1071986464089030764) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 13798732086116386390102) (lf 900827139535339566)) (node (node (lf 26941055082509) (lf 117660629778510) (lf 26941055082509) (lf 26941055082509)) (node (lf 1826971) (lf 7969885260326791331908) (lf 1826971) (lf 1826971)) (lf 141304358904001) (lf 1135030264486920288)) (node (node (lf 8389107741) (lf 91269867290632) (lf 8389107741) (lf 8389107741)) (lf 16443613413) (lf 3342661) (lf 1144000075715428380)))) (node (node (node (node (lf 1138823) (lf 8264916051025648255006) (lf 1138823) (lf 1138823)) (node (lf 140750441922748) (lf 107762541953036) (lf 140750441922748) (lf 140750441922748)) (lf 15638257831) (lf 3539287)) (node (node (lf 117108525670547) (lf 783720898397323308) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053954476615417994) (lf 1098969578946330662) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 140203907735787) (lf 878296495940796446)) (node (node (lf 1368227) (lf 1080987067548958766) (lf 1368227) (lf 1368227)) (node (lf 65426781003799) (lf 140750776483848) (lf 65426781003799) (lf 65426781003799)) (lf 16577798361) (lf 16107700259)) (node (node (lf 130854635823274) (lf 1135017065582280776) (lf 130854635823274) (lf 130854635823274)) (lf 23623114840) (lf 3227913) (lf 819749700650762268))) (node (node (node (lf 4630814725) (lf 1008911880251244574) (lf 4630814725) (lf 4630814725)) (node (lf 97926681115943859833552900) (lf 118757658394638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638257833) (lf 3178857)) (node (node (lf 819742003734659206) (lf 7527172396562072010796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 61028197523471) (lf 1071964473856475204) (lf 61028197523471) (lf 61028197523471)) (lf 16175194345) (lf 12215189667)) (node (node (lf 1324114368157466630) (lf 963882482657837132) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 9076798001593970114710) (lf 7969669061156398088212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701) (lf 1135017070347386952)) (node (node (lf 1107989974220161190) (lf 9371909871923351961676) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1925349) (lf 3408159) (lf 105565331357724))) (node (node (node (lf 13355901063) (lf 9371900839435329765406) (lf 13355901063) (lf 13355901063)) (node (lf 127008023044231) (lf 1098963531162615828) (lf 127008023044231) (lf 127008023044231)) (lf 16040943787) (lf 3391869)) (node (node (lf 237595) (lf 918834391219273774) (lf 237595) (lf 237595)) (node (lf 14430150867) (lf 1044953871208480856) (lf 14430150867) (lf 14430150867)) (lf 8389566549) (lf 94568939372588)) (node (node (lf 11342758052) (lf 954873085050912840) (lf 11342758052) (lf 11342758052)) (node (lf 15101272277) (lf 1153040262869221412) (lf 15101272277) (lf 15101272277)) (lf 9445881521099734106334) (lf 1135023667417153620)) (node (node (lf 1564827) (lf 1144046260975550548) (lf 1564827) (lf 1564827)) (lf 7047258181) (lf 3178801) (lf 1144019868938387484))) (node (node (node (lf 43433863667727) (lf 918829992770109486) (lf 43433863667727) (lf 43433863667727)) (node (lf 57730333745161) (lf 891802896575283236) (lf 57730333745161) (lf 57730333745161)) (lf 132507057627309) (lf 900805692213452828)) (node (node (lf 10551816850382935736334) (lf 7527172397661583638574) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 134704738771141) (lf 675621309442588680) (lf 134704738771141) (lf 134704738771141)) (lf 17114783975) (lf 13087801526)) (node (node (lf 90673421238059478307651620) (lf 139650862661710) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9224371956932425629850) (lf 1153030369411907652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224686273) (lf 1144052852273938499)) (node (node (lf 12684992669) (lf 118753161601032) (lf 12684992669) (lf 12684992669)) (lf 16443547813) (lf 3293511) (lf 9298122869240100470812)))) (node (node (node (node (lf 1204363) (lf 7527055295275178770462) (lf 1204363) (lf 1204363)) (node (lf 680003) (lf 129752774836236) (lf 680003) (lf 680003)) (lf 16577781959) (lf 3473755)) (node (node (lf 116558702747794) (lf 9371729710346070769708) (lf 116558702747794) (lf 116558702747794)) (node (lf 1495254455082893380) (lf 108862053597232) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 140203907735727) (lf 954849988058832926)) (node (node (lf 10773348923200854310916) (lf 112163072426060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 135804250415303) (lf 1098997064119549960) (lf 135804250415303) (lf 135804250415303)) (lf 17248887001) (lf 138551351017539)) (node (node (lf 167129056133164) (lf 9371900862525073948744) (lf 167129056133164) (lf 167129056133164)) (lf 23623114840) (lf 3195149) (lf 8264916049926136627228))) (node (node (node (lf 107763146588293) (lf 7527172388865490616350) (lf 107763146588293) (lf 107763146588293)) (node (lf 117111478853765) (lf 138004682096654) (lf 117111478853765) (lf 117111478853765)) (lf 15638241449) (lf 3309933)) (node (node (lf 1543675913) (lf 7822338316140471222316) (lf 1543675913) (lf 1543675913)) (node (lf 12322920480632667160590) (lf 140750642962500) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 17248952553) (lf 109962438402120)) (node (node (lf 100616656707719) (lf 123157516910670) (lf 100616656707719) (lf 100616656707719)) (node (lf 53332287348809) (lf 1153029266679037972) (lf 53332287348809) (lf 53332287348809)) (lf 141304224719085) (lf 1135019269370642508)) (node (node (lf 9076653868811560468630) (lf 1144046260438679628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990887) (lf 3522847) (lf 1008906382558887964))) (node (node (node (lf 1006739467) (lf 9298167906335885885470) (lf 1006739467) (lf 1006739467)) (node (lf 8486466154191170060422) (lf 738675561106538518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68726792429645) (lf 3359103)) (node (node (lf 1269907) (lf 131953610571822) (lf 1269907) (lf 1269907)) (node (lf 1744981) (lf 140751985139800) (lf 1744981) (lf 1744981)) (lf 16980549861) (lf 131954482970668)) (node (node (lf 3154485291) (lf 112163071574092) (lf 3154485291) (lf 3154485291)) (node (lf 1558312546783019034) (lf 7305793449980110340134) (lf 1558312546783019034) (lf 1558312546783019034)) (lf 9408965512754617893054) (lf 131955757334595)) (node (node (lf 2056363) (lf 1144046261780856928) (lf 2056363) (lf 2056363)) (lf 7315693605) (lf 3359035) (lf 7896125283639350624284))) (node (node (node (lf 3422740499) (lf 16107700392) (lf 3422740499) (lf 3422740499)) (node (lf 14564270279) (lf 1062939682415673380) (lf 14564270279) (lf 14564270279)) (lf 9298240007368016167116) (lf 107212853329948)) (node (node (lf 12953313437) (lf 8265042160611307880494) (lf 12953313437) (lf 12953313437)) (node (lf 134704470204565) (lf 972859988789870600) (lf 134704470204565) (lf 134704470204565)) (lf 16577781943) (lf 138551552819324)) (node (node (lf 129754989961380) (lf 1008923977160851542) (lf 129754989961380) (lf 129754989961380)) (node (lf 16980353237) (lf 8560262136579375169606) (lf 16980353237) (lf 16980353237)) (lf 3187075) (lf 819742004069253148)) (node (node (lf 4228243487) (lf 129752774836232) (lf 4228243487) (lf 4228243487)) (lf 7986815079) (lf 3490125) (lf 9371954881531346681884))))) (node (node (node (node (node (lf 548871) (lf 783718704742776862) (lf 548871) (lf 548871)) (node (lf 17114341567) (lf 17181925384) (lf 17114341567) (lf 17114341567)) (lf 7449927719) (lf 3293523)) (node (node (lf 1946329107) (lf 1008923975550238806) (lf 1946329107) (lf 1946329107)) (node (lf 128107668906181) (lf 91269867372582) (lf 128107668906181) (lf 128107668906181)) (lf 9298240007367613317292) (lf 131951864864796)) (node (node (lf 1843393) (lf 1080976072432517166) (lf 1843393) (lf 1843393)) (node (lf 9003002017000365523092) (lf 972885277557686280) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310323383) (lf 12885540931)) (node (node (lf 61026049810447) (lf 1135030264285593696) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101321431) (lf 8707908156658962727000) (lf 15101321431) (lf 15101321431)) (lf 3326211) (lf 8264852999531353325596))) (node (node (node (lf 872488965) (lf 900819991636017182) (lf 872488965) (lf 872488965)) (node (lf 1613893) (lf 85222083428366) (lf 1613893) (lf 1613893)) (lf 197919140266084) (lf 3440993)) (node (node (lf 2080563219) (lf 131953610555436) (lf 2080563219) (lf 2080563219)) (node (lf 130305886871749) (lf 134150821412912) (lf 130305886871749) (lf 130305886871749)) (lf 1080995317913796782) (lf 1135014319085289502)) (node (node (lf 1026915284316102818) (lf 16107700406) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 135804653068439) (lf 972868784883023886) (lf 135804653068439) (lf 135804653068439)) (lf 2056315) (lf 109964249645128)) (node (node (lf 16308953267) (lf 9372081006510169096264) (lf 16308953267) (lf 16308953267)) (lf 843877) (lf 3424537) (lf 7379481341585722294300))) (node (node (node (lf 4764803079) (lf 7896125284738862252062) (lf 4764803079) (lf 4764803079)) (node (lf 1630279) (lf 85222083657748) (lf 1630279) (lf 1630279)) (lf 8855486620552901755048) (lf 3277175)) (node (node (lf 729111) (lf 963864884029276204) (lf 729111) (lf 729111)) (node (lf 1974473) (lf 1044943975603830854) (lf 1974473) (lf 1974473)) (lf 7986896979) (lf 783720897659125804)) (node (node (lf 127005338427527) (lf 131956429209696) (lf 127005338427527) (lf 127005338427527)) (node (lf 5973385289) (lf 1153051256911921172) (lf 5973385289) (lf 5973385289)) (lf 9335178535360133824700) (lf 16107724878)) (node (node (lf 94905178124558540946620442) (lf 131955757334606) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1925283) (lf 3162407) (lf 918839887569453084))) (node (node (node (lf 42334217805837) (lf 900814494748966956) (lf 42334217805837) (lf 42334217805837)) (node (lf 40136939708425) (lf 1044920335768289302) (lf 40136939708425) (lf 40136939708425)) (lf 132507057873069) (lf 92369916755996)) (node (node (lf 1279055281468424204) (lf 105564793847854) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12544308436063486623812) (lf 1099005862830047336) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2023543) (lf 107215270035502)) (node (node (lf 15772016811) (lf 1135019269169315916) (lf 15772016811) (lf 15772016811)) (node (lf 1810587) (lf 1071975465952673840) (lf 1810587) (lf 1810587)) (lf 17249067249) (lf 131956429054048)) (node (node (lf 1024061) (lf 85222083428360) (lf 1024061) (lf 1024061)) (lf 16443580645) (lf 3195205) (lf 1008892084881047580)))) (node (node (node (node (lf 1204357) (lf 864785697058684958) (lf 1204357) (lf 1204357)) (node (lf 12819226783) (lf 90170355646476) (lf 12819226783) (lf 12819226783)) (lf 16040927463) (lf 3473749)) (node (node (lf 696341) (lf 864786797509853228) (lf 696341) (lf 696341)) (node (lf 99740291179273090748661770) (lf 1044926383417786406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826438291535) (lf 1144000075715338268)) (node (node (lf 352291) (lf 1080980470479093806) (lf 352291) (lf 352291)) (node (lf 48934106488855) (lf 1044943972181000200) (lf 48934106488855) (lf 48934106488855)) (lf 16577896665) (lf 117660831973462)) (node (node (lf 104465350082726) (lf 1144052856703139964) (lf 104465350082726) (lf 104465350082726)) (lf 17114587295) (lf 3514795) (lf 783718704608559132))) (node (node (node (lf 2483134469) (lf 105563720106014) (lf 2483134469) (lf 2483134469)) (node (lf 97926090784102505085681668) (lf 10402267150) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 197919140249672) (lf 3195235)) (node (node (lf 118209782145171) (lf 131954281644076) (lf 118209782145171) (lf 118209782145171)) (node (lf 61028197556295) (lf 972885282054144068) (lf 61028197556295) (lf 61028197556295)) (lf 141303419363565) (lf 95668786454574)) (node (node (lf 1368103) (lf 1008916279908368456) (lf 1368103) (lf 1368103)) (node (lf 9076798002144061571222) (lf 1071975465952673806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089211) (lf 963880284506996808)) (node (node (lf 7852040213) (lf 1080980472492359756) (lf 7852040213) (lf 7852040213)) (lf 942147) (lf 3490077) (lf 8264925057125391384604))) (node (node (node (lf 4764917767) (lf 1008893184392675358) (lf 4764917767) (lf 4764917767)) (node (lf 98531217821732469624815622) (lf 1044920335634071572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906726091) (lf 3187075)) (node (node (lf 729097) (lf 1144046258291195948) (lf 729097) (lf 729097)) (node (lf 7718215763) (lf 1107994370387132486) (lf 7718215763) (lf 7718215763)) (lf 9224480056519836713138) (lf 918828887084204067)) (node (node (lf 8486322021408760414342) (lf 139654084345982) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564384981) (lf 8781623039076013375510) (lf 14564384981) (lf 14564384981)) (lf 1720444884832075838) (lf 131955623100483)) (node (node (lf 1548443) (lf 138554572243022) (lf 1548443) (lf 1548443)) (lf 1876069) (lf 3326247) (lf 1008911880117026844))) (node (node (node (lf 43432789794827) (lf 100067236446254) (lf 43432789794827) (lf 43432789794827)) (node (lf 57730333745221) (lf 747687708499165220) (lf 57730333745221) (lf 57730333745221)) (lf 132507057823917) (lf 107214598799388)) (node (node (lf 1288046537603203086) (lf 131954281660462) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 119311307530389) (lf 1099008061853302892) (lf 119311307530389) (lf 119311307530389)) (lf 17114783987) (lf 918841538044854318)) (node (node (lf 59926672416805) (lf 123158187999310) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728715) (lf 8560181070686570725444) (lf 1728715) (lf 1728715)) (lf 17249050865) (lf 1144037459110920259)) (node (node (lf 12953559213) (lf 10402267144) (lf 12953559213) (lf 12953559213)) (lf 15906676933) (lf 3162439) (lf 8265096193911231774748)))) (node (node (node (node (lf 1204359) (lf 1080958479172468766) (lf 1204359) (lf 1204359)) (node (lf 565315) (lf 108862053597196) (lf 565315) (lf 565315)) (lf 16577847527) (lf 3359067)) (node (node (lf 117108525670533) (lf 7895990184446622285868) (lf 117108525670533) (lf 117108525670533)) (node (lf 1679437) (lf 1107976778201088038) (lf 1679437) (lf 1679437)) (lf 132507192090799) (lf 107214598815774)) (node (node (lf 1400995) (lf 9298167915131978907694) (lf 1400995) (lf 1400995)) (node (lf 65426780905495) (lf 1044953867785797640) (lf 65426780905495) (lf 65426780905495)) (lf 17248985321) (lf 16107700291)) (node (node (lf 130854635823270) (lf 1144024264971239496) (lf 130854635823270) (lf 130854635823270)) (lf 23623114840) (lf 3293449) (lf 864785696924467228))) (node (node (node (lf 11074183301) (lf 131954281529374) (lf 11074183301) (lf 11074183301)) (node (lf 117111747322053) (lf 127553751547918) (lf 117111747322053) (lf 117111747322053)) (lf 16175145189) (lf 3211625)) (node (node (lf 963857191810515078) (lf 7896107278036934131756) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1504262753983479878) (lf 1098986071620747332) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 17248952559) (lf 13087719592)) (node (node (lf 100617059377319) (lf 1008918478931624012) (lf 100617059377319) (lf 100617059377319)) (node (lf 1777753) (lf 1153003977911222292) (lf 1777753) (lf 1777753)) (lf 1711436586065756268) (lf 1144024269602144328)) (node (node (lf 1107989974220161174) (lf 1080987069562224716) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1876163) (lf 3440927) (lf 918834390011314204))) (node (node (node (lf 13356032135) (lf 1080981568916996126) (lf 13356032135) (lf 13356032135)) (node (lf 1035945575462789314) (lf 140747420688404) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9224444023324234301610) (lf 3416479)) (node (node (lf 253979) (lf 954863188238303278) (lf 253979) (lf 253979)) (node (lf 16309199059) (lf 1062968269717995608) (lf 16309199059) (lf 16309199059)) (lf 16980549875) (lf 107213927071788)) (node (node (lf 127554691580068) (lf 1008916280579457096) (lf 127554691580068) (lf 127554691580068)) (node (lf 14564368585) (lf 1153056755543883812) (lf 14564368585) (lf 14564368585)) (lf 9445881521099734106302) (lf 1144030862041055299)) (node (node (lf 1466539) (lf 9372081013107238862932) (lf 1466539) (lf 1466539)) (lf 7047258149) (lf 3211569) (lf 8265042150715703230492))) (node (node (node (lf 9961448981879698046982) (lf 954858789789138990) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 13490512069) (lf 1130512369127571492) (lf 13490512069) (lf 13490512069)) (lf 139104127590605) (lf 900827138327379996)) (node (node (lf 14966579351) (lf 900815588220796974) (lf 14966579351) (lf 14966579351)) (node (lf 119311307415701) (lf 972858889278226440) (lf 119311307415701) (lf 119311307415701)) (lf 17114783959) (lf 109964250497096)) (node (node (lf 103365704237220) (lf 1008922877649223764) (lf 103365704237220) (lf 103365704237220)) (node (lf 16980386013) (lf 8560262135479863541828) (lf 16980386013) (lf 16980386013)) (lf 17248952513) (lf 1144052856904466556)) (node (node (lf 16980091053) (lf 118757658394632) (lf 16980091053) (lf 16980091053)) (lf 15369543845) (lf 3162443) (lf 9371909845535072895004)))) (node (node (node (node (lf 1335443) (lf 783713201815928862) (lf 1335443) (lf 1335443)) (node (lf 1614019) (lf 130852286480396) (lf 1614019) (lf 1614019)) (lf 16577781927) (lf 3539291)) (node (node (lf 116558232961156) (lf 105565331488812) (lf 116558232961156) (lf 116558232961156)) (node (lf 1495237412451287052) (lf 118757658394672) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 140203773485231) (lf 954870333990141982)) (node (node (lf 95119098552453) (lf 12886392910) (lf 95119098552453) (lf 95119098552453)) (node (lf 119311441649815) (lf 1108004263508508680) (lf 119311441649815) (lf 119311441649815)) (lf 1153056760913527000) (lf 138551552901244)) (node (node (lf 20401496110) (lf 1080981571735568456) (lf 20401496110) (lf 20401496110)) (lf 1843423) (lf 3244301) (lf 1080958479038251036))) (node (node (node (lf 1105927) (lf 900806792127774750) (lf 1105927) (lf 1105927)) (node (lf 8412670172896167502018) (lf 134150821412878) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16175145161) (lf 3285391)) (node (node (lf 188437) (lf 8265060173910305767468) (lf 188437) (lf 188437)) (node (lf 1679561) (lf 140750642700356) (lf 1679561) (lf 1679561)) (lf 1153054011731837160) (lf 109964250382408)) (node (node (lf 127005875314855) (lf 16107618382) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510288983) (lf 7969885233938512265236) (lf 6510288983) (lf 6510288983)) (lf 9445872513900345131228) (lf 1144026463994478659)) (node (node (lf 516157) (lf 131955623100494) (lf 516157) (lf 516157)) (lf 1892547) (lf 3178789) (lf 131953610424348))) (node (node (node (lf 111062084173963) (lf 1135039058096914462) (lf 111062084173963) (lf 111062084173963)) (node (lf 1035945575395639430) (lf 85222217875478) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 59930162339885) (lf 3383707)) (node (node (lf 1269899) (lf 1135007173333450798) (lf 1269899) (lf 1269899)) (node (lf 64327135158341) (lf 140751984877656) (lf 64327135158341) (lf 64327135158341)) (lf 16980549845) (lf 1135014320024813612)) (node (node (lf 11745468587) (lf 954875284074168396) (lf 11745468587) (lf 11745468587)) (node (lf 1827037) (lf 8560181054193896308774) (lf 1827037) (lf 1827037)) (lf 17249067261) (lf 131955758227542)) (node (node (lf 9224227824150015983770) (lf 1144052859924365436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7852564549) (lf 3391803) (lf 8265060165114212745244))) (node (node (node (lf 10134659219) (lf 1008916278968844360) (lf 10134659219) (lf 10134659219)) (node (lf 15638012103) (lf 1071946881670430756) (lf 15638012103) (lf 15638012103)) (lf 9298240007368016167084) (lf 954870333855924252)) (node (node (lf 1581215) (lf 1080973873409228846) (lf 1581215) (lf 1581215)) (node (lf 9003002018649834406084) (lf 1071939182068416520) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577650871) (lf 139651064447102)) (node (node (lf 1433647) (lf 131955758202966) (lf 1433647) (lf 1433647)) (node (lf 14832803997) (lf 8707836089169320017990) (lf 14832803997) (lf 14832803997)) (lf 3195139) (lf 864778000342958108)) (node (node (lf 8523341871) (lf 130852286480392) (lf 8523341871) (lf 8523341871)) (lf 7047274567) (lf 3359055) (lf 1135039057962696732))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105564391850014) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819292335) (lf 10401988620) (lf 12819292335) (lf 12819292335)) (lf 7986798663) (lf 3342675)) (node (node (lf 1946329107) (lf 131955758006358) (lf 1946329107) (lf 1946329107)) (node (lf 15638143177) (lf 882796796832153638) (lf 15638143177) (lf 15638143177)) (lf 1957999) (lf 131954482839580)) (node (node (lf 123158188507292) (lf 9371864819434403758126) (lf 123158188507292) (lf 123158188507292)) (node (lf 9003002018649834291348) (lf 1044942872669356040) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204310192311) (lf 13087801422)) (node (node (lf 61026049777679) (lf 1144037463540351072) (lf 61026049777679) (lf 61026049777679)) (node (lf 17114603743) (lf 1153049062452035672) (lf 17114603743) (lf 17114603743)) (lf 3416479) (lf 1080950782456741916))) (node (node (node (lf 1409359877) (lf 1008906382693105694) (lf 1409359877) (lf 1409359877)) (node (lf 46734412161093) (lf 85222217662478) (lf 46734412161093) (lf 46734412161093)) (lf 1621353597059760200) (lf 3490145)) (node (node (lf 2080563207) (lf 105564659630124) (lf 2080563207) (lf 2080563207)) (node (lf 15906480325) (lf 135250333057072) (lf 15906480325) (lf 15906480325)) (lf 1144046262788374702) (lf 1144001175226966046)) (node (node (lf 8412490009117514285188) (lf 138551351492732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 135804116066455) (lf 140748628738062) (lf 135804116066455) (lf 135804116066455)) (lf 1024123) (lf 954873077803057219)) (node (node (lf 303125) (lf 1008918473160114252) (lf 303125) (lf 303125)) (lf 827427) (lf 3375389) (lf 7527055294175667142684))) (node (node (node (lf 1543626759) (lf 8265060166213724373022) (lf 1543626759) (lf 1543626759)) (node (lf 47834058006599) (lf 882790749048438804) (lf 47834058006599) (lf 47834058006599)) (lf 7449976939) (lf 3309943)) (node (node (lf 172041) (lf 1008900880974069804) (lf 172041) (lf 172041)) (node (lf 1974497) (lf 1062958374113345606) (lf 1974497) (lf 1974497)) (lf 7718199347) (lf 878297596391964716)) (node (node (lf 6715398561535624495238) (lf 1135030263614505056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6510288969) (lf 1153055654958497812) (lf 6510288969) (lf 6510288969)) (lf 2089087) (lf 138551552344142)) (node (node (lf 1564861) (lf 131956428505166) (lf 1564861) (lf 1564861)) (lf 1990851) (lf 3211559) (lf 105563585888284))) (node (node (node (lf 9887652997285959254020) (lf 918828893258481708) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 57730333745223) (lf 1062934734277804054) (lf 57730333745223) (lf 57730333745223)) (lf 139104127639757) (lf 878296495806578716)) (node (node (lf 10478020865789331144716) (lf 954868685796442158) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12544182333624451366932) (lf 1108013062084804712) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 13798732086116386390102) (lf 900815587817930787)) (node (node (lf 8633859947400709554314) (lf 1144026468424073292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1827027) (lf 140751984590896) (lf 1827027) (lf 1827027)) (lf 17249067233) (lf 131956429316192)) (node (node (lf 4094009373) (lf 85222217662472) (lf 4094009373) (lf 4094009373)) (lf 15638241477) (lf 3227973) (lf 131951864954908)))) (node (node (node (node (lf 1335429) (lf 7527046288075924013086) (lf 1335429) (lf 1335429)) (node (lf 17114325167) (lf 91269867290636) (lf 17114325167) (lf 17114325167)) (lf 16577798375) (lf 3359063)) (node (node (lf 1946329093) (lf 7379481350381815316524) (lf 1946329093) (lf 1946329093)) (node (lf 15772262603) (lf 1062940781927301158) (lf 15772262603) (lf 15772262603)) (lf 69826438291503) (lf 1144021518205829148)) (node (node (lf 417827) (lf 1080981569990737966) (lf 417827) (lf 417827)) (node (lf 65426781003847) (lf 1062958370958917640) (lf 65426781003847) (lf 65426781003847)) (lf 17249001705) (lf 123158187999299)) (node (node (lf 1071961176664260774) (lf 7896125307828606435400) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1144037465621446814) (lf 3178761) (lf 1008898685977493532))) (node (node (node (lf 4630618117) (lf 954868684722700318) (lf 4630618117) (lf 4630618117)) (node (lf 97926681079912863791333380) (lf 107762541953038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175145191) (lf 3260771)) (node (node (lf 118209782210711) (lf 1135012670757371948) (lf 118209782210711) (lf 118209782210711)) (node (lf 43435743043599) (lf 1044942876092203076) (lf 43435743043599) (lf 43435743043599)) (lf 16175194349) (lf 107214062026798)) (node (node (lf 1324083581831888902) (lf 131954818596936) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 9076770979996205891734) (lf 140751984590862) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056435) (lf 1008916280780783688)) (node (node (lf 135801968320663) (lf 8265105227498765598796) (lf 135801968320663) (lf 135801968320663)) (lf 106994141370981130044981282) (lf 3522845) (lf 1080959578549895196))) (node (node (node (lf 4765048839) (lf 131951999172638) (lf 4765048839) (lf 4765048839)) (node (lf 98531217821735768159698950) (lf 1062934734143586324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906726059) (lf 3219847)) (node (node (lf 1261056275651919880) (lf 105565331505198) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 5704933395) (lf 140750777180230) (lf 5704933395) (lf 5704933395)) (lf 2007157) (lf 918828892922937388)) (node (node (lf 8486322024707295297670) (lf 1144052856032051324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101272279) (lf 1153040261929697302) (lf 15101272279) (lf 15101272279)) (lf 14093884496544902529086) (lf 131955624009812)) (node (node (lf 1564851) (lf 139654083887182) (lf 1564851) (lf 1564851)) (lf 7315726437) (lf 3391789) (lf 131954281512988))) (node (node (node (lf 25840603750407) (lf 105564794585134) (lf 25840603750407) (lf 25840603750407)) (node (lf 48933166948361) (lf 90170355744804) (lf 48933166948361) (lf 48933166948361)) (lf 139104396091597) (lf 105563585798172)) (node (node (lf 1288063580369010710) (lf 1135012670891589678) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 117112149942421) (lf 1099009161364930670) (lf 117112149942421) (lf 117112149942421)) (lf 16577880279) (lf 131954482987054)) (node (node (lf 59926672416781) (lf 16107700302) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728667) (lf 9002902928456405270596) (lf 1728667) (lf 1728667)) (lf 17249050849) (lf 138554572824700)) (node (node (lf 12953559197) (lf 107762541953032) (lf 12953559197) (lf 12953559197)) (lf 15906676901) (lf 3211591) (lf 1080980469271134236)))) (node (node (node (node (lf 1335431) (lf 864786796570329118) (lf 1335431) (lf 1335431)) (node (lf 581699) (lf 118757658394636) (lf 581699) (lf 581699)) (lf 16040911047) (lf 3391835)) (node (node (lf 85771907383428) (lf 8264925065921484406828) (lf 85771907383428) (lf 85771907383428)) (node (lf 59928551710789) (lf 140748629696550) (lf 59928551710789) (lf 59928551710789)) (lf 140203907735783) (lf 105563720015902)) (node (node (lf 1466531) (lf 9372080992216517935150) (lf 1466531) (lf 1466531)) (node (lf 12617969311018801217558) (lf 1062968266563715080) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 17248985305) (lf 16107724992)) (node (node (lf 1071961176664260774) (lf 8265096218100487585864) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 23623114840) (lf 3326217) (lf 7527046286976412385308))) (node (node (node (lf 13221666949) (lf 1135012669817847838) (lf 13221666949) (lf 13221666949)) (node (lf 112713432342661) (lf 129752774836238) (lf 112713432342661) (lf 112713432342661)) (lf 132506789388457) (lf 3309929)) (node (node (lf 963870386419851410) (lf 1080973873275011116) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1504245711217672206) (lf 1107993270875504708) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 16175177961) (lf 12886278307)) (node (node (lf 96218610196615) (lf 131955087032396) (lf 96218610196615) (lf 96218610196615)) (node (lf 53332287348821) (lf 140747420860436) (lf 53332287348821) (lf 53332287348821)) (lf 1711436586065756220) (lf 954875284275494988)) (node (node (lf 1107986125593821334) (lf 9371954907919625748556) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1876131) (lf 3473695) (lf 100066027749404))) (node (node (node (lf 108862792450183) (lf 9371909846634584522782) (lf 108862792450183) (lf 108862792450183)) (node (lf 963880284776317062) (lf 140747891441684) (lf 963880284776317062) (lf 963880284776317062)) (lf 1941613) (lf 3473789)) (node (node (lf 1286299) (lf 963870387493060654) (lf 1286299) (lf 1286299)) (node (lf 14430134419) (lf 1071975468972752984) (lf 14430134419) (lf 14430134419)) (lf 16443662549) (lf 963864889196724268)) (node (node (lf 15570641062) (lf 131954818678856) (lf 15570641062) (lf 15570641062)) (node (lf 1008925627905638600) (lf 972868784883105830) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 9445881521099733975230) (lf 1144030866671910996)) (node (node (lf 1466523) (lf 1135039061855010902) (lf 1466523) (lf 1466523)) (lf 7852630117) (lf 3244337) (lf 1080973872201269276))) (node (node (node (lf 9961593105863866925062) (lf 131953073651758) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 119310502125765) (lf 972867689868099620) (lf 119310502125765) (lf 119310502125765)) (lf 139104127590573) (lf 918841536836894748)) (node (node (lf 999903581552459926) (lf 7822320302841473335342) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 134704738771093) (lf 1071938082556772360) (lf 134704738771093) (lf 134704738771093)) (lf 17114783927) (lf 123157516910659)) (node (node (lf 129753983303844) (lf 131955623985236) (lf 129753983303844) (lf 129753983303844)) (node (lf 15101304989) (lf 1153040265016705092) (lf 15101304989) (lf 15101304989)) (lf 9482770506746634698944) (lf 6346391615862070296604)) (node (node (lf 16980091037) (lf 118755510910984) (lf 16980091037) (lf 16980091037)) (lf 1892455) (lf 3391821) (lf 1080987066340999196)))) (node (node (node (node (lf 1597587) (lf 7822203200455068467230) (lf 1597587) (lf 1597587)) (node (lf 1630403) (lf 134150821412876) (lf 1630403) (lf 1630403)) (lf 15503777959) (lf 3318163)) (node (node (lf 954848892909928580) (lf 100067101491244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1495254455082893324) (lf 127553751547952) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 140203773452463) (lf 963857187447791646)) (node (node (lf 125905692598437) (lf 116561118937172) (lf 125905692598437) (lf 125905692598437)) (node (lf 135804116164807) (lf 140751984590856) (lf 135804116164807) (lf 135804116164807)) (lf 140753999134952) (lf 139650862661699)) (node (node (lf 20401496108) (lf 9298167929425630068808) (lf 20401496108) (lf 20401496108)) (lf 1843421) (lf 3162383) (lf 9371720694350722990108))) (node (node (node (lf 1006706695) (lf 1080973872335487006) (lf 1006706695) (lf 1006706695)) (node (lf 8412634141899923931268) (lf 17181138958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175145129) (lf 3482023)) (node (node (lf 5972877333) (lf 1080976072298299436) (lf 5972877333) (lf 5972877333)) (node (lf 1843405) (lf 140754334285892) (lf 1843405) (lf 1843405)) (lf 1990771) (lf 112161461657676)) (node (node (lf 127004935774343) (lf 1144030865799495764) (lf 127004935774343) (lf 127004935774343)) (node (lf 5973401673) (lf 1153030366190682132) (lf 5973401673) (lf 5973401673)) (lf 9445872513900345131196) (lf 116561319460942)) (node (node (lf 1007677) (lf 1135023662652096590) (lf 1007677) (lf 1007677)) (lf 1892515) (lf 3195173) (lf 1135007172125491228))) (node (node (node (lf 42333143932939) (lf 1144046257351671838) (lf 42333143932939) (lf 42333143932939)) (node (lf 1646665) (lf 891797948437413910) (lf 1646665) (lf 1646665)) (lf 68726792233005) (lf 3408255)) (node (node (lf 1286173) (lf 1144014372588208174) (lf 1286173) (lf 1286173)) (node (lf 64327403610181) (lf 140754334449752) (lf 64327403610181) (lf 64327403610181)) (lf 16443547861) (lf 107214598946862)) (node (node (lf 11611234443) (lf 963882483328925772) (lf 11611234443) (lf 11611234443)) (node (lf 1810643) (lf 8781623047872106397734) (lf 1810643) (lf 1810643)) (lf 141304359002353) (lf 1135024762163740739)) (node (node (lf 1548349) (lf 10402881544) (lf 1548349) (lf 1548349)) (lf 7852564517) (lf 3350935) (lf 1080976071224557596))) (node (node (node (lf 14161191059) (lf 131954818482248) (lf 14161191059) (lf 14161191059)) (node (lf 128107668906183) (lf 1098968479434702884) (lf 128107668906183) (lf 128107668906183)) (lf 8855504637150434525356) (lf 963856087936163868)) (node (node (lf 1843359) (lf 9298059828740921819182) (lf 1843359) (lf 1843359)) (node (lf 8117540287063797563540) (lf 140747554865160) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204310421719) (lf 109964250579016)) (node (node (lf 26941189316623) (lf 1135024766727454806) (lf 26941189316623) (lf 26941189316623)) (node (lf 16980353229) (lf 1153040265150922822) (lf 16980353229) (lf 16980353229)) (lf 3219847) (lf 7526983236581629083676)) (node (node (lf 8523341855) (lf 134150821412872) (lf 8523341855) (lf 8523341855)) (lf 7047274535) (lf 3408207) (lf 1144046257217454108))))) (node (node (node (node (node (lf 1106053) (lf 1008898686111711262) (lf 1106053) (lf 1106053)) (node (lf 12819292319) (lf 85222083428364) (lf 12819292319) (lf 12819292319)) (lf 7986798631) (lf 3391829)) (node (node (lf 237589) (lf 131956429095008) (lf 237589) (lf 237589)) (node (lf 1044953874296258756) (lf 891803996086911014) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 69826438324303) (lf 1134992876326379548)) (node (node (lf 303139) (lf 963865983540903982) (lf 303139) (lf 303139)) (node (lf 1761367) (lf 140750642249736) (lf 1761367) (lf 1761367)) (lf 17249001717) (lf 116561320345684)) (node (node (lf 91277957943849737030778894) (lf 138554572800124) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 17114587351) (lf 1153055659521900632) (lf 17114587351) (lf 17114587351)) (lf 3449251) (lf 9297870667660967264284))) (node (node (node (lf 2483101701) (lf 900825489194156062) (lf 2483101701) (lf 2483101701)) (node (lf 55531042086981) (lf 90170355646478) (lf 55531042086981) (lf 55531042086981)) (lf 1621353597059760200) (lf 3514795)) (node (node (lf 5838725143) (lf 963875884916981804) (lf 5838725143) (lf 5838725143)) (node (lf 130306960629957) (lf 17181138992) (lf 130306960629957) (lf 130306960629957)) (lf 1144046262788341934) (lf 94569275613228)) (node (node (lf 1026913085091496068) (lf 139650863120510) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9076798002144061571270) (lf 118753161773070) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1040507) (lf 954873085252239432)) (node (node (lf 958501) (lf 131955086180428) (lf 958501) (lf 958501)) (lf 843843) (lf 3391773) (lf 783712102304301084))) (node (node (node (lf 2617368583) (lf 1080976071358775326) (lf 2617368583) (lf 2617368583)) (node (lf 98530627489893313900199942) (lf 891797948303196180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315742795) (lf 3342711)) (node (node (lf 5972860937) (lf 1080981569856520236) (lf 5972860937) (lf 5972860937)) (node (lf 131956429390024) (lf 1071965573368102982) (lf 131956429390024) (lf 131956429390024)) (lf 16577896691) (lf 900814494413422636)) (node (node (lf 8486322024707362447522) (lf 1144037462869262432) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 123709622509781) (lf 1153056754470141972) (lf 123709622509781) (lf 123709622509781)) (lf 1720444884832141422) (lf 963886874261880899)) (node (node (lf 1548467) (lf 1135030259721961550) (lf 1548467) (lf 1548467)) (lf 1990819) (lf 3227943) (lf 954868684588482588))) (node (node (node (lf 9887797121270128132100) (lf 94569274916908) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 48933166964745) (lf 1071941933532561430) (lf 48933166964745) (lf 48933166964745)) (lf 139104127639725) (lf 783712101566103580)) (node (node (lf 990895282651873428) (lf 963875885051199534) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12544308436063486623764) (lf 140753058881640) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1684411689229664342) (lf 900815593925050414)) (node (node (lf 1417261) (lf 116561118134350) (lf 1417261) (lf 1417261)) (node (lf 1827019) (lf 140753461166128) (lf 1827019) (lf 1827019)) (lf 17249067201) (lf 1135030259721961539)) (node (node (lf 8389107757) (lf 90170355646472) (lf 8389107757) (lf 8389107757)) (lf 15638241445) (lf 3293509) (lf 1134992876326469660)))) (node (node (node (node (lf 1597573) (lf 7895981169550786134046) (lf 1597573) (lf 1597573)) (node (lf 17114325151) (lf 10402267148) (lf 17114325151) (lf 17114325151)) (lf 15638257863) (lf 3424599)) (node (node (lf 5704491029) (lf 7527055302971760164908) (lf 5704491029) (lf 5704491029)) (node (lf 13758980235) (lf 1071947981182058534) (lf 13758980235) (lf 13758980235)) (lf 69826438094895) (lf 774708756708950046)) (node (node (lf 1351843) (lf 9298122879135705120814) (lf 1351843) (lf 1351843)) (node (lf 47834326425623) (lf 1098987168514752520) (lf 47834326425623) (lf 47834326425623)) (lf 17249001689) (lf 123158390112352)) (node (node (lf 130853629149350) (lf 131954817744968) (lf 130853629149350) (lf 130853629149350)) (lf 1843297) (lf 3211529) (lf 131952670900252))) (node (node (node (lf 4630683653) (lf 963875883977457694) (lf 4630683653) (lf 4630683653)) (node (lf 97926681115941660810297348) (lf 108862053597198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257865) (lf 3309923)) (node (node (lf 118209782145159) (lf 1144019870012129324) (lf 118209782145159) (lf 118209782145159)) (node (lf 61028197556239) (lf 1062957274601717828) (lf 61028197556239) (lf 61028197556239)) (lf 141303419363561) (lf 12215189539)) (node (node (lf 10847144907794593103878) (lf 112162400485452) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9076798002144061472918) (lf 140753461166094) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056427) (lf 131954818703432)) (node (node (lf 855784546461073558) (lf 1080981572004003916) (lf 855784546461073558) (lf 855784546461073558)) (lf 1892581) (lf 3359007) (lf 9371729701549977747484))) (node (node (node (lf 11208417415) (lf 1080980469405351966) (lf 11208417415) (lf 11208417415)) (node (lf 127008023060679) (lf 1071941933398343700) (lf 127008023060679) (lf 127008023060679)) (lf 16040943819) (lf 3375485)) (node (node (lf 1269787) (lf 900819992709759022) (lf 1269787) (lf 1269787)) (node (lf 102158438002440724053245970) (lf 140754334302278) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8389566579) (lf 918841537910636588)) (node (node (lf 128104447402149) (lf 109964048318536) (lf 128104447402149) (lf 128104447402149)) (node (lf 123709622493385) (lf 7305793448880598712356) (lf 123709622493385) (lf 123709622493385)) (lf 141304358953199) (lf 1135023662652096579)) (node (node (lf 1564843) (lf 1080981572540874836) (lf 1564843) (lf 1564843)) (lf 7852597349) (lf 3457327) (lf 1135012669683630108))) (node (node (node (lf 43432789794823) (lf 900815594260594734) (lf 43432789794823) (lf 43432789794823)) (node (lf 57729259970569) (lf 882795697320525860) (lf 57729259970569) (lf 57729259970569)) (lf 139104396091565) (lf 107215269888028)) (node (node (lf 1288063580369010702) (lf 1144019870146347054) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 121510599237781) (lf 1108016360619688046) (lf 121510599237781) (lf 121510599237781)) (lf 16577880247) (lf 1135014320159031342)) (node (node (lf 59926403915789) (lf 138551351017550) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663131) (lf 9076689904751377694788) (lf 1663131) (lf 1663131)) (lf 17249050817) (lf 139654083887171)) (node (node (lf 16980123837) (lf 108862053597192) (lf 16980123837) (lf 16980123837)) (lf 16443547845) (lf 3227975) (lf 1080981568782778396)))) (node (node (node (node (lf 1597575) (lf 7379481342685233922078) (lf 1597575) (lf 1597575)) (node (lf 614467) (lf 127553751547916) (lf 614467) (lf 614467)) (lf 16040911015) (lf 3440987)) (node (node (lf 954848892909928580) (lf 1080959579623637036) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 59928551661581) (lf 107762541953072) (lf 59928551661581) (lf 59928551661581)) (lf 132507192058031) (lf 107215269904414)) (node (node (lf 1351717) (lf 109964049170504) (lf 1351717) (lf 1351717)) (node (lf 12618104419007622332438) (lf 1071975465952673800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16443580633) (lf 138551351017507)) (node (node (lf 167129056133164) (lf 1080980472223924296) (lf 167129056133164) (lf 167129056133164)) (lf 2883681) (lf 3178765) (lf 7895981168451274506268))) (node (node (node (lf 13221798021) (lf 1144019869072605214) (lf 13221798021) (lf 13221798021)) (node (lf 125908377215173) (lf 130852286480398) (lf 125908377215173) (lf 125908377215173)) (lf 15638241481) (lf 3342697)) (node (node (lf 963870386419851398) (lf 918828887218683948) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1504262753983479822) (lf 140750642249755) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 17248952557) (lf 13087801512)) (node (node (lf 127005338443943) (lf 116560447045710) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973401685) (lf 7969876226739257507860) (lf 5973401685) (lf 5973401685)) (lf 1711436586065690684) (lf 963882476215304259)) (node (node (lf 1107989974220062870) (lf 1135039061183922252) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1925351) (lf 3490079) (lf 963870386285101084))) (node (node (node (lf 1188989884648439812) (lf 1080987066475216926) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1035937878814244998) (lf 140747421474836) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 68726792478797) (lf 3506557)) (node (node (lf 1302683) (lf 1008906383766847534) (lf 1302683) (lf 1302683)) (node (lf 8929188018558074372242) (lf 1108004265991782488) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139104664576213) (lf 131952939393068)) (node (node (lf 15570641060) (lf 1144024269400817736) (lf 15570641060) (lf 15570641060)) (node (lf 680011) (lf 140748628820006) (lf 680011) (lf 680011)) (lf 9445881521099197104318) (lf 1008923970718318659)) (node (node (lf 1400987) (lf 1144046261109768278) (lf 1400987) (lf 1400987)) (lf 7315693637) (lf 3309873) (lf 918820091125661724))) (node (node (node (lf 1543675923) (lf 123158188589152) (lf 1543675923) (lf 1543675923)) (node (lf 128106595147973) (lf 1044925283906158628) (lf 128106595147973) (lf 128106595147973)) (lf 139104127393965) (lf 85767142006812)) (node (node (lf 1302685) (lf 7896107279136445759534) (lf 1302685) (lf 1302685)) (node (lf 121510330671253) (lf 140747420631048) (lf 121510330671253) (lf 121510330671253)) (lf 16577781975) (lf 123158390030432)) (node (node (lf 129754989961386) (lf 1144030866470584404) (lf 129754989961386) (lf 129754989961386)) (node (lf 14832804045) (lf 1153049061109858372) (lf 14832804045) (lf 14832804045)) (lf 3162371) (lf 6420178592157042720796)) (node (node (lf 1564735) (lf 127553751547912) (lf 1564735) (lf 1564735)) (lf 7449944167) (lf 3457357) (lf 9298167905236374257692)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080959578684112926) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1663171) (lf 135250333057036) (lf 1663171) (lf 1663171)) (lf 9076870068535266164902) (lf 3375457)) (node (node (lf 116558702747780) (lf 963870387358842924) (lf 116558702747780) (lf 116558702747780)) (node (lf 1495254455082844172) (lf 129752774836272) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 1144046262788374758) (lf 1008893184392585246)) (node (node (lf 125905424130181) (lf 117660630564950) (lf 125905424130181) (lf 125905424130181)) (node (lf 118211661586583) (lf 1062977062656868360) (lf 118211661586583) (lf 118211661586583)) (lf 140753999134936) (lf 139651064529022)) (node (node (lf 1466419) (lf 9371954905720602493000) (lf 1466419) (lf 1466419)) (lf 1843417) (lf 3244303) (lf 819750800162406428))) (node (node (node (lf 1543577607) (lf 9371846796239801221150) (lf 1543577607) (lf 1543577607)) (node (lf 8412670170696942895236) (lf 738675560972320788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132506789159081) (lf 3211639)) (node (node (lf 188425) (lf 9298077842039919706156) (lf 188425) (lf 188425)) (node (lf 1974477) (lf 972886381565771846) (lf 1974477) (lf 1974477)) (lf 7986913395) (lf 783720896249823267)) (node (node (lf 100617059360903) (lf 1008923976489762902) (lf 100617059360903) (lf 100617059360903)) (node (lf 53332287332425) (lf 8781623037976501747732) (lf 53332287332425) (lf 53332287332425)) (lf 9445872513900345000124) (lf 123151745400899)) (node (node (lf 516123) (lf 1144030862041055310) (lf 516123) (lf 516123)) (lf 1990891) (lf 3227941) (lf 1144014371380248604))) (node (node (node (lf 42333143932933) (lf 9372080983420424912926) (lf 42333143932933) (lf 42333143932933)) (node (lf 48933166964805) (lf 972862741730230294) (lf 48933166964805) (lf 48933166964805)) (lf 13429720636300764741676) (lf 3506559)) (node (node (lf 1279038238836817932) (lf 900825490267897902) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933972254741) (lf 1062977065811017832) (lf 48933972254741) (lf 48933972254741)) (lf 139104664461525) (lf 105564793585699)) (node (node (lf 15772000427) (lf 1008918479602712652) (lf 15772000427) (lf 15772000427)) (node (lf 1810635) (lf 1153040263003439142) (lf 1810635) (lf 1810635)) (lf 141304359002337) (lf 1135024766928781398)) (node (node (lf 499757) (lf 10401972232) (lf 499757) (lf 499757)) (lf 6778560549) (lf 3547567) (lf 9371864809538799108124))) (node (node (node (lf 14161207443) (lf 16107503694) (lf 14161207443) (lf 14161207443)) (node (lf 14564270277) (lf 1107975678689460260) (lf 14564270277) (lf 14564270277)) (lf 9298240007368015970476) (lf 1008892084880957468)) (node (node (lf 1581213) (lf 9371846805035894243374) (lf 1581213) (lf 1581213)) (node (lf 9003002018649834406036) (lf 17180262408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204310421687) (lf 112163273834572)) (node (node (lf 61026184060967) (lf 1144031965982212182) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832738461) (lf 8707908146763358076998) (lf 14832738461) (lf 14832738461)) (lf 3227907) (lf 711654508266242076)) (node (node (lf 12953575607) (lf 135250333057032) (lf 12953575607) (lf 12953575607)) (lf 7986864231) (lf 3457359) (lf 9372080982320913285148))))))
set_option maxRecDepth 524288 in
private def p18931 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15fc00245778aee00122c0c5810009160e2c1800498731054129424980920922617c04d185d30361338c3897bb043c60642d38a5a0b4a08cc3d902311506294854084ab014412a4bdb84362f725e1c0511785132e2088bda82cb14b42654113822605922a8c52b0aa1155629585548aaf14ac2ab4149822205220a3c111028d0a4610f829081cf03540734129821e04a2093c10f024d048e0878122824b043c092414582220512120c21b0481114e29784528a7f14a429f453d8a5214f229dc5290a75096610e82588243043c09040f581ae03d22a1c5290a8531560f48534847b086c11e423b843608ea192c41906491416104850497d714ac5f54bad80a62eb25e5c21b17952e4e1be8b9298a7074c0e781b098570b441934b9f84d62e7a0bcc4db0ae905d60ba81c902f1132601784c8983f10545dc4bf78c66108a2e5c5dd0b952fb6084817f17ed2f7e1c38bde973f00bc5f68b9f0991306631086078ca6181a264c21307a2306216bc215183d01fe264837100fe0b5a605c2f7181508be109822e8263042409841ad821209240c28c2a829b013c08881ad0299307e185824a8c93042460f460f86b2183c324861698a30ff46164c4f87a20fdc2124c4d879e303a625c4490a9e127a2c9c6350c3a164c02b4c498a7211e2602c595180a1092190cc050b290c76190831c988f164c0cb861d0bad305e0288c1685d70bac1b845c3881e095e10e8256864b0874028832504b1095e12e8256860b010420383048b3b192c2ce445f82da0f5c14b845e85e7170c0cb419b8212066a141c3e505e60a0a2ecc65b0bb2070a616c109185930de1f08449095211f2124c40105620922322c07117e90efe1df84a28b8f171c03a4305986e12fc27386450b950c06180835d060930860268c20988b13ec196423f843608fa621c0750b3e17ba1d8c3b1094517460e9818a833704bc0cd85c38ba2170a620c1c9031530866148c21186f042461b445f888a117a60bc40f043a09f460b4c3f87760ef400f4c21984217c218ec31d06e10c6610e840d04fa0c6261ec49f187713ac1e44c39808630a2322c5dd0c8d18ae326862b075913a620282150c820c4c2f884e90c3a19120a5c111029530de2038130986b112423e4c338892128a141c21b050530c62d385b0865f00a41974283806a0a0a617c109081204c2141c283047d30b60be812e985717c4610812e9853085420283090495309e003801707de0bc411f4c25800e004c611c2f3012d308630e85c8983f05fc097432f84260f6c16e822e865b0cb41b2832e983b014c5da4c1b85a20caa263c4c707de0f2260cc2df045d2e3e10d8b8e8c831014189824a839b03cc60341b78c3a164a0dac1b5039a06da2e3c5c70b3f19042cf4c178636096260ac00b000e02c2609c0070165094e10e825286c313cc27a80b4816f0d841ad82090aa902d605b80130169304627a8bd6890701ec04a447f89060ec423f4c0f87f6109a606c3f30251302e1768370981308140d74c0780f602ca602c5dd0c6d0466083802b02de0462601c07b01353006088814d88360532169c2d309950576089815d003d2fd60218bf497ff05ec2514249842a09225fec1cb03ae05ca5fdc111082e0f225adc04100862d6a5fcc4a70b1916f602b85bd0c9a163a2eac6410ba92fde212812f094e18c22e8c64b0ba12fd610a82490bd7015c2f5864b0b1919460ad818a8c13192430445858ca216143108394845b084c1164bf38c9617aa5f8c10702312fbe0c584a2899314b4264837097db0f44135842685370a2414d4beb8716083c2ab45058a560e1c282855497d3034c0fc807101dd2f9e26f84d70791079e0f3845d0a6d0cfe19f83908afb14a41bc84db0a8515061be8540813f14a429f8541098e0fa41e440998132002c04f457b800a15f42bd425b80a2096a5f2c52b09d615541b284ca97c70e5c2a58be18cb2187a2d1c6490b45096e10e83250832096a5efc20d0ab12f761f2823a97b70f9c0a7844297b30f4c08c4bc3843a2f0a5ebc2090aa50c6618c825897ab068c0ed4bd3806a026a5e8c01901651566295855884ab087412a4bcf8436043c01b801e979b0b441b84a39947228dc1b84bcb87e600dc11e45e78c3a179a5e4c64d0b79095618d827904a92f1e13d8bc5881e2ee25e1c31b04f2096202dc0db00b52f0610e82549773087412b4bb5843a2ee22d7cbb50b5d2efe2428190856b0ad45dec5890b6914ce29285329777112424f4bb9883a095a5dbc11102992ed632d861e8123024c048801e9767056c0c84bb186ee0bf25d7c21d04b52e965d28396975b044420e814c9757056c2378176975317942cdc6410b3517ee32d85fa974f14a42a045e38c9a178a306c61f0cb618322ffc5a70c4116262c485fe8b9b194c2e64ba5971618822c3c5870c1d2e8e1be82a8974307ac5ca45538a56154a5cfc5e30c9a18ca5cec15b03192e6e1d783b1093d162e2c58656973311545ca41958372074c0ca4b97822604540ed4b9582b605da5c9c52903e611dc2a145358a4a14d22d3c6530b4d2e4610f822106e1038606880e0971f0fbc11f46298b76129e32585c2894b12941db84a68af315e431483ac8b9f18f42e74b8d85a20bfa5c5c6530ca1197e32d85ae8b6f197c31385b68cb3196c32c45ab838e06c22c5c58b0b552e2622981d706e1) (ReplayFast.packedGroup 6 0x36c36686cf003d1b4e0eb80d903a2036c06b818b0d821a4400f86d10d1e1b54366469181ae1b4c36786910dab01c4516829714090f1e0e581d702ee1b241e346c786960c9a1e3c0db01b2086c00f86a7179e054c1e183bd03ae07442588bee823f072c0eb81770d9203641b481d101b628645468ce9003e043c1de83c314f205a43538ceb155e09dc56286d1023e1b1c1228ce70daa17145e48c7900562b7c1ee84b115d6127c27985130aa9047e0e581d702ee0f0c1de83c701b2036c08f86d684ef2ee413b815299d7072c0eb8177151a043c53c8a1902d21a9c64485bb094e339c5628bc702a5339e204804d19cd33a60e581d702ee1b2450c8a8d043a2b14026840904362abc01689f904c6015c2c684a719cf30b451a46c981b2036c088801f043608741d986c914322abc562802d19c629e4092814f13f22b7c1378c7d808631f2671c21b155e0f7c016821d158a27e41318ce28db3010c02b46c986c60dbc10d82a9043a1b140b583d90d9e1b245088a1300621b6450b83fb04c2318c2ef46d982d61b62672c0cb14291b2614b86c88db312c436c4ce3808616f2364c16b04361b642598ab88d8b0ecc10e821b0d8a05b4367829714de2aa4092814f13da2ab413486c905861b62362c0d901aa28445098a0b07ae04940a789df142e00a413783fb084a18cc2f1822f05b2031404b8a068c4f286c50c83cd0396075c0bb8a0f01b2074406d8a0d031a05fc360816b1416043c5e7801f14220874509804d04c2189a360c0d901b61b14360801e99c305ac5054cdf8066277c0628a0699bb018c071411f887e054c087801f023e0f2214ec063053a038a66dc3eb07d20bea656c56b195933661c484fb015a0caa66bc56b03ea0e046638ba709a63342297c52f089f113c1b84cd58a4e03442f94cd382c20642668c46908c20f22667cbe1072933362ff839686d70dac1b3832a999703bc664c5af072930d62568c34998f07d429f433785920cdc1734cc5870232b21f8c3f10251330e106819389e60e1c2aa418f8326073c0c74cc18b0a079a14ec289053932fe09981b49973126465c4cbd840a04cc629818c99770e142b28cb9841a155a0a3c41b028d32de0f78ba6996b07f42a54cb387da0492658c4f50aa932be1f883ed0a8532b60fa8ba69957158c654c4991821329e21e8156994b16041d6446388d6118c1e44ca383c6134429a4ca184860c9a64fc4db03e615b464ec3730a7d17762ee829899370a2414c4c99882e051a64bc6590a9503c603880f0992b05cc649c3ed024d05360a68154977b0b4419442b7977a0ada20cc41904a53246247854a991f021c07040e580c603922d4c2010321039611280e50b520a7a072c1df00c6023c072429d853a16a62fb85a88bbb177432b465588ba079c03186550bee0a72317c0350c5d323605084e30365322e099818a82470f9c091487f90fe01c443a4bc180a22f02644c3df0055321e204812e8b7b16f4015445188a2076a642c0270b7a31e2641c3850aa9194e17086529903162430143bf980a09d21dcc3b9077d0bbe012826d05dd31d61f98c7498ff053c0934c7d87a231ee02b81b70c6a303a63cc3d3005531860db8c6098e30fec134802707a631c2228c451022531de1e983f718c600aa13ac023007a015a12cc31b04ea096263ac037047d31ce01183f718e3301402b464988061922637c4030c3131b60288bc497f3100c0118bf898d70a342294c698bd2165402b4bf9830a015c5fc812e805700ac0b48bf088470fd42114c6786b60caa632c3e70249318e5e486330849318631a842885df0b7c11742eb839e05da115c3f3024900be017822a85af0bbc175404b80960b5a62fc4d307913176319842898b707fc1084c59872a315e2f98620988701241248181188531460d182d297db058c1e442f985f209025ecc3b708f12ea6051857a97130f5c02c802d02da019c5d4822c8c9b16743264a73871e0412115c2df0455196e1b9853a898f1124263465387b608ba326c0a300e5001600280748b8f05f42e3424d814e0932215c3a3045900162cf8004885310ac1d184288c970e2c07a405b851e016a321ca7114e60dc20cac20503291906041857a8c7b011c628463b87a210922d5c5ab042118be1f5823c8c5b10e4288851702ca0f222e3c5c7025d096620e825880ff2e4403f462787fa2fb20d6c401035913a602584e88c4b14bc5c4461d84ca313230dc03d18a118660208c2c898f086c2634617842a19022efc10717b1079e29281e681df034c07740e381a2038a072c0d101c9037e06880de8457084c1154231842608c2078c0d301e103b606980ec81d7034c075412d821204b2125c215049504be084812e8a9b149c2a645498a4e15222a3c5270a8d091e10a8246849b085412645378a4a14da2a5c5270a95132613584c88b73177c2dc45ad8bbe16b22fcc6270c49177631385f88b0717742c145958bba16522bfc61d0afd160630e85808be318742f845a18c3a16822fbc63d0bed17ce32985f28387194c0e145f58ca617d2300c65b0c01185631d86428bb719342ed45998c9a1662145c64b051515de3258576875b18bc1d646138c5a0eb21acc61b06b1181630b83588c0718641ac46018c260d622f9c61506b10b3e30282ce8bb71804167457f8c060b3a145c5f30515070e2ed81c2800b)) (q (ReplayFast.packedGroup 6 0x88c10983d7052e0aa4365839f117627841c980590bd2187c033825d0b2e166c60f85e513de08c40248577059a180422382ad05150bbe026800d022e277c0b68021078e27b40838035079a09fc60f89ef042a01244f0805905dd012602489e0879b0f6401542ef8d8a278a08bc00d009a008408b82ef142610543488a17079a1b0431c8bc9177218cc12e84288d8300cc5038415177209e40638a148d23045c1778bc714250bbe08b804d00421b0450b82ef04ce285428c8a2085df00843608a170086015c2c785e317920bbc50583d90c710bbe01080d901b62f3c0198a11140e0f5c1778653142a145c50e4639877a2fc45054117801a013401081cb03ae05dc08b86390d2228cc360c043079a09a463d4691808608540b6802100b21a443608aad006e00d453b8a4b020e0464362c5bb0b7e15dc2cd808300c91b0613185e88d230f3413483fb077d18e631c816d15861a4401a819c8d230dbc1b182a915520a5c13788bd058622c231cc36f06c610545dc825d04e60aa431c816d145a0a5c16188bc8c7317a455683e398c209d208bc11707b200ac2e081b7009a00845e383e30b7a09d4257c043145d0f8e1f184af04c618e2334c0c5149118e60d38ab3006a031452844af895e189e28c8acc895f2b2455f826d155200d40d58a4687c7144c28b80cb15b105ae28981a514a9045e0b6804d0396075c0bb836f01b20d8c06d811707c605445e78033055212bc313829702d5189e06a8795010e29142208517116209b452444af86c60dbc15481cb01aa0db42a18303095e1e5445f88b90c4b13440478a50895f0a5c55981a914891116634822c87c705b400681cb03ae05dc1f18a81095e21a21f1c1cb03ae05dc0914117809a072c0eb817707c6048c5138059022d0f8e0a7800d02da01340108a2700b212c41f1858f0b32019c14b8a6f050211121f1c03d00420f8c02b444585260b1c1d08a80822f05b401084450b1e16640338297022d17a614b8b888af32f242e943c793da00dc4f3400d83ae07440c8800c833b0314523411794de00d40628a3e801b045c00689e70396075c0bb804d078e0ef40ce8157088a16442ea845f144d1116010836f06d20d8c1b683e300ae010c01f80cb0c86296460b8a7487c7031406580bf147e29d452c8035182e29bc1318a70833b21840c08a26801b003408b83bd023216fc2ea819c86330b14082400d8396075c0bb804d022e0f1c1de836306d20dbc1b686250042282c4ef83d917e216ec253800d141a0104324400d888a282c1ec802117e22f2431985bb020e003400785e9142e10443138a1104260c642bc84bd07920f8c0d38a1c86330ffc2008a1f14260c646724627941600d40d28a068bd30fdc212826f04d209c45088a13142a00d412c8a070172282222fc181032d0f1e1de8a7b143604642df859b078e00d44fd843f818a293a1e3ca1b00420dbc1b180d705522ac414b888f101a0dbc1b4836306da019c0348a38822f01340e581d702ee0dbc06c80d506c6036c5e780330552045c5588a1b149e0a5c0b680870f29045e1b1836f01b603645e782a9009a072c0eb8177022e337c0b683c7052e223c1da888f06d207440a4841b0ab2230424788b6878f05b44f68277150a052420e841115522ab40218269079a31ca13bc17f10c1045e01980db01b22f3c0108cdf022e27b40b5c0c51489045e0b680d5052e0f5c22f888f0f2a18e40bf85e7045a08c40478a4113c6053c1378a4a809b072c0eb817706de03640e8836301b601340b5810f022e2f3c1e385e9003e0aa410e82770cd205b43628a1b1422284c5068627031a05fc50b86ed087e277c13186e88cd308741b1836f0552075c06a81d114322ba45578ac50d220634546817f0dd6018c3344691880200b40a789f915be098c021868f80ae0c8431d42778396075c0bb816b0bd201340e8827715d21a3c0c886c08d1f060451a42778396075c0bb836306de036c06c816b179e0aa4087801f0bd2045c02681d10d8a0634348416b809a072c0eb817703a209dc0b58191077a036406d86c10d1e1a445748a7902fe2a340888ce3003d1a4636080d901b60ed4088801f04361a42347c6c11436060450243bd877a338450c416b84ee01340e581d702ee0dbc06c81d106c6036c154821b003e04440c683b50d820ef40b58a18877b05a40b68a78876b0ed40c0817d151d0ed61b7836906c60db4514817f147109de02681cb03ae05dc1b780d903a20d8c06d8a9f141e2a8453683b502de0aa410d801f0222063454186c1023f0614515404d8396075c0bb836f01b20d8c06d80d7023e2a7c50785e914da05bc1da82a90436007c08883bd0d1e2a0c353827702322a642dd8409009a129c09786d100e228aa1daca6d02de036406d86cd052e2a5c10d801f02220ed411e828102a61a9a2f4ca0f153e036406d810f179e007c54b821d052e0f5c0168a990d9208b42f489eb0b2a1b62364c26313d505ae5068a05141605f40b586c0878f036406d86ce823f047c0e581d702ee1b2406c80db078e05ac0b68a0b021e007c0b680db01b205ac5058bcf06c60dbc1548a0d03ae07440c58a050da605f422e86ea8da70f041dd8a0d03ae072c0e8836303162814251817d09662e9c37746cf824a043c1d9801e878f072c0eb81770d92047c1e3836306de0aa436946cd81b2) (ReplayFast.packedGroup 6 0xc6c31d8ab08637313c1248a2c807f0f3c02483d70642109c06d80d9179e12bc1fc831b0c6e165401f43f9806e075c0e88279177210740c683b511f50c6e56a8c4f155500fe011827500ae28c401f831b1449067601180db01b22f3c5638aa9189e0f4431985e3045e0b641fe819c879f0f5c06d80d906422f3c1e78663009200dc2138023001a12bc35c866905160fe420b8a870082015c517858d094e186a1fcc3d118962b2c1fc8c0504ea28ba334c3d700920c841e780db01b2043c55f821d003e00cc33446b988920fb4087836903a21ae455f821d082a0f245d7849f09fa155235cc28b1599198e555828b15510f3e02483d70642109c01180db01b22f3c0218057036e18d43318aab181e0f3c55985151571198e02483d70642109c0118c7c884f198c50a43cb87d6109a190c4af006e01241eb8421001a0c8401183cb0d7a1b0435c8a748d8309e443e8425976a054a1e5c3fb0086164c02b8a75036e18d4212863b07960f3c5378a7d04fe0a94347c2f104750c8650a8a0b07a6009c348828b14360fdc21283210d1d1af61b7836906c60db43218c85007a28ba35ccc85007a28c2347c057007e1a3a331c663043a036406d810f003e00cc353ca0701721a3e18d8a088cc7036406d8a130d220fec0218bcf142200a434744af8092198c00684b7095a00dc1b7836906c60db425786910d4e190c63b8ac68d4f164c54046919416284c2c9c04318e112be00684ad006e036406d8bcf095e284450d8a130052313c0218592895f036c06c8bcf0d222ac456383fb095d1a4606d80d9179e0fdc2578aa9046a28b2257c0230c7618d40db8275095e015a331c00d095a00dc02483d70842036406d8663142a2b541fb8c7714ea2f3c555863b0c6a06dc13a8a308cc70034256803708aa09e40eb80d503a20afc5dc83c7083a06341da87a310de23c447981530236223431cc1e10539012600680490bdb12dc50040498bda012401b83d713e609e44fd81d703a227840c8818111f517b601b804913f6277c4f785c393c208d602c82b1188501260068a01046a27b41eb89f313be00dc2558449051627bc1fd84c913fe170c02480d901ae185c12589e50bcf0c1c05945c3805a0f442f685f10bc62f2431a822d18f2313414989e713fa0fb462444c98956104c62544818aaa127a11ac9df006e00340eb80d90396036c5e7817313ce05a463b89fb089208d42558a00846b0fac10d80d901b611f445a86d7046a007a1ebc03701b2036c1eb80cb13be27b45e789e718f22f2462e4447806a120a213c2a518690f5e1eb80368837106c20b84131525106e577841b151d108e021824a87fb036406a83fc87af0f4406c80d507ae109c5cf86330bc62f2406589df13c600b4644822f13ce0b641fec03301390f5e62e83fd07f6036406d85e31792132406589df13de27a44f18c890222279c019821d003d0f364ff8c4b14010b362248bfa806f0b3401b4239952e05be1f583d6806f08e454e83cd08462a6c00681d703960d8c223825d13d609bc1348a97153200dc01a82a502e6290c11d82f102de0edc240847d096e14fa18dc0d901ae0c6c059444784722a741e68021153627ac2238057036e18d42e18a9707a2109c1fb83fb15420a2c54c45c3806e00d453681a51485111e0218041007e2a645418a5b083a2f0a211c00d07da0fa453681a715450f3606d80d915360f3400f821d153208e454e800d07b22a5c13089eb00860f44507802d08460b64634822e8853036406a8096879b00341ec8a9704722a7450781d70396043c0b983cd04de27aa1e6c10f022203540a986b90d4e0f34331442381b203544f580c5012e290a1ecc3eb04fe0f5e152823c822f145c08b43cd80c60aec35e43c781b2036c61f42ef84da163c2c685e317e60cbc6068aa30a122a92166c0cb13d508e611c89eb01962a6a0b5c4a9089218b4221411983960d8c25a82a50a2e11fc08bc5190a7d013626d82fe801b01340068a9f141e045c54b816b006e00d4521802104722a7453681190b8206dc4f582cd02de2a64021826900ad05be5e1816e859b2a745368119179218cc1ec842284731464553416f8172296a0b5c9eb006a08e45214117801a283c54f804d022e05bc0b58a6c8473031c54d4117801a013408b816b806627ac0628a42822f0d8c1b78223055200345078a9f009a00840e581d702ee27ac536829707ae046443285c102ae179c116825d04c62f1454c400d801a27e4006804d02d62abc0108a19047229e40198116851709e460f4239991217040db823915be0a2c562804304c6015a11ccc890b8206dc1378238851732242e081b70b8608e613a8a3482d700d44fc8117818a2932067c0c715a50036067804d001a045c4ef89f30472307c4f7828b052e0f1c4f683d9006a0f345e4863302d627dc1fd8265084905ae149836306da2f6c0b582fe8517045c006804d0396075c0bb89df019e08e460f89ef13e605b4010828b078e0f342df859b13c20ab602c806685170dbc1b1822304be0aa44584239809a045c4ef836f06c60a2c1118297055208e2145c25d078e27b41ec828104e627dc4f783fb18c6046211cc25d009a045c0e581d702ee277c0b689e10bd203543ca89ed006a278c11c80891171033e08b81cb03ae05dc026800d13ba0ccc4ef816d00420dbc067836305de))) (q (q (ReplayFast.packedGroup 6 0xed408d801f00660bf409180410f16015c439858d011e129c5278c6f1445048e5068a8f150e08d4514411b876a1ab208cc02f01ca00dc0eb81d10322036c06c81cb005605cc087811b029e007c1da84410dd1045e08780d901b6087413d811681cb036c06c81cb03ae00ac0b98bcf021e003425a83e104ba03940a5821d081e045e00f811b0885039601780370396075c0158173001a12d412e84cb076a07440c8804d0a320844436404d801a12d40e581d7005605cc017803709960ed40e88191021e036406d811b003e146410886e2808f28445098a15065e30a450e8509143d00e60118029142100ae01781d703a20644026802f006e2f1c01c83b5005500e606c81cb06d207440ea836d01ae10445db82110a1a14641e9402b801a011c015803905760af45e3811701ca052c0a8886e822f036406a836d01b6043c072814b0dd21e8c47c801f00662ec404388f506822922072c1cb03a21464108404d8072035406b82bd020900e600684b506c6013406d80d907c211f41e083c3003e0084023802b005e00dc22a81d701aa07441b68039024600cc0c68303022e0ed447d88970f5a240c072890a822f0974142827b0232163c2c685e317e60a2c08b83cf81962aaa145cac915da092451d41178ca60cbc5244039809a003402380db01b212d41f0847d07820f0c00f803908fe0d8c06a836d022e0bec04c41a994f629c42008bf48233015c02180cb157d027650f8ab5191229fa026c00d096a11fc29c80db01b20f8423e83c10786007c010804701aa145c28484db009a048c04c8038809b0034023802b005e00dc04e8aef151e28dc203804c813b2a542018a3d009b00f430c85c9036e2f1c0a58056808f12d41f0836306da0a94140862f047611fc08c804c805700dc017800d07c212d44ef809d08f60edc06d80d907860f0400f802b0a262802015c1d703a200ac0c889fd0292053c0d389e6805727b44fe83db13f627a44f08047035227a44f3802b0c52192204ec9fb03ae074404e8123031a048c4f4817f140214e408789fd051606a601981a913c50a2e25a80d901b61bb400f4123829e048a04ec9e7140214e4024c1a713f900be0068449095a0274024802e8297052c13382631555052e554826d157d045e0e58363022d009e0138023141501261f0847b0816072c1b481d106c6127c2ad853f0a121552017c00d013a0f2c01f8037142e27dc5568023005e29dc64485c1036e012413a8a32809309741318c1f158500be4fb8049005e0fd420a841716b62a2c02b814b0b1900be017803d146500be1f68c3505261124256847b07962ab41b481d100ae163c2f1822d07b62b8c29c828b149600bc568849f079e1552145c03307e1052e253861914650276006803f03ae072c0b9814b013a285c25680490516008c1fe841318962b9a1fecad107da043c256844906d207440ea836d15ca0fe4561821d082a307c1e4849f02ca155429c82bb08f10fe602185eb18190a2e06d80d9179e2ab41f6828b1586008c1fc8ae5080a010c06c80d700ae16345f986170846179c53143f985162b0c0218023095a11241e743d7895a30ca1e7c1cb06c6143c2858ae30a7e0f6c23c8293088902760a5803f0396075c0b9804902ce02741eb8511079d0f5e5e3800d095a112401b836903a20f5c2aa85190816285455f80230086015c2c885d517fe065a1ebc40b093d0276205803f001a112425681cb03ae05cc024836903a20ccc1e7848106da0ccc20580db01b2072c0eb8173179e00341f6810f095a11241b181d50a260bec0b283c9093e003c289800d0396075c0b983ed0ab602721e7c03f001a112425681cb03ae05cc1f6804901b603645e7810f06c60db4286850905f614fc1e7801f013b036406a8127013a110439387310c4a19ca1e7c40b021e003c61e425989d6127a0a5c03f001a072c0eb8173009227dc12c8bc708160f3c4f4814f02960f5c2868a0087af03641b481d103aa0db406b83d3864e02cc0d943cf93de09644f98c2113fe1324500425988160fb408784ad089207440ea836d050a144422184cb03621bcc316404981b603645e7825d183e01244f789ed13ee097c4f9819d8a322802024c04904c609b45618627157d01265548aad04ce2aac28c8ab8807f00340eb80d90396036c01f8049033a2f3c0b983ca833b097460f806504e209bc134866280cb27bc13089ec809300fc12e8037001a075c0e5804902e60674138826f04d2019450a8a1114260a9431786a680cb0c840328ab1054a18bc21f4065879e019453a825914610f3e5378259145901961ec803500ca28fc511825982d231e42bc845e80cb075c0e88191084203540328169144e060404384250f15019601182590b322f2463c8a2700b200f40c080650d7e1b0c32042598ba602e422f8197144a09641da432186de0da41b1836d0c862b1c1e98c7907ee2f245fb419d809200dc4ef89fb13ce05a463c85bf0baa117c4f04049807e00dc00681d701b2074406d8bcf033a27ec4f6826113de27840c8818101b60364087821d003e00cc4f180d50bda01220cec0db01b22f3c0878037001a09bc1348aa9043a007c0ce84b7157106760198a451562075c06a81d1032228b40c08049810e1eb201fc0d901b60f5c0248321179e109c01183cf007e06741fd804300ae16340db8bf30c6a) (ReplayFast.packedGroup 6 0x34028806682d7036406d811100a6007a0a1c0c114c904b6253812c823707a429b4117953a09a454c410981b2035461140498396075c0bb847103a20034029818b00a200ec06a80d7095a12dc02483b50046065c401878b0d521aac43885d300ba15ec0518a6881cb1a4450b4077873e0412024c00d007628340248a1a80cf02fc532400180022782032cc4b013d01260bf82f30c9100b61f08015002e07541b6840b02d500064f5800d000227bc029805103a2075c0c589e902fa00b40e881d5035e21aa016c00113de00b413d802d000227bc0068051081e0da41b682531402143428c832a805b003400089ef00a60552000c02d023627ac000818113f6105c0bd810913e6277c006800703ae072c024814f13ee01941f983d902ee04a2032c24313da019c03280e48093279c0ab8517009100b64f5800113be075c0e580d7005a05cc4f3816900eb20040388866805b046c4f58001030227ec0bd8c99005a27dc20b800d009e279408489f30486277c00b807713da019403385e913f211241f684a117f6151425e84ff09d227fa016c00d009e001c00b81d70396319408b8176800301d4006811b026a04244f989df00ee27b4016800080ef003400381d7039603541ec827f184a309c0bb89e313fa08ac0d589e6800300344f589df021227cc08d804f13ca01d409a81d703a2064401d8143000e01dc15d800080ef090c03389ed073e0b1c12e82850bd227dc4fc80770b7631e464989e680ef2fcc30b83cc80cf27b425684b113f227dc03285e8800327b400689eb13be090c08489f30236013c4f28075026a075c0e881910076000410a8059000e0dbc1b18293057e0aa40338077055a165c2bb83a5020e08b40cc89e680ef059c0c640678bc217942bb859b020e019c4f38167196500061cf80590076001c06a800100ee278c2148c2505ea0b644f689fd07b6067432685e08333132c03289f680eb003408d804f13ca277c02c803b01ae08bc03a859f0bde06644fd8401049a206a0ccc00d0076277c02c80750b42175c08d89eb082e066461989eb13be075c0e5817713f205b4448422f821227cc006811b009e279412189df13d60ac44fd8417045e02ec4f1422f873e001c06a8429184a0bd416c89ed13fa00b41ed819d0bca166c2ea8199186627e40b6829705590666256819902da27e20cec9ed045e08c412e8065052627dc25882c6823727ac006803b13d210240be819a8233159c2aa4109801a04644f4804f13ca0c2c199836906da090c19489df13d6075c0e580d7021205ec0c089fb023605dc4fc816d101e01c4461411b882e0f5a08bc44903a207541f08bfb09de06ca084c00d023227a402789e506660da41b682430652042409f81170616277c4f581d7039605dc4fc816d113d045e0eb81d10322003409a804f13be27ac01d80070236045c0c6c1691966279a08bc3cb13da097c4f2830b06660da41b68243065222cc08b8c37050d046e0eb800d026a001c0e58c94822f0a4c15289ed005a097c15685970b362fcc2f2842b04950426006804f13ca0c2c199836906da090c194810913f60ac44834109801a013c4f2830b06660da41b68243065204244fb826511ee0b0c4864109882e0ccc1b4836d04860034027832913ca0c2c48389e506160ccc1b4836d04860ca44ef89eb022e042447b4119801a04ac0e881d7031627ac0be840913be016401d8c2d0b8e172425382b10be218c44fd8117185227fc08c89f70c3a27f42838a00823312c4252854f1401045e199824313be27ac0eb81cb06d20db4132824513ee12c420584a5186605dc4fc816d112613cc1934109850212c44f680e5986617a44fc404d874214fa01fc3fb0c7500f650b816914ed00be0178a10806f0dbc1b4836306da284c0b48642805f05a4537402b89a60592006c03f006e00bc0158a1715c227dc006803d01ca2a2c02086490b8a17245e481b7146601341e3803500662ab46448a7681cb087406c80db0222107400f803500662ab453b8c890b8206dc519804d84ae09d201ec00d007e00ac4fb8037142e00bc57081d701b2072c0e880db009a06445198181007a2f3c0b98a7702d21094430403d806e00fc01589f7001a00bc0268a1714662b845258aad007a2ed4545403d8426016401e802302122fe4324826d0b8a2b442bd825500ee298a026ca4b04f2031c568400d807e00ac01781d703a22b0c0c8803f005627dc0178ae1142e00dc0268111001a2ab41318118801b00dc50b800d01b2036c10d83eb179e0a9400f803501ca045c5688267023308d4519411784fe1a3a072ca4b14ee06ac571404d805e00fc0158ae1080227dc0218037142e008c0eb80d90396036c545817f025e17240db805704c62ab45e7817314ee054c0b48276805700bc01b800d03ae03640e580db07c212d40158173179e01344ef89fb13da039408b89ef1402170c12f851913e503964fd80db01b22f3c0eb81d10822103c20683c713d20634019817f033a278c4ff89ef13da0da41b1836d13e60c9c17e82df06122422026c1cb03ae00ac0b9800d096a00bc01b81d10322039408c8285009a132c1da886e823300dc0eb802f03a2064400684b5023610441da811910e9046e072803703ae00bc0e8819101b603640e5802b02e62f3c01c810f001a12d41f080d506c60db408b81190292)) (q (ReplayFast.packedGroup 6 0xa6010803d007e2a64020802700922a5c0168285153600a40258a98805b0084013803d00922a5c014803f15320104021800d00ae014c2c68a9b17e600b455082491455014e014804b80860bbc02b4049850205ba020c25d04c608e201fc03d004200fc0208a9b04da04b454b4041807e0974006805114b600f4013840f01b2035405c8a43012e0d2c129403f801a28ac10e803d02d62a0c0208027004200fc54d827d005a2a845fc8a0e807f003402880c114b500f6003800c806f0da40e8855f0aad00be05f8a66804f00bc01380371586284c517802107c609741378139155100de010802707da00bc006803b000e00f413483fb0092013c029802300ae2fd42c681b717e618d401f8a25009628c401b8a3707b20c6a01bc04f144a121401b403f801a013c01083ed000e0ac401b8a670892105c25684a3026a049a01bc3fb007604ac01083ed002a005c0e583630c2e012c20d803f00ca2b545558ad7089212b4152803680cb04ac20d800700420f645588ab5095a312c55c4053817e2822024c3fb04d2003401d80070042075c0e8818b009200e40118a0f140a283430d81ad0b92286c2f88449095a0f641258067142a0c2450f4049801a09a401d80570b1a129c0248c2f14510126134800d0076015c2c68bf3036e18d4253858f0bc607440eb818b000e09240248c2f15050126134802106d2074431e8123089212b425184a500ce106c2aa8c4d07f22a44544853907b211e4542829307a208b201ec00d0076001c0108a9d142e28cc01180e500ae1634253803d14c6013c54584090c3100f60108a9d1466285c006800701ca08d4570803b0046015c2c68bf3004e00bc050861700aa2b9420b803d02f62b9c224854f0956128201ec021000e039411a8ae1082e112401d83ed007a059c09284ad026a128a01ec023188e015a01bc06508f1009e017800d007600840eb81d101ae2ff4013804900ae163c2c68bc917e600dc10a803d02f6062c09f804f026a014c54e8a77142e28cc53181070b7a05a402c857b07462004054824a80a70854006803b004e015c2c6859d17e60fec1258593144e282c52c805900e602a43578576806f2b0c54c80370bbe29c201ec00d007a054c09e803b004e0084017804900ae16345f9805300ea164c097407587ae0082029c00d02a604f4027803b004e0084017804900ae16345f9858f1792005454e8a77142e28cc5318c890b7a08d430b8aad07ba2b8457284c715c501265fe800d000e045c0728ac3142609bc55483cb064100f60138bfd005e0034003802101ae00f4024805301ca00dc517807510c10396134826704c62b441ec8aac80a700bc013803d00920dbc1b48bfd001a00ec06a836306da015c2c68bf300a6050c072812f0c85050e3c5886110de0aec0f2829d10e10396013804917fa003401d80d701ca32140b48075146504be513824914f5014e0138867035205a40724049822e2a645158a9d15420fdc1588bf4807b00bc0138bfd001a00ec0108449095a0f2c01e8117153a2a5c02b83d10b1e178c11684a305260ebc61a403d805e00842568bfd01ae0394434880902d221fc513402f801a014c024815303a2075c0c5803b000e0084084812d005e2a2c5358a83141a00f4542412d84e605ba017c00d007600bc5508ae114f6286c558803d84de3212017c02717fa003401d811f0b9206dc02b812d030a2184097802f04de00f2097ca9d04de2a5a08fc4030c92047c0974049801a014c0aa8048825b28cc1378a2c8093012454e8a0f001a28ac0298a83007600840a18bf9025a2a820a1c25d04de04e454b4049801a001c01083ed024a059c0e881d700a6062c09683b5009221d209cc2a5179504b60e8800d03ae014c0c580210213112420a84ad0945033e0918a8280cf104c251402193f204e4557802114f20f7c084825d00ce2b1406781b70c6a04b41428c0f15bd033e0338ac5008604e4557802114f200c40cc8108804304240a1803313f229340108ac504f2033a010c9f9021209740c68ad3050a2b7c1fd80210b1a2fcc2118307028600cc52689f9000e036406b8196804304240a189f9008600840ccc25d00ad065e05c80b314c906360a189f9006606320a1c10902862b7c142812d13f1050e4fc810f0212036406d8197158a087413c801f15a601440a1419787f604e455783d10212097450c83bf146906360638a4c827304244fc827f025b032c5694109825a0634557800d000e0424532805113f22b14134826715be2b4c1418c27149a2bac09c81ab14f104e60eb81cb02ee2f72084c9f9031a2abc006800701720304526810915a504b60c68aaf001a001c0eb81cb01ae27e40968053009e28d45628a65153e05dc50c802304ea01642c7858d17e6066409c819710450666431822b0779065e10a803b027204d40cb857b0752191437241978152233c0388246825b28d454689f9001a00ec54f8a1902fa04b413a418d801a065c4fc8029153e28d40298ac5031a00ec02b858f0b1a2f245f9824915d206641d183fb15be12c42658a79077a2fc20ccc00d032e014c5628a35031a27e4014803b00ae16345f9824915d206dc31a804f14ca088c1b7836300962b4c1cf819905520b1a0ccc4b10c762b7a0cbca9f151a27e4014818d001a00ec51a817d00ae04b6096858c831b27e41318ac500cf) (q (ReplayFast.packedGroup 6 0x12062408b1d01922bda240c0cb018a2d0223fcb7104da2df223dc47b163a098c5ba447b84be099c58343178c1e0c5a238c335072910de21b8b1c87cf10e421983e710f109e60098278864b032c583825f01862c441928afc886f098c05f8b7d064a2d321f3c50d0a22142421b83e7086610e4081887d110e0d145a881a7170d037e06f845f8bfe0e4a228c1ef0a79111608f8c31009511062b78cb6887f11b4212431b8ab60b7c0208465063510ae0f7857103c90ed62b783b4885308342a94427881e094a212c56b05bd108e2328c6a884311cc26f8542883b01c415b441b83f601221e1c1f3078510260fd8c9083af075c0008455039605da203c345068225421e7c4fb064d025e04b8394830b06145918b2b02fe2c9a0c2c3cf030a2d52201c1e70f2510062d3807287fb162c0f343fb8c420e5a1fcc1fd02450fde1f083e396060f8c5894047808e0e5a04bcc970c3d01f603e809687eb0e042a1419b82fe066a1f0c3e116e6098c5bc43f387c22c0c1f1c26116110f86134826f16d10f76050832c8337100c0cd43d783f20f42087c10f07ad0f6e0fc886c87b307142ac43d7822205421e9c3eb04750f4666480ec879f06040be8b5c830b06145b143cd868a23f21e5c3970b5e03ba0cec65902b608140ce427d89aa09f216fc37905bd0f1e1bc8be70a7d06860e681b4803300640d08450878711d426c853c86c7021c1b1429d840a0a721dfc4fb01650ef60f781ff06910ed60f78020876306145ab43a9899a146a19bc08b066d070e0ac81df03850e9627d834b0a3d00fe0f9803e874707cc269853e823b04740ba4239841e14ac06b8b9704722e9a190c4f3064108e6233823886ff080c2b3821086df04cc102865086db19640ce42b181c2315404082b086c7022c3f543578516162c651402186f200820a3c14713b10d262b78210828f051c488432f8ae60842195c1a103650c861a58c1a863700e4184c37d06110c2e05084e3090a0652184c47305f3136429d42f386fa150429f846508e6317a177c1c703650b7e26d853a859f10e40aa42078ab60512056c2070159019603280428233082427a81188563133407a42ad83fe159c27a85aa80cb074c03242a98ac60512153c13318a6010a151c1a309aa0b4a14ec65903b6074c0ce428b83c2091a142c1e917162e6429b42838b4e0382140c1830bb109fe100821084fb13741e4427b8442086c17d4139893604e213cc007012d09de0fe80ec84eb07f4077405b82c2016a139c485031d08ce1a482d104662ec212cc2d106920ddc11982fa84af0ddc5e641db83fa197c32c81da84ab0824658424d868608941718357053103d61a58b8c819b168c06640ad871202b407a424b840615a4108424987162e42123c08901c108e6294804117d60e2c209822a846b0eec1e0849e846315c423784ba845f2bfc59a80b9169102f605e8af6828f123c4e2414589ea0102027c147175a0514027832c845b15ac054402f97d61244017422b9722027a0f2c46d0a81076e03a8c8d01d9075621e84ba836f056c0d6c20d035712640c841a982822e720cecbbf196906662b18c10832f067c2ec418d83d203842c58c548293013c0a4416f875e0ec20a1c1d30392075c0a1416b927e029c41241698ec61d941e4416789e62f7a0a5c37f01cd04de281813682872e5c5f681da827b0e2c1078558827312741e4413789fe0f22097cc5501021334180412d83e205da093c4ef09f20f22092c493092e0f22091c52717c502761bd809c823f07846474117843215fa084c2190bb503ae10c82ce81cb079466e40db83d2038a067c3811959008e1f7802281530e04663409d87da049c03bc09301cd01d60fe854880e70224033c1e901c101960998c0880af0e14104855480a704dc24b8b9c8097029c0764049872a011e5f085488087081464540418716083c2aa403f88ee150201ec20d0932154a01dc5550aa207dc24282b701dd00e62788c3a805f083c1c58beb0aaa125461d402d841e192a014c2a3054e0dc2013c3e90599009615a80ea804700d417c402189b614fa000c001004200f40118029004e0094024814a804b00940134029804e008c01e800d00a200840248025005209b41e74029817e297a012c1cb03a2146410880d501ae01da011c029007a008401381d701b2074406d8023043a05ac13d818b02120ed4373801f00a207440eb818b076a07540d788ce80470da4011836306de0db40108027007a01245548a13005200fc006803b00ae163c5e48c890c8616342ce84a70426075c0e88a2f005e01645638191023e06045438073029e013c3548ba914b9008e013802d0046009401c8a070506339201fc049007100b60108027007a00b4017c40b089212a40eb81d117de003400a83e10816005c22483c9095207541b6802f02ca134c63f8bfd08f500be00a83e10816005c22483c909520962016c02d0086015c2c684a7001a00a4013803f009e0104200802e8083010c02b858d17e62fd4125804114ce0c2c1428ad480830ac45128285061628c2016c021004e0034016804300ae16342538029007a12d4024803f0086015c2c68bf3099604bc2c78bc90bc6090c0d3828b0a2e1424023809d19120fe4555403f8486033c1da8c86805b005400b83e1089212a420583c9093e0da40e881d506da13ac2aa851302c9) (ReplayFast.packedGroup 6 0xe5c0dd861f0c4219645c585470a6a138c1d4412f846a009424287730e361a2407c83f90d45003e00e800f0436088406e812f012a0a1c3af82fd06b612a437c429589020f0421b823509660094242801d001e0a5416d809506061c7c1c8861f0cb232d407b8696860708d42598025090a03e40f68c5b0732187c32c86fb196a1a4a16dc2db0cde0c140f584b885b7086c110837b0606133407f871b03c6161429a4295878210dc11a84ad0966009424283b3003a003c1e284e101360a5433d870701f2129a14ac21b0116294c59c8b4314ae2d1426882db052a1ce221bc235095a12cc662844d0cde0ef433540df8682037a16ec73905ba1a221e0c2bf046909865838b1104c22c82170c2e1086d08d611a83c1086d117e1b9849a87830e7c22f431384020f02182c30506250f8e2b081ef07c512e662d866a896f1dcc1a9868c894f1d541fc869a886f10dc0a7445f801a053c11a8437886e03ec22f449f818a2cc221bc43708bf009438a4437804a03fc21b8684889b333408f44378ace080c10881ef003a005c0c980b306aa0d4c37c4355840613d40d981c70663159c62d4295852a3162187c1f117290bbe2ad803e84f70074007821b04420de426d833084931c84395872305120c3c62c4245848a0aca058c33b014e0f42032c67906a61d12012c2c3057e02c413d87050dfe1bf414480cd068a0d2c38582450e16007400b84810cde03541bd824901661a5c053802500e21adc37880650dc509ee2b1801d002e080c0c9827b01f602cc17786b28163158c161838f086e03340588354841f083c0c9443785861bf413d86ba8357080c0d581c9049509ee21e827b02ad0bbe10484f505de316a1f9c1f908890f8e101821087c3080c2b483c183d60842124c52b04910eee23780ce86ff11b40674331812a0c0a194c1f308de14f20a7c14f0e1d02c60c9820f043a007400b82210ac614141c384f301620cc20a7c14f06510dd62b8846f196d053e263876903de053c10881ff0ded0d3e0f78210867f07d407343398702039a194c0ff0d01053e2b7814e862719d43448cc10cc906be0ff81ae860b0d4c39c82dd8db6117c07242ab886e0d3c14b42878ea20d4c33d421f8bf6169206fc08901bd0036143800d08760aaa006c01705ba0034294821e85c303541ba849a85bb03343b6844d02021a12143c21d04360a1c155c0cd094d0a5e39883530ce509761c18328834f086c0d3825f04ca2dda0d3c21d04362dc41358b80829f0d4c3b440f38dfe089438340cd84360874066816905c2144c07981a704c608740628b3b003a003c10d8221029d069e10d821d019a05a428980f3003a003c11080c5166e053e155809a81e7086c10e80cd02d20a5c12e83bb0766099c13682dd08860a84079851316de2db425b826d04ce087410d8339060a2d640a781a7169d0b7610d821d019a05a425c82a082d30f84133827104da2daa066c0cd05c212e416e816885c3086c10e82a085bb087410d84d5058f097c1328b0485570bec1bd809484f70ecc007837f025105a610e821b07c5033610e821b019a05a41f984ff162505a606684dd0436087412f826b09fe2c2a066c29707820eec1d983c50556033419c8168819b087458482ab019a0914163827b0e790b1e12e8297058d033610d821d05422c6426e82e1043608741f98b1305562c2412282970a1a2c6c1898741067e033431142ab8eb613a41dd82dd043a2c6458489f113ea137414b83c10442140c1938387093e2c5c3b2874d05b61d0c1558c57067d140e16e821b043a0fcc0798b1289d30b7410d821d07e62c4c11082fb06b613a43ad42dd8eb6087426e825f04d62c2c587821b04420b7417d835b09d303cc19342dd89ba0b7414b84e889ff144c15044e9868a1d2226ec21b16060a5c1a284b689ab2c04265c26b161512a610e8221079d0d4e1a984bd086f0e7c14bc437043a0a5c10f83a10952097c5664297886e08741d0829704be2b3a10fc21f04420e741cd837089930ccc1ca44ab8956019a25ec4bd098f021c1a980dd07820eec1d9821d003a003c1e2821b012a05a42638af7167a098c59c44c78ae61c3a1fec3fd01c90dfe0f5837e897b0d4c1a2848086a704bc1a9844d85821132254c3a115b10a5e1d08adc825f0a5c09782bb08990a5e25e83970c42169c5c580db052e046a097c397097a113410d8621095204bc39a427b86ee09ea200c3970802188225ec4bd072e18842d38073043612f41cb8621089a04bc161874c897b10dc1a9c4bd089904be1a9812e886f0e841ce8436897b0f041dd83b3078a0b0c0b444b787820eec1d983c502d1124e0648066825f169c5c5812f00cd1136253872d072e124c0f4821b0c42169c5c5806718aa02042668301089912be1a087268957162c08d44a98b4e2e2c03382e118a9129e08186fc89431334040818c89271cbc1628492893714ac1c28b9089270ccc3968481872a11fe310847b8b4e047a226c2470e4d10de10d8ab9157a0e6c5c8436186761caa192c449089a0642191c3af076e11f217bc02301cd0bb64c7848f13410a8623d847f162103ce286851101e60a8412e83248543097421b8b7481e7143428883e704ba120401a823f047a0bb417b82a106462c745018a0101860dc40798afc8647032c05f8add15b22d341b880f387360c8c07983610719))))) (q (q (q (ReplayFast.packedGroup 6 0x158c65c80b300821c0c37084850d2a01c40698c81057100a63ae81930e31009e12080ef00061dc41e2876b08260fd2001c131004e3314001873b08da1dba001c1f5004e000c39b81e50eb1000e0548cc503ea008429480d500060e1c011802902220b545e941318ade156c38e4027856a009c2ad876e804f0ad414981f507020f1466280a905ee1dbc00183c10ead000e26983e90756084c00183a7042a13cc05982ab004e2dbc5ac84e50c8e172c09842b58426086410b80cf076208b4087856b08aa133415a82e30c1617dc14c42b58e8e1d4c24a80b281df0f1433f80ef0a4e086410b8421056a1982077c3c50cfe1a2c2108661048219f41c3868308261a1c2ae8cb90cce03bc33b442181f619b2209c0d3042e08642928c58862b086410b82b581a63162120c241014e0ad407b83148783084c10c821715762adc62c4315848203fc053869484830f0410a821908260c52011c111006a008c12083eb06c10f061e283c10d3e03dc33f441d81ee1a52209c60d07290fe6050802c87eb03dc35243c18432085c06980a7078218442c385b901da070430243df8cfe03fc38643c98432085c2938600878f03e434e40ef83f203ba1e2c103058a1c4a1e1c5dd03cd0ad633680fb0cc103be0388215042e0ad407743c1843208540538314877f0efc5bb826317010efe137826916e10cfe32f8659067d0ece237855d19890da60f5832e86a7085c10c85f2854b328c32b85f902290a5e15283d280b3159414b4015802a0162169c01505a50a5600a82948627005418942cd802a0d4a155c0150555027e00a809e84f70054166400d802a0032124c01504f5087600a824882bb005410e4139802a04e2017c015005d04de00a813681b3005406c4039802a00e20a7c01502b9049600a8124824f0054093410f802a053a083c015020d024600a8090819b0054066401f803e00560878014827b13cc09e4015802a1ad207ac1d106d2155a02cc24906f6024407a4005808a016400242d386f2136c2b5842508d2118429f851b038e10b416980cc8763136c116436183ea0fd2139c273023d075e05d80e0806f07cc294820502b6075c5ea8036852b156c1b084db05290b1e13382c686bf15741af4287868e0a1a1d4c37d0841050e0e7814284570c6c3dd40578aca015a06cc5290455006606c8018847307cc11c414383b2050a017c563005d0c4e1c383130aa905960d181648747156c01041e58aba07920c9c2030ace064a0bec01b165e05f45b0436783e205ca19fc275030232d2139c5a70c420c120d7c565032505fe1398cb481732c745a680b9168104561a0839482230e0419f401b890a01940c0817f1649005608780fb0d62044400a801b022a07fc1b38111022a06ba1c8c565041d0c861c3832086cf0efc0d8436189e213ac083842486bf11841af855706b60d9c5d381c908a50d7e0e281cf174e0d7c2294353826e2f5a10dc50105e506460c8821b03150d461638b00869310541608bb88673058c211431b81fe248a189c50109fa0332182c33b072901de0fa838100ed0c0e60c82e6806f056c5d9818b172a00dc0b942b18b4e2e2c15842fd85fe111c17d42f3870e1542176c41d17d10b8630485b2859b07cc1d183c3174e119c066409f88262e9c224809e80af13d402b42ab889210540664295804210940e381c517ca154c24a8106850f0e0c615427d87de150a006c00d063509ee00683c68493003413e421d801a0bca09cc00d0271050e0068142805f00340174137801a04da01cc00d0071086e00682cc804f0034013415d801a118a092c00d0249049e0068126829f003466b4107801a3342048c00d012103ce006815c813f003404f40cd801a0f2200fc00d003d02ce1c384f30aa1012e17688fa806f00341f682cc8063002c6094025881216dc5f44017820e0f7c0188ca4801f00fc28a8b92801b009401b800d01fa03dc00784bd04f61c6a007c0250cdd003600b82e1002e00dc0128105001a003c1554017802e00dc1a58025019a1bf41618286803b187c1cb4017804a1a5c0698017006e00741a8814e803b034c00b8333072a187c32f804a802f007400b80b3006e00940068105071a03541bd8b910e2a0afc1618523001a053c066821d06c22b041248a608097009438f869700961c2a01bc037004a1c1201bc2870436053c16182bf052a0e4c31085f501e600da0d3c1f501360ce2079c14f052a009407986ff05120a640d38455019d00de10d814f050e0b0c14a814f072a18845c580250e0e328c38d400f801e00dc22f42dd8416064214bc3850aa10a1e38a8025804a0a1a097c1fd0161019659483b116cd0096012812f0ae607ac25a82eb04210096007812f0ae6040c0a78025052e07ac62d8231072e187c32c80ff096e019420486dc85b710f40aa4297862604be07f8103029e0a1c15f82c3025e0b6c14b80cd06660d4c16e42db825e040c0a784810206053c14382c3076a0a52097c103029e0a1c15f80ff0cca04bc33a8345072618845c5866b03ce0ef434442958666033425742878206053c66680ff023e1a12025c1fd009508d62b9843b0a4108860f78348801f003c0a7821b873e00320d3c4810cdd03ce07986fc825f0b0c339400f886e08d425884b3052a0ccc0d383410676003c0978235096212cc012848504360b0c399421b8246) (ReplayFast.packedGroup 6 0xd7c1cb861f0cbe2fa44b842278452089c077435f80e602cc1cb861f0cb220dc1acc40910550d4e282892e816702cc46685050ac623aa192c397123218845c582d5924a079c44d40b380e60e5c30f865f0166141416a8be90ac625b216ac563106506f60518002822f2fa44b640df823e1dea059c073072e187c32f808390422fa448d407381ee01cc22687c480e7037c039830711c21b7c47687a10512149406888eb041e23bc1cb84010c3e188432c85fb0c02169c5c580b300ce315408d808309820f5422b8117037901ce06f80730f861204199834112b60b4466c891880e701cc16a83970c3e188432c85a70812047c3e842d586660a241c4820f09e604f424283970c3e17ec1598243064e0b4412c407385120e241c9861f0cb217ec03982d505a20d2c19284810fa10c960fd848f0a9a0acc2718ca085ab01cc1c986210b4e187c32c840905a901ce1c9861f0bf60a241c4820f09e604f424282b3048601cc16886c680e70e4c31085a700e50c5e20187ce81bf03dc06f42d38682120206fc31705a602b43d8406380c6037a169c48106660b4c1618406862f02b4491431586960b4e1698424849f222c01488e0825304a4019811082fb093c21784f7083d01960be806486030d043f642ff98da0c9a17cc3af17b10bde1a0899685e708040ad81eb174205cc192847885e32eb4600832c85b3234c15288da8037006c091417382ee0fb40b9403b851201c401d40738f9a25d4039898685ab25dc3e88073131509661a0897480a30b441938051183508ce12c84a104650ae61c3855b04a90ade2b5803e856b31d40ba420f8ac6083a155c48f0f890a562ad820e84c311bc212425b905a0a9441a40f38682213a055c17702ea00cc079401f815e02ac00f424186ba319a11cc345068226620d3c3bf04c1002600481a682cf12640b34237826e00f210dc013000e026a10cc341139d085e0f98baa842b12641af8cb906b600f427884eb0072041c17c4039807210a2109c55b04f50796275813881c7078407141dd8cbe2fa44b441d78ad232e2077c0ef037903d62968bd4800b139c30a80f48007000c00240178006005a0e5c0030b0506f600183ac8263000c31540f58006184a077c0030b0103a64868be9138500360f5800c81c3134429940dd84020da206cc3a1073e2dd2059c48b0a8e1014159409f823e1fba044c573087a12ec28e8455099a14ca017c28917d201c424782b680532e940f3400d8ae6316a001c0030166022438e40038052000c107856301b9000e006800308fe027a006c029000603bc06882130432085410b800d01b2149406e8563005e010410784e304b62dc462c82b5046e0d1439440dd81121c4a006c029042608542ad82df052a0de40068beb008208e4224847d07d6096c5b840d981121c6204fc0ef05720e52014c0290d2a022606e8089005203bc07d819303c9022607780030432085c044809f0a4a034462c4089800603bc0688219042e036406e808901ea3162044c0d9005203bc1cc86210c0e022407d86988113022400140dd805202cc07d86a481b30ed40ee409f805203ec3504029800603bc24080d90a4a038404f802901b9038619d80ee81b3000c06880d901dd037604f80ef0166000c06887710a4a03661a983fa813f03bc001809f062a0e540e081bd0c420f442d381d6813f038406e82d106f20ccc0748131070e090466d81cb0a7e135c04f82f30436036204fc09f05560c9a0e5c387038a072c2ab852f062509061c382d106f214a429d8ba709be07140e58313089e155a098c0e90166037416c80e10a620b52074c0b30261037607080ef01d202cc00180dd078a090418a8395037a18842d381050326091c3a942e583e600fc11d83d307de14f2120c0e9000603741e2810503bb02cc12080ee81c303bc17282b905ca0ccc059800301a2086410b83b505e20d642d6871d09b60de4001855b07460b7c0e281dd01c2020418082ff07d60d942aa8557089200e2178c0ef038202c40598761052a1d62172c0ef0902000a07ac3790426158407a8abb05e22b6a059c0ef0006086410b8cd507f5022604480b284b7096c01641658a3a10cc0b280cc8547087428e843305460332015c4f504aa0d9401580b718221254248810705f20332015c1a300550b563a987710ede0b7c1a582d385a611a4230829389ee13b406640ef878a1c3400180ef0b4a047a077c3c505aa1dac077829285ab0f1416a876707c61c3207ac1ef0ac214fa06cc52b0aae03d40e280d906e2112c5d342e389220d7a16ac3c50e1a000c29280d1078a086410a82170ace180c2c4873f0dea304424282b2856b0fe4001852501a2086410a8217062d0a4e07d869e81df034c1e4402383e2039a001c3c507be008c00183450ce20b0c3414023852603bc00182b50526000c1a2834106761c943a3874b042608541bf856b021e008c1278b7085730d0419d8746856b0d043a7429381de0a4c1da83b10e250a4e07f871884830d0419d875303261d1a0f2c33b0d3903be2928219042e0e5c30f860101a603dc07f8694800703bc07f80028167084c10c82e48007000c059852701de0c5420e40b381de03fc1e2870c804f1154187400381de09041e28003004e00a4059875703261c32059c52501661c2418a83c68167149410c8215042e0e1c27981930e26)) (q (ReplayFast.packedGroup 6 0x29413a85270c42034c07982890c02130c273863f02120a944568717002d03ce4b782a512cd03be10280d503e2056c18780f502e60642076c205031e334c09f8090811308141bd865906da05fc0e48161027e01e604880e680e7006c5394063906a3304405401b81fe018c002801b00e60804044885b076a11fc079839480e7064c03989db077a252a039c201089a01e40ad87fb076a0ef403983010729006e031800500361134100808984421e1a00dc19300c6022400d87ff077a1efa00dc19300360ed41de847f022a24f200dc193023e169c3108395129a0ccc1a2801b134502260028201011207241974089840201e2039c6210b4e0852031c073000a018c3c28193011203b4115829d0ff903b632781e70f3502260c9820102b61ff403cc36d0039018e1fe807900c6204a03cc3fd0326080403188cb003a0db40e981db114501ce002844d01ba01cc014877480e715cc0c983970c3e18845c581e70f2201b43ce406383d60a141fd405f870e075a023c7ff19821e72022c1ef08de0bac1a7401b89f608d2002c047008a006c002805d832626e2023c0450036240c00d8045000a011c07d8846808f011400d8025134d011600d8005008a011c02e80fb10310176468857300da03fc2d2804b823e1e92022c0050036012c0c9804501f62122025c005003603ec0fd804b004a123c04b8345058620e2025c841125e15cc03680ff0b4a047c3eb404783262412022c1f9079601c44d4856906a5006e02380050326011400d80fb10ba07ec091848f109901160228047872e188400d80050b4e03fc08f87ac808b0e5c30f865f03f203b4061805c80370b0c023800500c6006c02280fb103d011e0028063003601140c9804700960d1447f404b872e187c32c804b1969011e00280630036011407f81c2808b011402380fb009f0d1440b404781fe03ec158404583260e5c3108b8b008a24540f38899001a2372022c3970c42187c32f857303fa011c13b84e3014201b40228333059609041e6805f00e501162b983970c3e01b432f827504ee01140fe8123090a011c27186211716236c044804f06960b62039c0ff0f3d013e027819a80db07fc62d81c703b5006e002819300da006c03980fb044d01ce0fc83cb00e208a4039401b832615cc00d807901f602ce1a2883e80f3064c2b9801b03f6048c24780fb068a20ea00dc33303f20f2c038801b00e70d144c9406d80ba03bc002819301f602ca02ec0ef00da00140c9806301fe017424087be80bb07e41e583d7008a034c1cc86211716169c20d809700e6123408680791292017411540ef800a03bc07f8193023603ec0ef40ef800a03fc1cc861f0cbe2fa40028573032603bc1eb80a10732187c19f8b650696026411740b390ba0e6430f865908122132036c00509f6018c07d806d032603fc05940738732187c2938097030617640f184810ff501b60ff83990c422e2c2b9800d01fe08440e381b301420f5c03981e700d9006e0fd8047072e138c30f865f003609dc60e83dc823703ec1cc861f0cb21024240877e81b706cc0da81d3034604ec0a781768103055c5e581a680e712043c3406d89021dd2031c07300da00141da808104720b2c0fd8123091e121402384e30666091c2b881ef18b6036c07f806281b70dd4118835d06b60bfc1204081800a091c03680730732187c32f80fb01fe036c04084810301020607f81ef0ae2316c1cc861f0cb20ed40fd8409012e121403183290462145c0404063926e1ed4031889c81b7046c1cc80db08de03ec31085a70c3e19641da8131090a0b9a06dc1ef0ae2316c07d83990c4217d42d3861f0cb20ed406d813111a60a2424282e708aa0a6411288ce85cf07bc2b88c5b076a114425d809905ce145c5a042e78116234a158c4810eed066e5b2819b16bd091e0368005076a0ac412342cb868a0d0447a42b1868a0bda123c00500e603ec07f80b3038508a60fd812300970d140254227868a20f210ac22b01ca228a0efc4810f11070e24087ac83031fa45f4878882e30d044e8408196ca0604596406d80e6001403682c3077a0e5c30f86590cbe0202098c097196a06ec0fd8777048e207208dc4810f5d03be24087e881b71e9c072889081670e6430f86590cbe02cc20484810fc902ce42e8be91399020649d88d917d2102442e407383260012036c0fb000901a62ad821480571574015405f83d20ac200bc3ff0a4e17d4069828900d6121c2f984c309ce089c31f8c9b08b604c2002c017016601cc18388ef11c21b7c40a81fd0246011c1cb83ff0c422e2c03488ed03c614dc29a84570009017662a84bf01b6046c02f805d08ae11640774069802e01cc40a80b311de07f447083970c3e197c07680a3014a188430385f50b4e011c09183ff07961b7c475831511ca0d0414587a1045a1334471808b05ce0b2c0358487044e326c22a83610222133404082e8802f0c1c1cb861f0c4219645c5822903f6048c02384090912123400b870112b225bc0f185370a6a001622c84cf0009005e1af8229072e187c32f8277014607ec09183cb030601a4036833f01a6123424486590812149c310896d062a181c2e685a712ce0d04045811f0f8a0eec067822d114a115426681df03860ba41738171098a005a1acc61f0cb20d621b4c315105a089406f808b045a133417442298166) (q (ReplayFast.packedGroup 6 0x7400d803701fe00a419d83950c42181c015804703ea00142ad80210152331426684d908fa112460880b500e60cec05880a703ee2d342858552808f00ac00d803701fe03ca015c029006e03fc00e804706760e5430f865f005601a404140478052006c01b80ff06760074031832500ba066424c824f01b500a600d803701fe007400288a7005225f44bd838103ea157417180a9174e0fa44b4882f072e247c30f82370cbe2fa4473403780360074002803701f6011c04f833b072a18842d3811f040e1ec201bc38f006e0412023c04706760e5431085a71716047c18b40478f92229c1fe897c806f006c00e83e3000a0074023805f00a60174058833b072a18842d3811f0f5a187c0e080d30bf61f941448601006e159c27a8c1106aa0a9c242803109060484159830d16a606945a3405f80be158402f81ef18b62502023c04707c60cec1ca80b708fe049205bc56902320ab427a819906aa0d9420b803d0922026e018814902ca0fc46534047808e0e5c23f87b6808f0f8c2b48203066213d40e3803d0136033c264861f0c42197c2d38046803702dc00e800501ba006c48f80f701be06dc49140df86760e5430f865f0107020c466401b813e0cec00d839481bb037400e83e3003a06dc17940dd81fe02dc002801d01ba0f8406f80fb00a503b62d3811a81bf017446c40dd81fe03ec1cb861f0c42197c2d388d5008f03745f4804681b723b402e8834816f02dc07780b7003a00140a0809f06760e5431085a702b606b4091409f999a027a05bc01d000a037c07f80f701da13d40f880b70ab60e041d1821302220954608821b082e068205bc4f503e2082409d81990ac612542488255016e0a8c073825b043602c41ed81cd01b503b607f80ec81bf0074087833b072a18842d3814101be04c40a240df86760e5431085a701be017408f87a08283042400e410f803a0014087413b9066017447540ed91ce03b41cb81dd0c3d04c62b18123823e1f3208dc11f0f09043e1cb86210b4e027c084c1eb0661037608f87e0813f047c3e4409b9126243c1fe87a880c304cc16d402798060cac04d401d804e007403080ff13110186030801d004e001407b809e81a304fc0a8409f906604bc4bd406181fe0076013801d000a1ff413989d6803b009c002801d12f609cc3e6401d81f60074097805384e61e1200ec7ef128203ec00e80fb00a6214a00ec1ff01a2149c429890d03fa027c03089d5003a07a432f865903b609d465a819f0501027e1ca86210b4e027a030c3b50431017e4ea87ef07fa231a029c29d0039011e08f8780804f0014023805f01ba0cec1ca8621171603dc07f8053004e22bc0f3892700c2262a013c0ff025e2084030802680a703fc0298217061e249422a8537037602c441040ed81ee20ba06ec0ff01ba229c48f80ff00c200a44be40dd80a6247a02fc047000a03fc07b80ed00be0cec097839506b22052039c3371059017e41788e7005e25a2023c00500be113402387d10f92046c19d83950c3e18842fa8b8b02121e4c0f387cf0f8a04243c985fb0cb2149c1448073090a0372039c56b05ba0b0c0e487c1004201cc11287c6821317ec32c820b0a4e2ecc3e28485051203762a58547056606fc1868600808f001407d80dd02120cec1ca86211716048c19d810f008d042606e82010442042202fc005089a017c07d87d10f921e8419d81fb0556025a092c7bd00521e42084c7f100521e5a02fc11b0212017c091c0890f7e04bc3bc411b8fa21f24097877a80bf042419d83950c422e2c02f810f825e1e1c3bc81e7001a1dd2084c7810fe61ea401787e081db20dc477805d12fd033e29081b3036210f42168148811307fc2b8834e80bf1ebc3c4805d83f202c200bc1c906f603b4073400580be017400b80cf000a005c02e805f123225840b3806112ca258c152895b01120072067c0f71051017e00b805d00be02b448c40a588f6197202fca7300bb03ec02f801700ba03fc02f8017108e001402f80170fba02942d2861f022a0e544d583b5092626da052c20106da074c0ed893480bf03fc00280170ae6017c07d80a5089a1f7a052c3970c3e18842d3809d00da028e08f87b2813b047c3be4037914600a44a44017802e02b407d80f7006d01ce2b58c9b053611540b684bb0a7a145c5b24037872e006e23f87b0802f00dc00d8017104100de01b839680c3043c24b8141031d014e10280d503e2056c5ca817301ea053c09281a8806f005c039801b000a18845c586070b4e20cc01383b1021e20b424b814102fa0d041b48826804f081406a883503ce202c0f8815b061e0d9c07a814f04b6014c04e4017802e009c18d8072802f0e5c0028073019e00dc00d8027057207d41c0817b060e01844c486210c3e196432f827704ea32d403a80a5014625b43888975002e22aa030c6210bea187c32f82d10696136c2be82fb08aa088c64d829f12e22294380806104ee06f413a40cf804e01cc00d8005130e03bc06740f3930e033e01488aa804f01cc00d800502ce009c1d8810f045a033c26684550586101c1ca861f0c4219642fa860701e605fc0a0891d049a245a079c977049a255a013c3970c422e2c01382d5124a0c3c22a81e30a6d009e3108b8b02ce03cc4c581e703c622bc013853681e7187c1838089033a187c32c8cb500ea0ffc32f82770146) (ReplayFast.packedGroup 6 0x133441a836103ea11cc232814b024e086c4028c07197d00e6022803f007211343d0403980c200e407d805d007e1f340fd811f0b4a01cc64b404581f600e2020c08b008900fe07b8039800a00fc01c80410eee047c2d38621072a0aec0274039800a0afc020803903f600fc00a806f0a9603b432e4041807e03fc00282bf106500e601f8005002a01b4428803910be01043c48273023e21542d382330c4202cc1ca4039807e00540368851076a00e2020c03f002a0102036c03f002a045431085a7023e1e24020c0ff106d00fe226803f008201843d64041807e001407f82bf11d500fe02e806d008207a4012852503f2034c002811f010e1694058865f0cb20d1413a8cb5057624a40c1803f012901b600282bf0145017600282bf089a005402e87fc80830014020809f004a0224036843f03c2021c058834505862642036c06d0082027c0448025002a027404182d3013502764b3809d0229022604480a9014a02da054c025076a25b2044c02503c2021c04480b0813f01040308015013e276c00a83b51311027e054801500e205c404f40a9802a0b4c4df404180da02a401280a30fce00141c78040814701b400a80a2815301b400280150ffe02a421587d0815300543fe406d800a0afc035802501fe001415d8073129e32d41a28cce80d7001415f805d81fe00544c44039906e005600282bf019e021c1398005002a01740368039130e0634266806b06ee25ec1a582d105fa0c82036c0cf04e6001402e80a9018a01ac036897a818b033c08f85a50cbe017406240a9819e09cc02e80a912f60a544c340cf802a01743e640a9802a02a2022c47105920cd41814015800a011406784f3070e035429582d104ae0d2c193828d051e014400a8091082a0f640a540cf800a0afc02e80cf01bb0a944ba40cf80ba261c02282b90635011607b806100ba25ec02e813b1246011443c40c5819e20ca054ca7300bb00140c9806100ba0c14054839480bb018407f805d0c42169c08f80c50455017607f805d01ba01840c987ee81bb03ec0c9811f0b4a197c02e806101d2214a02ec0fb00c203fc13987ad00ba1e1206bc5a701c50316022878e813b188404e85a70189027630f86210cbe169c5f480d70f4101be04e881e80d70d5c4ba400380060abc037806b0c02072c18884c301d5023e0f0808f016302c41ca40db88ba261a06bc28b11c9025604a88de819f045c47540c58516259a05bc4091395025e11f82a08093025c024830b07a102c61418620807b0fdc01e8169058e132a055c49f15f102a61a282bb1335028e3fe80250fc900fe0ff803e813f07e4665409d909a123c42e409b937a00944e94095804a253a044c3411375020e215800480f70e1c0234073891e25b2036c38b0a56035c1688257051a083c279813d0696128c20a832680c30afc002404589ea0a9a01fc19703b500d60fc80f0804f158c27a81990a3a124424a821c801f00d411e400b877205bc270400980120114005847706fa1102005c009008a11dc036800b01ee07cc5ca82b7001e15f425281470132009c06480cb15e9009e59f80c5162d002e00481f3008a11dc5ca803f17260afc03684a502f2051c007850700c2086c04c80ab025a002c03d81cf004e0aec5c78ba306d605ac57d80cb16950186004804506fa0182036c00905de0112030c0230209012e0e7815f06250116004804b0ade01140364007800e0252025c009130215ac13083bb05860264172895f12e6254c1b18225167101062158104805b00b44c240098012228403980410856002449980fb104a07bc2b8804b0f7203942d2827f0cbe235c5f48938809703fc020c921001301cc044887700e601840048073087a0afc161815700be041405688a911d21f2c4b5895f12a625e424780e5043e012a016c02512d5002603989850aba0b8c0048105008204dc21a814d005900262ae800880e72604036c56f03de316c4a1406989f60a9a01cc20d0ab60c2401c815d038e01a409c8339019901a62ad84d317c900e61db849d0071018e2e881b880bf07d41c08caf0251014e085810d0bb1012e1448244808f158c12a4037806e094a01ec3f702d20d4201bc415005730740c740298aca330a00ec4f300b10026662846907660e0417181f501aa14ac104801d0011006e12a836509ea04246088495093212441aa809b055900160028029003603fc48c40058052006c0028931060a18842d380a2805300ac07b80288057006c014802b01fe2582015c0190036001401b895d09ea158c01e802b105100de07f8029803600a401b87dc8053001400d802904e6257201bc019055200a4539402b80ba2382014c0fb000a006c00c8029060a18842d3809d00ba012c08f87dd0ad232a2014c7d9023e00a44d74019803600ac00c89b88057006c00c896101f6006400d802b025e211a015c01b000a26ba00cc01b0056259400c80f90ae600640f68005003626c4424805d04fe2412015c01900360014015812f01ee03fc414402b81fe257200cc02b060a18842d38019003603ec08f87c28057006400d800501f62572014c5a70c420e541a282c31319006600c801b060a11fc3ef812f0ef90066002801b13621f644ae80050036210c2b9811f0b4a01b44984009859a125400c8249020e03d40048112803b0b8c2ae823708d22e9a00dc03701ee)))) (q (q (ReplayFast.packedGroup 6 0x144004809d002603b2028c0fb01ee01d4089403b807601440168b70809301245be409f8abe196a02bc41918722f040ca404d813e028c02680571629028e586802916f5027e58f8b8300a22dfa04dc8ab01b601b202ec10d00ba03aa044c12307fa049203ac06905520412038c0270161011e1c5804700d1009e08c80690ae6003407d809501f201d4044809b087a07e40388be90b6216d45c585cf004e12ec15f8485019e028a013c43d01660564077812108aa0554070812b013e061c013848f0151023e1d0808f014a014402b8b84814b2c445c0839f00522df2050c1c5188101e61bd8078812f0e0c1a683ce80772c1c01d8b1080ff2c8403f8b06811f2c74590804d1621000600082f8805b09b4016408b84de00b203fc26b0059016619e802c80af09a4016405184ce00b2026c26500590126131802c8077097c016402984e200b200ec0cb01a1006e00580588027159c00d40078026001a005c04d0202015c026834d00a202640d781d1072200a400e8565070e064c279839d057a0b0416283b902de002c016851b081620cc066852f00920c7c05c834300da26ec01d890a80af01340d781c5003a15941b98ba7193a136400082bd18690126026834d09e60cb400e802902de1594024839100ae0b0460a809700590126024804c80c702bc09f806280d704a4078404d870e064c03480470225008660d82d105fd0056178815080230d0c01640018012327c004839b014200240f9804d00120e84050800903e60af40458015020214a45d3845508ce03f4000801101320082008c07f052200445e8402180d6032200ac009073e00240f9802100120b0401682bd014207cc09883a1174e119c23a80150526148420782a081170e7c0044081815601ae05d80c3017e2bca01bc0fd006e02b407d8112806f03f403482bf058600dc07b80fb0012082c035843d010212cc5d9808a81030204016406b81fa03ec05b403d807a00b202ec225005901261a38050805b00b407482c512a900b6081812d0cba01ac0348115014a021c02e802d031a12ac07184cd08aa023c21e81d50a3a009c24284e30a8e0122096c11508f6029208ac10101fe03a2088c45d0c710176004805c81df0b1400440a5814a040c3e040e3925a0b1408a40cf85120bb2062c00d0139022e04580ec813b002408840738812020a035c57300d301a404e80ef01c603fc04a806b023e169432f8072813b03ec0714095820603ec09b80c5012a13d427d80ff0136027409680ce826f04cc100809509de13e40c582cf028502861b98008812b04dc08180a1197a025209bc5730142081410881c90b51028610280ff026e084407d8103038e06c40d981330142026c062811f0b4a197c13b809d0356025209bc1370312314a09bc043020612cc04a4063840a018a098c23b07a609f2036c06d02062582028c385003a13cc0288349050d01661298419082a0162010c56d004104be1e982b4825b07f422240cb858a22aa059c79b058a02ca064c39f015702ac06580c915e1046e07980710235022e07580d107fa02c2039c07317d2022a094c06f17d2020a001c00306c500260018008824f000c0b5412580062252091c0031225048600187f6823b000c4d2411b8006235a08cc0030f71045e0018932822b000c495411380062482088c0031289043e0018946821b000c4b9410b80062702084c0031359041e001897881f3000c3c140f580062112079c003104903c6001883081df000c42b40ed8006260a075c00312bd03a6001895281c7000c4c040df8006228206ec0031021035e00188c481a7000c45d40d1800622a2067c003110503160018806816f000c43b40b380061e62058c0030f9502a600187f8814b000c3e940a380061f6a04fc0030fd5027600188888137000c3c640958006221a047c00310f5023600189c68117000c4e2408980061f8a042c0031271020e001896a80ef000c480407580061eaa039c003122101be00188e880db000c4d9406b80061fd2034c00312850186001884a80bf000c42c405d8006267202dc0031309014e00189b4809f000c46440498006267a022c46b023901060018983058a261a01fc565007e010200ac373002901061068c82807f079465d4039838a0baa016c0030fa60d5c4ca4019800623a40168830802b15b413d40059392000e2268003000a0afc1a280190faa0aec00240038902000c0028019002a03ec15f8784802b00fc00c87b0800700fc00a8003000a0afc115400381a600e40bd81e1011e02c41ca808d010a187c310800301ad00fe240803e8007196432f852703fa09d413b8cb500ea014c001403f807e010407d801900c21e12020c01500720a7430f8394807f018400c87cc802b120400a801900c21ff200cc0ff002a006415f8015003200fc1a282bb12a900fe01f81e30a620e543108b8b0a6a1334020804506360e3c00a8575074a25ea022c06b025e03dc419404181ba00fe00a8019057e248c07b803f002a006401c8041130e016c0fa80770752044426d857d012211940938c51019a25ec1a5801f04a23112020c039007e010441780691009010612c806b03fa00e4024813310f100fe035803f01ee04bc410403f81ee00fc0358015003200e402d80ef025e20d402f811101220344402403f81ee25d4183806b002a006401c8041025e) (ReplayFast.packedGroup 5 0x19443a4005800e0012006c02d00260032002c02d00260012003c003005a001c206841100260094218818f10ea06140088059110a00844404007800600b4003844307ca0f9c0098027004a00640058427178a31b40108279002d001e21c802b005a00a40098027004a007c00c800f0062020400a80071789005601c8c45177a01f413c8033002900c6014802d18da002c11d803d05a200d2007c439084e002c007823d00620202015c03b087200b401580370052004c013818f0266002c01ec00f047a3054040403b805a00ac001844307ca004c013800a8013027c004403984ba002201ac0970011006e00d8008805f00fc004402d85820022014c2bd0011009e1d08008804b0e6c004400580120e84002400180020c8a011c1030011007e07e80088033040400440178172005c05e8afc802f031c0608b3280270e7c004400d811e00260018068800b001400480d901162e12004c029005a2dda002c07f1639000e00282c500120afc07680eb00060014162800d03ce0ff432780710cbe03dc035400d858a003400182bf01ae049406f801301ba005c06784850331000e00282c50006044a002c019058a002415f800d01fe009c00f80950026008c0028545002e0ff4046802f0245008e02f80dd0222018200fc09d010a044406f400580320b140138009001a022408f85a50cbe0b145f483f3000a01ec085401981fe0b1415f80190006045a00cc2c5057e047403b801900a6045c1628027057e03ec03d80f507e6042200cc1170026009407a4017809e034c06b80dd005e0492001c2bf000602541628009001a0b0c00e808301d603b402e845d05120f0a001c003012a00dc18c400380060254021802280070afc0b08163052207640e4837b01aa000c01b82c3058a039c00b80910126062400c8057071a0b5c605803c8033018c00f831d00a9000e0d681c90932063c1068cd3058a000c01b8019026a06ac03c81048033072412580b6801b003400c8023858a02da00cc2c3057e00d42568175179600e402284b3058a00ec0f8817703a6057c00c8003092a012c1bd80cd1872008c01e82f517c900ee00682c5020a004c0894035801a0b1400c81990225006600682c50226004c1b78018801b0b140f583e1065e03ec07f800d018a08040798071006a019c2d2865f010a043c08d8274806b021c0384013808e03ec07b805b00e2047c2d28659006e01cc037400b80762dd40248b1c800701d400180ff001601440098cab01e20434083808300de029c268833705c200d2009c00301fe044a001c051020a002c0288013001615a404c800300a2049c05a8b32807b12c401e40758016)) (q (ReplayFast.packedGroup 2 0x643e6802700da25b4144817505be007432a80408017009c009802d00160036011800312da00a40368289000a121400f883305da23ac00c87cd005a090c60e841500360acc0508bbb0bfa2e542d380e50039001e0148003005a04bc14b809b009900160038029000600b40028bcb004e003460e818f02a6) (q (ReplayFast.packedGroup 1 0x7c41982ed11d6004c0068001005e0fac1f283ef001e00240034001801600140148003005a2e6c11d800f00022eea007c029005a002c5e580030046) (ReplayFast.packedGroup 0 0x16008c001896d005201b41448005090a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18931 : (runProg 6 (evenMask 217) (s18931,get4 s18931 0) p18931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h12 h26 h28 h46 h47 h56 h64 h72 h76 h80 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u90 := (R u26 Z1307 26)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u28 (R u26 (R u12 Z1416 12) 26) 28)
  have u32 := (R u28 (R u26 (R u12 Z1425 12) 26) 28)
  have u20 := (R u28 (R u26 (R u12 Z1427 12) 26) 28)
  have u60 := (R u28 (R u26 (R u12 Z1429 12) 26) 28)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18931 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5193 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1581 93),(R (R Z6026 u64 64) u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2587 49),Z3699⟩,⟨⟨Z459,(R (R Z5399 u20 20) u56 56),Z459,Z459⟩,⟨(R u104 Z1856 104),(R Z6398 u64 64),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2785,Z4172⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5554,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z2186,(R Z6839 u68 68),Z2186,Z2186⟩,Z3042,(R (R Z4521 u32 32) u103 103)⟩,⟨⟨Z1158,(R (R Z5743 u32 32) u56 56),Z1158,Z1158⟩,⟨(R u109 Z2365 109),(R Z7786 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3325,Z5067⟩⟩,⟨⟨⟨Z35,(R (R Z5247 u27 27) u32 32),Z35,Z35⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6098 u64 64) u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2628,Z3759⟩,⟨⟨Z512,(R Z5449 u27 27),Z512,Z512⟩,⟨(R u104 Z1951 104),(R Z6478 u88 88),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2835,Z4247⟩,⟨⟨(R Z930 u90 90),(R (R Z5658 u27 27) u32 32),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z2232,(R (R Z6873 u64 64) u68 68),Z2232,Z2232⟩,(R u124 (R Z3103 u92 92) 124),Z4556⟩,⟨⟨(R u93 Z1292 93),(R Z5785 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u104 (R u80 Z2481 80) 104),Z3388,(R Z5104 u32 32)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5277 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1763,Z6182,Z1763,Z1763⟩,(R u124 Z2674 124),Z3854⟩,⟨⟨(R u12 Z574 12),Z5480,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u104 (R u72 Z2074 72) 104),Z6576,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,(R u49 Z2901 49),Z4314⟩,⟨⟨Z980,(R (R Z5694 u27 27) u56 56),Z980,Z980⟩,⟨(R u12 Z2255 12),(R Z7277 u64 64),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3208,(R Z4632 u103 103)⟩,⟨⟨(R u29 Z1476 29),(R Z5823 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2516 113),Z3495,(R Z5138 u32 32)⟩⟩,⟨⟨⟨Z266,(R Z5313 u20 20),Z266,Z266⟩,⟨Z1821,Z6268,Z1821,Z1821⟩,Z2762,Z4123⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5533 u32 32),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z2156,Z6658,Z2156,Z2156⟩,(R Z2997 u90 90),(R Z4379 u32 32)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5721 u32 32) u56 56),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2316 109),(R Z7629 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3294,Z4691⟩,⟨⟨(R u29 (R u26 Z1506 26) 29),(R (R Z5958 u68 68) u71 71),(R u29 (R u26 Z1506 26) 29),(R u29 (R u26 Z1506 26) 29)⟩,(R u113 Z2549 113),Z3632,(R Z5166 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5204 u20 20) u56 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1592 93),(R Z6038 u70 70),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2591 49),Z3710⟩,⟨⟨(R u12 Z472 12),(R Z5411 u20 20),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u45 Z1873 45),Z6422,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2802,Z4184⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5566,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2197,(R Z6849 u68 68),Z2197,Z2197⟩,(R u124 Z3080 124),(R Z4531 u32 32)⟩,⟨⟨Z1187,(R (R Z5749 u32 32) u56 56),Z1187,Z1187⟩,(R u109 Z2421 109),Z3335,Z5072⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5259 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1730,(R Z6118 u71 71),Z1730,Z1730⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z3765⟩,⟨⟨Z525,(R Z5459 u32 32),Z525,Z525⟩,⟨(R Z1975 u70 70),Z6534,(R Z1975 u70 70),(R Z1975 u70 70)⟩,Z2867,(R Z4257 u20 20)⟩,⟨⟨(R Z934 u90 90),(R (R Z5664 u27 27) u103 103),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2237,(R (R (R Z7117 u64 64) u71 71) u88 88),Z2237,Z2237⟩,(R u109 (R u93 Z3141 93) 109),Z4567⟩,⟨⟨(R u28 (R u26 Z1323 26) 28),(R Z5795 u103 103),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,(R u49 Z2498 49),Z3455,Z5109⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5284,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1788,Z6206,Z1788,Z1788⟩,(R u113 Z2708 113),Z3861⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5502,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u45 Z2084 45),Z6590,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2927 113),Z4332⟩,⟨⟨Z985,(R (R Z5703 u27 27) u56 56),Z985,Z985⟩,⟨Z2270,(R (R Z7342 u64 64) u88 88),Z2270,Z2270⟩,(R (R Z3234 u47 47) u64 64),Z4656⟩,⟨⟨(R u93 Z1486 93),(R Z5831 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2521 113),Z3505,(R Z5142 u32 32)⟩⟩,⟨⟨⟨Z314,(R (R Z5323 u20 20) u56 56),Z314,Z314⟩,⟨Z1828,(R Z6290 u64 64),Z1828,Z1828⟩,Z2771,Z4136⟩,⟨⟨Z724,(R Z5537 u32 32),Z724,Z724⟩,⟨(R Z2162 u46 46),Z6674,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z3025 u27 27),Z4384⟩,⟨⟨Z1107,(R (R Z5726 u32 32) u103 103),Z1107,Z1107⟩,⟨(R u109 Z2321 109),Z7734,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3299,Z4704⟩,⟨⟨(R u29 Z1510 29),(R Z5978 u68 68),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2553 113),Z3641,(R Z5171 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5217,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6062 u70 70),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R u113 Z2605 113),Z3724⟩,⟨⟨Z492,(R Z5423 u103 103),Z492,Z492⟩,⟨(R Z1920 u103 103),Z6438,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2815,Z4196⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5577 u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2205,(R (R Z6855 u64 64) u68 68),Z2205,Z2205⟩,(R u124 Z3086 124),(R (R Z4537 u32 32) u56 56)⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R Z5766 u103 103),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64),Z3353,(R Z5090 u27 27)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5263 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1737,(R Z6142 u71 71),Z1737,Z1737⟩,(R u124 Z2663 124),Z3793⟩,⟨⟨(R Z559 u76 76),Z5464,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1996,Z6554,Z1996,Z1996⟩,(R u104 Z2872 104),(R (R Z4266 u20 20) u27 27)⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5674 u27 27),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2241,Z7181,Z2241,Z2241⟩,Z3158,Z4584⟩,⟨⟨(R Z1408 u92 92),Z5806,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2507 113),Z3462,(R (R Z5127 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5297,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1811,Z6222,Z1811,Z1811⟩,(R u113 Z2720 113),Z3874⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5523 u27 27),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u109 Z2110 109),Z6630,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u26 Z2965 26),(R Z4338 u103 103)⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z5710 u32 32),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R u124 Z2280 124),(R Z7551 u64 64),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3258,Z4668⟩,⟨⟨(R u93 Z1491 93),(R Z5849 u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2525 49),Z3545,(R Z5147 u32 32)⟩⟩,⟨⟨⟨Z320,(R Z5331 u20 20),Z320,Z320⟩,⟨Z1838,Z6366,Z1838,Z1838⟩,Z2776,Z4151⟩,⟨⟨(R Z750 u47 47),Z5542,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z2176,(R Z6748 u68 68),Z2176,Z2176⟩,(R u124 Z3030 124),(R (R Z4472 u27 27) u32 32)⟩,⟨⟨Z1117,(R (R Z5731 u32 32) u103 103),Z1117,Z1117⟩,⟨(R u109 Z2328 109),(R Z7740 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3305,Z4731⟩,⟨⟨(R u93 Z1534 93),(R Z6001 u68 68),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2557 113),Z3649,Z5181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5226,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6082 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2615 113),Z3738⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5430,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z6458 u88 88),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z2822,Z4227⟩,⟨⟨(R Z906 u20 20),(R (R Z5654 u27 27) u32 32),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2223,(R Z6866 u68 68),Z2223,Z2223⟩,(R u124 Z3095 124),(R Z4547 u32 32)⟩,⟨⟨(R (R (R Z1225 u8 8) u32 32) u56 56),Z5773,(R (R (R Z1225 u8 8) u32 32) u56 56),(R (R (R Z1225 u8 8) u32 32) u56 56)⟩,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z3373,Z5097⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z5268,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1753,(R Z6156 u71 71),Z1753,Z1753⟩,(R u124 Z2669 124),Z3816⟩,⟨⟨(R u12 Z567 12),Z5474,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z2003 u47 47),(R Z6566 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u104 Z2883 104),(R Z4274 u20 20)⟩,⟨⟨Z970,(R (R Z5682 u27 27) u103 103),Z970,Z970⟩,⟨Z2247,(R Z7256 u64 64),Z2247,Z2247⟩,Z3195,Z4616⟩,⟨⟨Z1412,(R Z5813 u56 56),Z1412,Z1412⟩,(R u113 Z2512 113),Z3467,(R Z5133 u27 27)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5305,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1815,Z6238,Z1815,Z1815⟩,Z2751,Z3880⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5528 u27 27) u56 56),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z2136,(R Z6650 u64 64),Z2136,Z2136⟩,(R u124 Z2983 124),(R Z4356 u56 56)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5717 u32 32) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z7588,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,Z3263,(R Z4679 u56 56)⟩,⟨⟨(R u93 Z1497 93),(R Z5865 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2529 49),Z3589,Z5159⟩⟩,⟨⟨⟨(R u1 Z420 1),(R (R (R Z5369 u20 20) u32 32) u56 56),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u104 Z1849 104),Z6382,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2781,(R Z4160 u103 103)⟩,⟨⟨(R u80 Z806 80),Z5546,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z2182,(R Z6772 u68 68),Z2182,Z2182⟩,(R u124 Z3034 124),(R Z4508 u27 27)⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R Z5738 u32 32),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u109 Z2361 109),Z7776,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3318,(R Z5061 u27 27)⟩,⟨⟨(R u29 Z1567 29),(R Z6010 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2577 49),Z3677,Z5186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5194 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1583 93),(R (R Z6028 u64 64) u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2588 49),Z3704⟩,⟨⟨(R u12 Z460 12),(R Z5403 u20 20),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1858,(R Z6402 u88 88),Z1858,Z1858⟩,Z2786,(R Z4175 u56 56)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5555 u56 56),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z2187,(R Z6841 u68 68),Z2187,Z2187⟩,Z3043,(R (R Z4523 u32 32) u103 103)⟩,⟨⟨Z1164,(R Z5745 u32 32),Z1164,Z1164⟩,⟨(R u109 Z2409 109),Z7818,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3327,Z5068⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5248 u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1712,(R Z6102 u71 71),Z1712,Z1712⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3760⟩,⟨⟨(R u12 Z513 12),(R (R Z5450 u27 27) u56 56),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1956,(R Z6482 u88 88),Z1956,Z1956⟩,(R Z2836 u103 103),Z4248⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5659 u27 27) u32 32) u56 56),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z2234,(R Z7100 u71 71),Z2234,Z2234⟩,Z3105,(R Z4560 u103 103)⟩,⟨⟨(R u93 Z1293 93),Z5788,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2490 49),Z3434,Z5105⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5279,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1765,(R Z6186 u88 88),Z1765,Z1765⟩,Z2677,Z3855⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z5482 u103 103),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u104 (R u72 Z2075 72) 104),Z6578,(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,(R u49 Z2907 49),Z4315⟩,⟨⟨Z981,(R (R Z5698 u27 27) u56 56),Z981,Z981⟩,⟨(R u12 Z2257 12),(R Z7286 u64 64),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3209,(R (R Z4636 u56 56) u103 103)⟩,⟨⟨(R u29 Z1483 29),(R (R Z5824 u56 56) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2517 113),Z3498,(R Z5139 u32 32)⟩⟩,⟨⟨⟨Z267,(R Z5317 u20 20),Z267,Z267⟩,⟨Z1822,Z6270,Z1822,Z1822⟩,Z2764,(R Z4126 u20 20)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z5534 u32 32) u103 103),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z2157 u46 46),Z6662,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z2999,(R Z4380 u32 32)⟩,⟨⟨(R u93 Z1083 93),(R Z5723 u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2317 109),(R Z7669 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3295 124),(R Z4694 u56 56)⟩,⟨⟨(R u29 (R u26 Z1507 26) 29),(R Z5962 u68 68),(R u29 (R u26 Z1507 26) 29),(R u29 (R u26 Z1507 26) 29)⟩,(R u113 Z2550 113),Z3633,(R Z5167 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5211 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1593 93),(R Z6046 u70 70),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2602 113),Z3712⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R Z5420 u32 32),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1894,Z6426,Z1894,Z1894⟩,Z2804,Z4187⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5568 u56 56),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2198,(R Z6850 u68 68),Z2198,Z2198⟩,(R u124 Z3081 124),(R Z4532 u32 32)⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R Z5752 u32 32),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,(R u109 Z2424 109),Z3337,(R Z5074 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5260 u32 32) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1734,(R (R Z6122 u71 71) u88 88),Z1734,Z1734⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z3767⟩,⟨⟨Z554,(R (R Z5460 u32 32) u56 56),Z554,Z554⟩,⟨Z1989,Z6542,Z1989,Z1989⟩,Z2868,(R Z4259 u20 20)⟩,⟨⟨Z936,(R Z5667 u27 27),Z936,Z936⟩,⟨Z2238,(R Z7154 u71 71),Z2238,Z2238⟩,(R u109 (R u93 Z3147 93) 109),Z4568⟩,⟨⟨(R u26 Z1327 26),(R Z5798 u56 56),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u49 Z2502 49),Z3456,Z5110⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5287 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1789,Z6210,Z1789,Z1789⟩,(R u113 Z2713 113),Z3866⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5505 u56 56),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u45 Z2089 45),Z6594,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2942,Z4333⟩,⟨⟨Z986,(R (R Z5704 u27 27) u56 56),Z986,Z986⟩,⟨(R u124 Z2271 124),Z7379,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R (R Z3235 u47 47) u64 64),(R Z4659 u56 56)⟩,⟨⟨(R u93 Z1487 93),(R (R Z5833 u56 56) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2522,Z3506,(R Z5143 u32 32)⟩⟩,⟨⟨⟨Z315,(R (R Z5328 u20 20) u27 27),Z315,Z315⟩,⟨Z1832,Z6350,Z1832,Z1832⟩,Z2773,(R Z4144 u27 27)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5538 u32 32) u56 56),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z2166,Z6678,Z2166,Z2166⟩,(R u124 Z3026 124),Z4388⟩,⟨⟨Z1108,(R (R Z5727 u32 32) u103 103),Z1108,Z1108⟩,⟨(R u109 Z2322 109),Z7735,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3301 124),Z4707⟩,⟨⟨(R u93 Z1528 93),(R (R Z5982 u68 68) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2554 113),Z3642,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5218 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6066 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2612 113),Z3733⟩,⟨⟨Z503,Z5425,Z503,Z503⟩,⟨Z1924,Z6442,Z1924,Z1924⟩,Z2817,(R Z4208 u27 27)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5579,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2209,(R Z6863 u68 68),Z2209,Z2209⟩,(R u124 Z3089 124),(R (R Z4539 u32 32) u56 56)⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R Z5767 u103 103),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47),Z3357,(R Z5091 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5264 u32 32) u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1749,(R Z6146 u71 71),Z1749,Z1749⟩,(R u124 Z2665 124),Z3794⟩,⟨⟨(R Z560 u76 76),Z5467,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1998 u40 40) u47 47),Z6558,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,(R u104 Z2874 104),(R (R Z4268 u20 20) u27 27)⟩,⟨⟨Z967,(R Z5675 u27 27),Z967,Z967⟩,⟨Z2242,(R Z7187 u64 64),Z2242,Z2242⟩,(R (R Z3179 u46 46) u64 64),Z4588⟩,⟨⟨(R Z1409 u92 92),(R Z5807 u56 56),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2509 113),Z3463,(R Z5129 u27 27)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5299 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1812 u103 103),(R Z6229 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2731,Z3875⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5525 u27 27),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u109 Z2115 109),Z6634,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z2973 124),(R Z4340 u103 103)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z5712 u32 32),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u124 Z2282 124),(R Z7566 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3259,Z4671⟩,⟨⟨(R u93 Z1493 93),Z5852,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2526 49),Z3546,Z5152⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z5333 u20 20),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u104 Z1845 104),Z6368,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2777,Z4152⟩,⟨⟨(R u80 Z757 80),(R Z5543 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z2177,(R Z6757 u68 68),Z2177,Z2177⟩,(R u124 Z3031 124),(R Z4476 u27 27)⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R Z5733 u32 32),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u109 Z2358 109),Z7748,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3308 124),Z4732⟩,⟨⟨(R u93 Z1535 93),(R Z6002 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2558 113),Z3661,Z5182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5227 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6086 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2616 113),Z3741⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5443 u27 27) u32 32),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z6466 u88 88),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,Z2828,Z4228⟩,⟨⟨Z921,(R (R (R Z5655 u27 27) u32 32) u103 103),Z921,Z921⟩,⟨Z2224,(R Z6867 u68 68),Z2224,Z2224⟩,(R u124 Z3099 124),(R Z4548 u32 32)⟩,⟨⟨(R (R (R (R Z1226 u8 8) u20 20) u32 32) u56 56),(R Z5775 u56 56),(R (R (R (R Z1226 u8 8) u20 20) u32 32) u56 56),(R (R (R (R Z1226 u8 8) u20 20) u32 32) u56 56)⟩,(R u104 (R u80 Z2470 80) 104),Z3375,(R Z5098 u56 56)⟩⟩,⟨⟨⟨Z88,(R Z5269 u103 103),Z88,Z88⟩,⟨Z1759,(R Z6158 u71 71),Z1759,Z1759⟩,(R u124 Z2671 124),Z3823⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5476,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u104 (R u72 Z2069 72) 104),(R Z6567 u64 64),(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,(R Z2888 u88 88),(R Z4276 u20 20)⟩,⟨⟨Z971,(R (R (R Z5683 u27 27) u56 56) u103 103),Z971,Z971⟩,⟨(R u12 Z2249 12),Z7258,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3205,Z4619⟩,⟨⟨(R u29 Z1468 29),(R (R Z5819 u56 56) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2513 113),Z3488,(R (R Z5134 u27 27) u56 56)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z5308 u56 56),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R Z1817 u103 103),(R Z6246 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2753,Z3881⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5530 u27 27),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2144,(R Z6651 u64 64),Z2144,Z2144⟩,(R u124 Z2984 124),Z4364⟩,⟨⟨(R u93 Z1070 93),(R Z5718 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2313 109),Z7599,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3291 124),(R Z4680 u56 56)⟩,⟨⟨(R u93 Z1499 93),(R Z5871 u56 56),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2530 49),Z3591,Z5160⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5377 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u104 Z1850 104),Z6386,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2782,Z4164⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5547 u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z2183,(R Z6775 u68 68),Z2183,Z2183⟩,(R u124 Z3035 124),(R Z4512 u27 27)⟩,⟨⟨Z1148,(R (R Z5739 u32 32) u56 56),Z1148,Z1148⟩,⟨(R u109 Z2362 109),Z7777,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3319,(R Z5062 u32 32)⟩,⟨⟨(R u29 Z1568 29),(R Z6014 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2578 49),Z3680,(R Z5188 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5197 u20 20) u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1590 93),(R (R Z6030 u70 70) u71 71),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2589 49),Z3706⟩,⟨⟨(R u26 Z465 26),(R (R Z5404 u20 20) u56 56),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u104 Z1861 104),Z6410,(R u104 Z1861 104),(R u104 Z1861 104)⟩,Z2787,(R Z4176 u56 56)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5558,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z2188,(R Z6842 u68 68),Z2188,Z2188⟩,Z3044,(R (R Z4524 u32 32) u103 103)⟩,⟨⟨Z1167,(R Z5746 u32 32),Z1167,Z1167⟩,⟨(R u109 Z2411 109),(R Z7822 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3331,(R Z5069 u56 56)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5253 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1723,(R Z6106 u71 71),Z1723,Z1723⟩,(R (R Z2651 u20 20) u56 56),Z3762⟩,⟨⟨(R u12 Z517 12),(R (R Z5456 u32 32) u103 103),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u104 Z1962 104),(R Z6486 u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R Z2837 u103 103),Z4251⟩,⟨⟨Z932,(R (R Z5661 u27 27) u32 32),Z932,Z932⟩,⟨Z2235,(R (R Z7106 u64 64) u71 71),Z2235,Z2235⟩,(R u45 (R u29 Z3115 29) 45),Z4563⟩,⟨⟨(R u28 (R u26 Z1321 26) 28),(R Z5791 u103 103),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,(R u49 Z2494 49),Z3451,Z5106⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5280,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1770,Z6194,Z1770,Z1770⟩,(R u49 Z2682 49),Z3856⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5483 u103 103),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u104 (R u72 Z2076 72) 104),Z6582,(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,(R u49 Z2913 49),Z4316⟩,⟨⟨Z983,(R Z5700 u27 27),Z983,Z983⟩,⟨(R u12 Z2260 12),(R Z7291 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3211,(R Z4644 u103 103)⟩,⟨⟨(R u93 Z1484 93),(R (R Z5828 u56 56) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2518 113),Z3500,(R (R Z5140 u32 32) u103 103)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5318 u20 20),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1826,Z6274,Z1826,Z1826⟩,Z2768,Z4132⟩,⟨⟨(R Z696 u46 46),(R Z5535 u32 32),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z2158 u46 46),Z6666,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R Z3020 u60 60),Z4381⟩,⟨⟨Z1091,(R Z5724 u32 32),Z1091,Z1091⟩,⟨(R u109 Z2318 109),(R (R Z7672 u64 64) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3296 124),(R Z4696 u56 56)⟩,⟨⟨(R u29 Z1508 29),(R Z5966 u68 68),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2551 113),Z3635,(R (R Z5168 u56 56) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5213,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1594 93),(R Z6050 u70 70),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2603 113),Z3716⟩,⟨⟨(R u26 Z476 26),Z5421,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u109 Z1905 109),Z6430,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2805,Z4188⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5573 u56 56),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2203,(R Z6851 u68 68),Z2203,Z2203⟩,(R u124 Z3083 124),(R Z4535 u32 32)⟩,⟨⟨(R Z1196 u88 88),Z5755,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R Z2433 u103 103),Z3351,(R Z5083 u20 20)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5261 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1735,(R Z6130 u71 71),Z1735,Z1735⟩,(R u124 Z2659 124),Z3771⟩,⟨⟨Z557,(R Z5462 u32 32),Z557,Z557⟩,⟨Z1990,Z6546,Z1990,Z1990⟩,(R u104 Z2869 104),(R Z4260 u20 20)⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R Z5668 u27 27) u56 56),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z2239,(R (R Z7157 u64 64) u71 71),Z2239,Z2239⟩,(R u109 (R u93 Z3150 93) 109),Z4572⟩,⟨⟨Z1406,Z5802,Z1406,Z1406⟩,(R u49 Z2505 49),Z3458,(R Z5111 u56 56)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5288 u56 56) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1791,Z6214,Z1791,Z1791⟩,(R u113 Z2714 113),Z3868⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5521 u27 27) u32 32),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u45 Z2090 45),(R Z6598 u64 64),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2946,Z4334⟩,⟨⟨Z988,(R Z5707 u27 27),Z988,Z988⟩,⟨(R u124 Z2274 124),(R Z7382 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R Z3237 u47 47),(R Z4660 u56 56)⟩,⟨⟨(R u93 Z1489 93),(R (R Z5834 u56 56) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2523 49),Z3528,(R (R Z5144 u32 32) u56 56)⟩⟩,⟨⟨⟨Z317,(R (R Z5329 u20 20) u32 32),Z317,Z317⟩,⟨Z1833,(R Z6354 u88 88),Z1833,Z1833⟩,Z2774,(R Z4147 u32 32)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5540 u32 32),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z2171,Z6690,Z2171,Z2171⟩,(R u124 Z3028 124),(R Z4408 u56 56)⟩,⟨⟨Z1111,(R (R (R Z5728 u32 32) u56 56) u103 103),Z1111,Z1111⟩,⟨(R u109 Z2324 109),Z7738,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3302 124),(R Z4716 u56 56)⟩,⟨⟨(R u93 Z1529 93),(R Z5990 u68 68),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2555 113),Z3644,(R Z5174 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5224 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6074 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2613 113),Z3735⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5426,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1930,(R Z6446 u64 64),Z1930,Z1930⟩,Z2818,(R Z4211 u32 32)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5586,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z2211 u47 47),(R Z6864 u68 68),(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R u124 Z3090 124),(R (R Z4540 u32 32) u56 56)⟩,⟨⟨(R Z1200 u71 71),Z5769,(R Z1200 u71 71),(R Z1200 u71 71)⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3359,Z5093⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5266 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1751,(R Z6150 u71 71),Z1751,Z1751⟩,Z2667,Z3799⟩,⟨⟨(R Z561 u76 76),(R Z5469 u56 56),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R Z1999 u40 40) u47 47),Z6562,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,(R u104 Z2878 104),(R (R Z4270 u20 20) u32 32)⟩,⟨⟨Z968,(R (R Z5676 u27 27) u56 56),Z968,Z968⟩,⟨Z2243,(R (R Z7237 u64 64) u88 88),Z2243,Z2243⟩,(R (R Z3181 u46 46) u64 64),Z4596⟩,⟨⟨(R Z1410 u92 92),Z5810,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2510 113),Z3464,(R (R Z5130 u27 27) u103 103)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z5302,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R Z1813 u103 103),(R Z6230 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2734,Z3877⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5526 u27 27),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u109 Z2122 109),Z6638,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z2975 124),Z4346⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R Z5713 u32 32) u56 56),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R Z2290 u76 76),(R Z7571 u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3260,Z4672⟩,⟨⟨(R u93 Z1494 93),(R Z5858 u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2527 49),Z3547,(R Z5153 u56 56)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z5336 u20 20) u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1846,Z6374,Z1846,Z1846⟩,Z2778,Z4156⟩,⟨⟨(R Z776 u71 71),Z5544,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z2178,(R Z6760 u68 68),Z2178,Z2178⟩,(R u124 Z3032 124),(R Z4495 u27 27)⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R (R Z5734 u32 32) u56 56),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 Z2359 109),(R Z7753 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3314,Z5058⟩,⟨⟨(R u93 Z1536 93),(R Z6003 u68 68),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2575,Z3672,(R Z5183 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5228,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6090 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2617 113),Z3756⟩,⟨⟨(R Z510 u90 90),(R (R Z5446 u27 27) u103 103),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6470 u88 88),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,Z2831,Z4231⟩,⟨⟨Z922,(R (R Z5656 u27 27) u32 32),Z922,Z922⟩,⟨Z2229,(R (R Z6868 u64 64) u68 68),Z2229,Z2229⟩,(R u124 (R Z3100 u92 92) 124),(R Z4551 u32 32)⟩,⟨⟨(R (R (R (R Z1227 u8 8) u20 20) u32 32) u56 56),Z5781,(R (R (R (R Z1227 u8 8) u20 20) u32 32) u56 56),(R (R (R (R Z1227 u8 8) u20 20) u32 32) u56 56)⟩,(R u104 (R u80 Z2476 80) 104),Z3382,Z5101⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5273 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1761,(R (R Z6166 u64 64) u71 71),Z1761,Z1761⟩,(R u124 Z2672 124),Z3830⟩,⟨⟨(R u12 Z569 12),(R Z5477 u56 56),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u104 (R u72 Z2071 72) 104),(R Z6568 u64 64),(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,Z2893,(R Z4278 u20 20)⟩,⟨⟨Z972,(R Z5692 u27 27),Z972,Z972⟩,⟨(R u12 Z2251 12),(R Z7264 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3206,(R Z4624 u103 103)⟩,⟨⟨(R u29 Z1472 29),(R Z5821 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2514 113),Z3489,(R Z5136 u27 27)⟩⟩,⟨⟨⟨Z256,(R Z5309 u56 56),Z256,Z256⟩,⟨Z1818,Z6258,Z1818,Z1818⟩,Z2754,Z3882⟩,⟨⟨Z671,(R Z5531 u27 27),Z671,Z671⟩,⟨Z2150,(R Z6652 u64 64),Z2150,Z2150⟩,(R u124 Z2986 124),(R Z4376 u27 27)⟩,⟨⟨(R u93 Z1076 93),(R Z5719 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2314 109),Z7614,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3292,Z4687⟩,⟨⟨Z1500,(R Z5875 u68 68),Z1500,Z1500⟩,(R u49 Z2531 49),Z3613,(R Z5161 u56 56)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z5378 u20 20) u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1852,Z6390,Z1852,Z1852⟩,Z2783,Z4167⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5549,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z2184,(R (R Z6778 u64 64) u68 68),Z2184,Z2184⟩,Z3037,(R Z4516 u32 32)⟩,⟨⟨Z1154,(R Z5741 u32 32),Z1154,Z1154⟩,⟨(R u109 Z2363 109),(R Z7781 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3320,Z5064⟩,⟨⟨(R u29 Z1569 29),(R Z6018 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2579 49),Z3682,(R Z5189 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5203 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1591 93),(R Z6034 u70 70),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2590 49),Z3708⟩,⟨⟨(R u26 (R u12 Z471 12) 26),(R (R Z5408 u20 20) u56 56),(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R Z1868 u68 68),Z6414,(R Z1868 u68 68),(R Z1868 u68 68)⟩,Z2801,Z4183⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2189,(R (R Z6847 u64 64) u68 68),Z2189,Z2189⟩,(R u124 Z3079 124),(R Z4528 u32 32)⟩,⟨⟨Z1174,(R (R Z5748 u32 32) u56 56),Z1174,Z1174⟩,⟨(R u109 Z2420 109),(R Z7831 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3333,Z5071⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5258 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1729,(R Z6114 u71 71),Z1729,Z1729⟩,(R (R Z2652 u20 20) u60 60),Z3763⟩,⟨⟨(R u12 Z519 12),(R Z5458 u32 32),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1967,(R (R Z6490 u64 64) u88 88),Z1967,Z1967⟩,(R Z2838 u103 103),(R Z4254 u20 20)⟩,⟨⟨(R Z933 u90 90),(R (R Z5662 u27 27) u32 32),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2236,(R (R Z7111 u71 71) u88 88),Z2236,Z2236⟩,(R u45 (R u29 Z3121 29) 45),Z4564⟩,⟨⟨(R u28 (R u26 Z1322 26) 28),(R (R Z5792 u56 56) u103 103),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,(R u49 Z2497 49),Z3452,(R Z5107 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5281 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1787,Z6198,Z1787,Z1787⟩,(R u49 Z2687 49),Z3857⟩,⟨⟨(R u12 Z580 12),(R Z5495 u56 56),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6586,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,(R u113 Z2921 113),Z4330⟩,⟨⟨Z984,(R Z5701 u27 27),Z984,Z984⟩,⟨Z2269,(R Z7292 u64 64),Z2269,Z2269⟩,(R (R Z3232 u47 47) u64 64),Z4651⟩,⟨⟨(R u93 Z1485 93),(R Z5830 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2519 113),Z3501,(R Z5141 u32 32)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5319 u20 20) u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1827,Z6278,Z1827,Z1827⟩,Z2769,Z4135⟩,⟨⟨(R Z722 u70 70),(R Z5536 u32 32),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z2159 u46 46),(R Z6670 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R Z3023 u27 27) u60 60),Z4382⟩,⟨⟨Z1095,(R (R Z5725 u32 32) u103 103),Z1095,Z1095⟩,⟨(R u109 Z2319 109),(R (R Z7684 u64 64) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3297 124),Z4703⟩,⟨⟨(R u29 Z1509 29),(R Z5974 u68 68),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2552 113),Z3639,(R Z5170 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5216,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1595 93),(R (R Z6054 u70 70) u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2604 113),Z3719⟩,⟨⟨(R u26 Z478 26),Z5422,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u109 Z1906 109),Z6434,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2807,Z4194⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5575,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2204,(R Z6853 u68 68),Z2204,Z2204⟩,(R u124 Z3084 124),(R Z4536 u32 32)⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R (R Z5764 u56 56) u103 103),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,Z2435,Z3352,(R (R Z5084 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5262 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1736,(R Z6134 u71 71),Z1736,Z1736⟩,(R u124 Z2662 124),Z3773⟩,⟨⟨Z558,(R Z5463 u32 32),Z558,Z558⟩,⟨Z1993,Z6550,Z1993,Z1993⟩,Z2871,(R (R Z4265 u20 20) u27 27)⟩,⟨⟨(R Z959 u20 20),(R (R Z5672 u27 27) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2240,(R (R Z7169 u64 64) u71 71),Z2240,Z2240⟩,(R u109 (R u93 Z3151 93) 109),(R Z4576 u56 56)⟩,⟨⟨(R Z1407 u92 92),(R Z5803 u56 56),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2506 113),Z3460,Z5114⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5294 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1799,Z6218,Z1799,Z1799⟩,(R u113 Z2719 113),Z3873⟩,⟨⟨Z618,(R Z5522 u27 27),Z618,Z618⟩,⟨Z2107,(R Z6600 u64 64),Z2107,Z2107⟩,(R u26 Z2953 26),Z4336⟩,⟨⟨Z1019,(R (R Z5709 u32 32) u103 103),Z1019,Z1019⟩,⟨Z2279,Z7522,Z2279,Z2279⟩,Z3242,Z4667⟩,⟨⟨(R u93 Z1490 93),(R Z5839 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2524 49),Z3540,(R Z5146 u32 32)⟩⟩,⟨⟨⟨Z318,(R Z5330 u20 20),Z318,Z318⟩,⟨Z1834,Z6362,Z1834,Z1834⟩,Z2775,(R Z4148 u32 32)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5541 u32 32),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z2175,Z6694,Z2175,Z2175⟩,(R u124 Z3029 124),Z4416⟩,⟨⟨Z1114,(R (R Z5730 u32 32) u103 103),Z1114,Z1114⟩,⟨(R u109 Z2326 109),Z7739,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3303 124),(R Z4719 u56 56)⟩,⟨⟨(R u93 Z1530 93),(R Z5994 u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2556 113),Z3645,(R Z5179 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5225,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6078 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2614 113),Z3737⟩,⟨⟨(R Z507 u76 76),(R Z5427 u56 56),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1943,(R Z6454 u88 88),Z1943,Z1943⟩,Z2820,(R Z4212 u32 32)⟩,⟨⟨Z883,(R (R Z5653 u27 27) u32 32),Z883,Z883⟩,⟨(R Z2215 u47 47),(R Z6865 u68 68),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u124 Z3092 124),(R Z4545 u32 32)⟩,⟨⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5770 u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),Z3372,Z5096⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5267 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1752,(R Z6154 u71 71),Z1752,Z1752⟩,(R u124 Z2668 124),Z3800⟩,⟨⟨(R Z563 u76 76),(R Z5473 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6565 u64 64),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u104 Z2880 104),(R (R Z4272 u20 20) u32 32)⟩,⟨⟨Z969,(R (R Z5680 u27 27) u103 103),Z969,Z969⟩,⟨(R u12 Z2246 12),Z7250,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R (R Z3182 u46 46) u64 64),Z4599⟩,⟨⟨(R Z1411 u92 92),(R Z5812 u56 56),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2511 113),Z3465,(R Z5132 u27 27)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5303 u56 56),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1814 u103 103),(R Z6231 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2742,Z3878⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5527 u27 27),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z2133,Z6646,Z2133,Z2133⟩,Z2978,(R Z4354 u56 56)⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z5716 u32 32),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u45 Z2306 45),(R (R Z7577 u64 64) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3261,Z4675⟩,⟨⟨(R u93 Z1496 93),(R Z5859 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2528 49),Z3550,(R Z5157 u103 103)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5368 u20 20) u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1847,Z6378,Z1847,Z1847⟩,Z2780,(R Z4159 u103 103)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5545,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z2180,(R (R Z6763 u64 64) u68 68),Z2180,Z2180⟩,(R u124 Z3033 124),(R Z4496 u27 27)⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z5737 u32 32),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z2360 109),(R Z7758 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3317,Z5059⟩,⟨⟨Z1553,(R Z6006 u68 68),Z1553,Z1553⟩,(R u49 Z2576 49),Z3675,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5231 u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6094 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2626,Z3758⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5448 u27 27),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z6474 u88 88),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R Z2834 u103 103),Z4235⟩,⟨⟨Z925,(R (R Z5657 u27 27) u32 32),Z925,Z925⟩,⟨Z2230,(R Z6869 u68 68),Z2230,Z2230⟩,(R u124 (R Z3101 u92 92) 124),(R Z4552 u32 32)⟩,⟨⟨Z1254,Z5782,Z1254,Z1254⟩,(R u104 (R u80 Z2479 80) 104),Z3385,(R Z5103 u27 27)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5276,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1762,Z6178,Z1762,Z1762⟩,Z2673,Z3852⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5479,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u104 (R u72 Z2072 72) 104),Z6574,(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,(R u49 Z2895 49),Z4313⟩,⟨⟨Z979,(R Z5693 u27 27),Z979,Z979⟩,⟨Z2253,Z7274,Z2253,Z2253⟩,Z3207,(R Z4631 u103 103)⟩,⟨⟨(R u29 Z1475 29),(R Z5822 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2515 113),Z3491,(R Z5137 u27 27)⟩⟩,⟨⟨⟨Z265,Z5312,Z265,Z265⟩,⟨Z1820,Z6266,Z1820,Z1820⟩,(R Z2757 u56 56),Z3885⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5532 u32 32),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z2151,Z6654,Z2151,Z2151⟩,Z2989,(R Z4377 u32 32)⟩,⟨⟨(R u93 Z1077 93),(R Z5720 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2315 109),(R Z7617 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3293,Z4688⟩,⟨⟨(R u29 (R u26 Z1505 26) 29),(R (R Z5954 u68 68) u70 70),(R u29 (R u26 Z1505 26) 29),(R u29 (R u26 Z1505 26) 29)⟩,(R u49 Z2532 49),Z3620,Z5164⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R (R Z5393 u20 20) u56 56) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u104 Z1855 104),Z6394,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2784,Z4171⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5550,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z2185,(R (R (R Z6828 u64 64) u68 68) u88 88),Z2185,Z2185⟩,Z3038,(R Z4520 u32 32)⟩,⟨⟨Z1155,(R Z5742 u32 32),Z1155,Z1155⟩,⟨(R u109 Z2364 109),Z7782,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3321,(R Z5065 u103 103)⟩,⟨⟨(R u93 Z1580 93),(R Z6022 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2586 49),Z3684,Z5192⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18931 ok18931)
