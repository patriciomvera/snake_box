import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s29157 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 8781505959783715651750) (lf 139646433132560) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 1144046255204073568) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 1044942877501489220) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11476770955) (lf 136347495456784) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669463) (lf 9372062976718496792620) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 1130512369261789222) (lf 6510288983) (lf 6510288983)) (lf 139104664461493)) (node (node (lf 3825393673) (lf 107214598307894) (lf 3825393673) (lf 3825393673)) (node (lf 581699) (lf 918833286473154612) (lf 581699) (lf 581699)) (node (lf 1585320401323098192) (lf 1130537662861443182) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 1121531563521933528)) (node (node (lf 11879637129) (lf 1135039060579942512) (lf 11879637129) (lf 11879637129)) (node (lf 114912455598217) (lf 109957605916744) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 972874286065451022) (lf 1908841) (lf 1908841)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 6641611587432091074604) (lf 3691421747) (lf 3691421747)) (node (lf 102158438002440724053245970) (lf 1130522262853320712) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114718383) (lf 15839133804) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 94568939520044) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 819750796135940142) (lf 8120639541) (lf 8120639541)) (node (lf 136354006221000) (lf 138005085290612) (lf 136354006221000) (lf 136354006221000)) (lf 69826975162455)) (node (node (lf 157234323701774) (lf 963880284506996808) (lf 157234323701774) (lf 157234323701774)) (node (lf 125907840344261) (lf 1135006070466150452) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 82472499068936) (lf 1925283) (lf 1925283)) (lf 14020088513050675347516)) (node (node (lf 1044931881714614408) (lf 1135001672419213328) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13758980235) (lf 963882476215369804) (lf 13758980235) (lf 13758980235)) (node (lf 16712016101) (lf 7674521155976508391444) (lf 16712016101) (lf 16712016101)) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337364) (lf 9371756731943835041836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 1130522263255973902) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507057660081) (lf 135252279214136) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1225023080250851340) (lf 107214061338670) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1007679) (lf 963865983540953134) (lf 1007679) (lf 1007679)) (node (lf 2056415) (lf 1130522266879852612) (lf 2056415) (lf 2056415)) (lf 140204310192311)) (node (node (lf 10773348923200854310916) (lf 117653516222531) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430036103) (lf 8855355989767643299894) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 8560181037701221892104) (lf 16443580645) (lf 16443580645)) (lf 1148555360443547838)) (node (node (lf 11068316684945203691532) (lf 1080962874132037648) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724033677) (lf 9298239989218691383372) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478765) (lf 1098975076168925206) (lf 68726792478765) (lf 68726792478765)) (lf 3293509))) (node (node (node (lf 13355786375) (lf 98966985670672) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 94564443127852) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 1130504671606538262) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007157) (lf 8560262142076933308496) (lf 2007157) (lf 2007157))) (node (node (lf 188435) (lf 98966986031156) (lf 188435) (lf 188435)) (node (lf 8523341879) (lf 9298239972726016966702) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 1130534362313244752) (lf 6510338135) (lf 6510338135)) (lf 66528305946681)) (node (node (lf 10847144912192639614982) (lf 1135024766928781398) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 1135007169977778230) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 101164465455116) (lf 7449927751) (lf 7449927751)) (lf 3375377)) (node (node (lf 1062946280693858444) (lf 1080973869248479248) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845521) (lf 1144046255204073556) (lf 16040845521) (lf 16040845521)) (node (lf 132507057823949) (lf 972874287676063782) (lf 132507057823949) (lf 132507057823949)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 8781505959233624260750) (lf 1135024762163740688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 9298276037806919712880) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438291503) (lf 13288996934) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 138546787147792) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 7527082325669036064814) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769429) (lf 1130534359494672422) (lf 66526963769429) (lf 66526963769429)) (lf 1117027414004498612)) (node (node (lf 5972860937) (lf 1080971125167358006) (lf 5972860937) (lf 5972860937)) (node (lf 1630403) (lf 9371864822732938641460) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 16846323828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1121531562716496056)) (node (node (lf 12416589989) (lf 1144052852273938499) (lf 12416589989) (lf 12416589989)) (node (lf 128107668971721) (lf 1144024264971288648) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282160193960349040712) (lf 7305739393590442262542) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3309941) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 7895990184446622285868) (lf 12282388627) (lf 12282388627)) (node (lf 1089988771729391762) (lf 1130537656016338952) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856913489) (lf 107764488110136) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3154255887) (lf 1135014320024813612) (lf 3154255887) (lf 3154255887)) (node (lf 1515703) (lf 9371765740242601426990) (lf 1515703) (lf 1515703)) (node (lf 761931) (lf 1130512370469748792) (lf 761931) (lf 761931)) (lf 136905775538359)) (node (node (lf 1288081174635397134) (lf 1144024264971190339) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 8412634141899923931268) (lf 9372026952319524274228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 936845488643768328) (lf 1876069) (lf 1876069)) (lf 139105000128748)) (node (node (lf 1400875) (lf 918829986595848208) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1135019264605585484) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 11812372500) (lf 16175145161) (lf 16175145161)) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (node (lf 101716973740197) (lf 819749696624312364) (lf 101716973740197) (lf 101716973740197)) (node (lf 103366625961301253300994070) (lf 138000521658388) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085498367919390896) (lf 8560226106682844512324) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013707411) (lf 107214061436974) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 1135002771931168814) (lf 1564843) (lf 1564843)) (node (lf 1126021967398977738) (lf 1130537660042870852) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 9372063017957968232630)) (node (node (lf 11611185285) (lf 131948912214083) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 100062001266742) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 114358336749576) (lf 15906676933) (lf 15906676933)) (lf 3318163)) (node (node (lf 11068532865973856010252) (lf 918834384642424848) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854109071898132676) (lf 9372081008709192351820) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 7674674279463350894614) (lf 62129722466349) (lf 62129722466349)) (lf 3293511))) (node (node (node (lf 11208417415) (lf 109964249595920) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508503) (lf 1144008871808499756) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 1130522263792844822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727597867061) (lf 9003056057440805912656) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 1116991674574110772) (lf 5838921751) (lf 5838921751)) (node (lf 1564855) (lf 9372080992216517935150) (lf 1564855) (lf 1564855)) (node (lf 778327) (lf 1130533263338471512) (lf 778327) (lf 778327)) (lf 113643491687329514818043960)) (node (node (lf 15503581351) (lf 131954482479200) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745161) (lf 9372026953419035902006) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 9002983962463372509196) (lf 6912794663) (lf 6912794663)) (lf 3522833)) (node (node (lf 11142112669538808283150) (lf 112155823800336) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13624729743) (lf 1080981565830070358) (lf 13624729743) (lf 13624729743)) (node (lf 132507057627309) (lf 101166210285606) (lf 132507057627309) (lf 132507057627309)) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 1450159) (lf 138546787385360) (lf 1450159) (lf 1450159)) (node (lf 62128917192721) (lf 1130484879457419272) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058031) (lf 13960085584) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11610988683) (lf 139651063988240) (lf 11610988683) (lf 11610988683)) (node (lf 9076653869361651925142) (lf 8855247898978539700270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 138001058758712) (lf 66526963769417) (lf 66526963769417)) (lf 69827109511283)) (node (node (lf 1261056275651919880) (lf 1135007172595253302) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 46734412161093) (lf 1135006070466052148) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 792711608869699592) (lf 1876163) (lf 1876163)) (lf 1007731)) (node (node (lf 15637880997) (lf 819749693805658128) (lf 15637880997) (lf 15637880997)) (node (lf 7969930299079227113608) (lf 9298122893429356281928) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 101164599672846) (lf 136905372803303) (lf 136905372803303)) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 9297942734051098345516) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1130504670935449612) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662138960) (lf 8781587028970692018232) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11745222791) (lf 878300895061114926) (lf 11745222791) (lf 11745222791)) (node (lf 16711622837) (lf 9371846805035894243374) (lf 16711622837) (lf 16711622837)) (node (lf 680011) (lf 1130533261190987832) (lf 680011) (lf 680011)) (lf 136905775440087)) (node (node (lf 417827) (lf 963882483530252364) (lf 417827) (lf 417827)) (node (lf 12027736550504451858498) (lf 7527172402059630149686) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258149) (lf 11812274184) (lf 7047258149) (lf 7047258149)) (lf 2089087)) (node (node (lf 15772000427) (lf 1080959575597105168) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 9150548943038434689100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960523) (lf 114359142055956) (lf 7449960523) (lf 7449960523)) (lf 3473723))) (node (node (node (lf 2617368583) (lf 3441023) (lf 2617368583) (lf 2617368583)) (node (lf 101716973625493) (lf 9371765739143089799212) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1130522263658627092) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896979) (lf 127556503011396) (lf 7986896979) (lf 7986896979))) (node (node (lf 945853788350218387) (lf 1116999921649516590) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056363) (lf 9150548926545760272430) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1130522267014070342) (lf 8389402717) (lf 8389402717)) (lf 2039929)) (node (node (lf 99517413499013) (lf 138546787287107) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 1144014369366638646) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 792711609138135052) (lf 15369543845) (lf 15369543845)) (lf 3482023)) (node (node (lf 97318390243469) (lf 1080963973643681808) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 1135024762163740756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 114359276273686) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3293515))) (node (node (node (lf 1122313) (lf 13086916624) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 9298122878036193493036) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 1130537656955863062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329169461) (lf 127557845188696) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100065692762246) (lf 900827140072210486) (lf 100065692762246) (lf 100065692762246)) (node (lf 17114325175) (lf 8855256909476329340980) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 16846094424) (lf 2089183) (lf 2089183)) (lf 136905775554745)) (node (node (lf 100617059360903) (lf 138549404860512) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 918844280784126024) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 792714907807285262) (lf 15638257831) (lf 15638257831)) (lf 3359007)) (node (node (lf 97318524510351) (lf 1117004865827602448) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040845455) (lf 9150666042126304673878) (lf 16040845455) (lf 16040845455)) (node (lf 139104127393965) (lf 936849889374634040) (lf 139104127393965) (lf 139104127393965)) (lf 3539291)))) (node (node (node (node (lf 1335435) (lf 3211631) (lf 1335435) (lf 1335435)) (node (lf 16174686381) (lf 1144046255204073488) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579145) (lf 1130504670667014152) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718443) (lf 1108004267401068632) (lf 17114718443) (lf 17114718443))) (node (node (lf 13758472325) (lf 819749701120606252) (lf 13758472325) (lf 13758472325)) (node (lf 1515577) (lf 7379517380278345973806) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 138003206242392) (lf 136903762043081) (lf 136903762043081)) (lf 69827109511255)) (node (node (lf 1220749) (lf 1144021519950659638) (lf 1220749) (lf 1220749)) (node (lf 46734412128261) (lf 9150548929844295155764) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 6124994647185017716744) (lf 1892547) (lf 1892547)) (lf 2056435)) (node (node (lf 15637815433) (lf 963864884028997648) (lf 15637815433) (lf 15637815433)) (node (lf 1663051) (lf 1144024264971386952) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 127552879132686) (lf 16712016103) (lf 16712016103)) (lf 3457327))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864357) (lf 7896017206044386557996) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 666610818430959630) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107185) (lf 127555697705016) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44531361898505) (lf 918829986595848227) (lf 44531361898505) (lf 44531361898505)) (node (lf 499763) (lf 8855355985369596788782) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 16845832248) (lf 1810635) (lf 1810635)) (lf 140204310421687)) (node (node (lf 1466531) (lf 1080976073842098252) (lf 1466531) (lf 1466531)) (node (lf 14430052551) (lf 9298059833138968330294) (lf 14430052551) (lf 14430052551)) (node (lf 7852564549) (lf 7674728314962298044424) (lf 7852564549) (lf 7852564549)) (lf 115457101795695841518534718)) (node (node (lf 8633859947400709554314) (lf 900818886352863248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939107644646129676) (lf 1117004865827766348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943819) (lf 7305658333195195957270) (lf 16040943819) (lf 16040943819)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 94568939094032) (lf 4765048839) (lf 4765048839)) (node (lf 1098979476296319140) (lf 918828887621337132) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 1130538756333289492) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 114362497499206) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925139) (lf 1144009973803499566) (lf 12147925139) (lf 12147925139)) (node (lf 8389107757) (lf 1116988373153349678) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1130537660177088582) (lf 16980353229) (lf 16980353229)) (lf 66528440295481)) (node (node (lf 1368103) (lf 117654187327555) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 9298122883533751631926) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 972874285931233292) (lf 7986815079) (lf 7986815079)) (lf 3211529)) (node (node (lf 792728653582860428) (lf 918844280247222288) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027415695) (lf 138546787385428) (lf 14027415695) (lf 14027415695)) (node (lf 139104127639757) (lf 1098975077108449316) (lf 139104127639757) (lf 139104127639757)) (lf 3457357))) (node (node (node (lf 13490004101) (lf 6442999824) (lf 13490004101) (lf 13490004101)) (node (lf 93696104703966975552176150) (lf 1135001672419639340) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426882133) (lf 16845668388) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104664576181) (lf 134156257230956) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117659959222406) (lf 963870381587218467) (lf 117659959222406) (lf 117659959222406)) (node (lf 1515697) (lf 7896107282434980642868) (lf 1515697) (lf 1515697)) (node (lf 12986944728738600517712) (lf 1130534364192292972) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 136905641238745)) (node (node (lf 12416508069) (lf 139648916504672) (lf 12416508069) (lf 12416508069)) (node (lf 119310502125705) (lf 9150503904843137646664) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 792724803412082702) (lf 16577781959) (lf 16577781959)) (lf 3490079)) (node (node (lf 131403384971431) (lf 6443139088) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978771065159822) (lf 9372062999808240975958) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298240007368015970476) (lf 1098979475960266808) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3440993))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781442908838841073806) (lf 117654187327504) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388905489) (lf 1135043453861691488) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574823) (lf 13154779204) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11476787339) (lf 136352529055760) (lf 11476787339) (lf 11476787339)) (node (lf 100617327796375) (lf 9372080991117006307372) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 1130517866820010022) (lf 5973401673) (lf 5973401673)) (lf 1135043461982863588)) (node (node (lf 5972877321) (lf 1080963973643681827) (lf 5972877321) (lf 5972877321)) (node (lf 614467) (lf 8855355988668131672116) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1130538762373087342) (lf 843877) (lf 843877)) (lf 1121531563521933496)) (node (node (lf 15637815463) (lf 1144046259834699888) (lf 15637815463) (lf 15637815463)) (node (lf 128107668906181) (lf 1080973869248577608) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 1098975075632054286) (lf 66528037642313) (lf 66528037642313)) (lf 3326245))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 12282405043) (lf 6715398563727063498796) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1130531058946473992) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 15973351534) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1140973579) (lf 107213927219244) (lf 1140973579) (lf 1140973579)) (node (lf 12416639157) (lf 8855256906177794457646) (lf 12416639157) (lf 12416639157)) (node (lf 16644776136) (lf 138005219508342) (lf 16644776136) (lf 16644776136)) (lf 69826975031351)) (node (node (lf 157236471185422) (lf 1080973874818842696) (lf 157236471185422) (lf 157236471185422)) (node (lf 112713432342661) (lf 1144013269855109172) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 7305658325498614562824) (lf 1990851) (lf 1990851)) (lf 14020088513050675216444)) (node (node (lf 1044936279761125512) (lf 1144008871808172048) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1925323) (lf 112156629172300) (lf 1925323) (lf 1925323)) (node (lf 15638241481) (lf 828759098391986196) (lf 15638241481) (lf 15638241481)) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 93091568007182266614972436) (lf 7527091331768779194412) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106488855) (lf 16845488142) (lf 48934106488855) (lf 48934106488855)) (node (lf 132506789224625) (lf 7674737355146901635140) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1225023080250851336) (lf 963877534318641198) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 417835) (lf 95663954755630) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1130531062973005892) (lf 1728715) (lf 1728715)) (lf 135805189939383)) (node (node (lf 10773348927598900822020) (lf 117660831105108) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023044231) (lf 9150503894947532996662) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 108860778528776) (lf 15638241477) (lf 15638241477)) (lf 1148555359906676926)) (node (node (lf 11068532865973856059428) (lf 1116991671687872528) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306960662733) (lf 9372026965513663807564) (lf 130306960662733) (lf 130306960662733)) (node (lf 59930564993069) (lf 1107982275423682582) (lf 59930564993069) (lf 59930564993069)) (lf 3342661))) (node (node (node (lf 10134610055) (lf 107214463729680) (lf 10134610055) (lf 10134610055)) (node (lf 31339772796967) (lf 1080958476085788716) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068487) (lf 1130511268676403222) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329415253) (lf 9002983999846767853648) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 188423) (lf 98962489499700) (lf 188423) (lf 188423)) (node (lf 516143) (lf 9372026949020989390894) (lf 516143) (lf 516143)) (node (lf 8523620447) (lf 1130537660848177232) (lf 8523620447) (lf 8523620447)) (lf 66527500640313)) (node (node (lf 88859811120685952352403462) (lf 1144031961552699459) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 1144014369366736950) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 8707800028486463782924) (lf 7449927719) (lf 7449927719)) (lf 3408145)) (node (node (lf 1433647) (lf 1117002666804314128) (lf 1433647) (lf 1433647)) (node (lf 14966988943) (lf 1135043453861691476) (lf 14966988943) (lf 14966988943)) (node (lf 132507057823917) (lf 1098975077242667046) (lf 132507057823917) (lf 132507057823917)) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1335429) (lf 1335429)) (node (lf 11879702701) (lf 1144031961552699408) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192777) (lf 9372063014101892137072) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 972891880533196880) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 24740152582155) (lf 138551552344080) (lf 24740152582155) (lf 24740152582155)) (node (lf 135801968320663) (lf 810743596075876398) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 1130537658029604902) (lf 6510288981) (lf 6510288981)) (lf 1135041812513980596)) (node (node (lf 5973155861) (lf 1116992774085738550) (lf 5973155861) (lf 5973155861)) (node (lf 1663171) (lf 98962489638964) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 16846340214) (lf 1892581) (lf 1892581)) (lf 1121530463204868280)) (node (node (lf 11879620745) (lf 1144052856904466556) (lf 11879620745) (lf 11879620745)) (node (lf 119311039013001) (lf 963880277863219272) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757368004680) (lf 8707691943194918322190) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3211639) (lf 2483200005) (lf 2483200005)) (node (lf 16308953267) (lf 783720899605282860) (lf 16308953267) (lf 16308953267)) (node (lf 51133264076869) (lf 1130538755527983112) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129722695761) (lf 108863999754296) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154239499) (lf 1144021519279570988) (lf 3154239499) (lf 3154239499)) (node (lf 16711622839) (lf 900815588623450158) (lf 16711622839) (lf 16711622839)) (node (lf 778323) (lf 1130517868027969592) (lf 778323) (lf 778323)) (lf 140204444672231)) (node (node (lf 303139) (lf 1144024269602144328) (lf 303139) (lf 303139)) (node (lf 1026930679425286276) (lf 9298276004821570879540) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 972874285662797832) (lf 7315726437) (lf 7315726437)) (lf 139105000128732)) (node (node (lf 3154485291) (lf 95663149137936) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710789) (lf 1144026463994544204) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712016073) (lf 7674674278363839266836) (lf 16712016073) (lf 16712016073)) (lf 3506487))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 134702591025331) (lf 8855256905078282829868) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 1130504671472320532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367650955440) (lf 8707800059272789360708) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161191059) (lf 1080959579020197934) (lf 14161191059) (lf 14161191059)) (node (lf 2056383) (lf 1144009971320127534) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 1130538759554515012) (lf 1810525) (lf 1810525)) (lf 9150697582724241866934)) (node (node (lf 15369347237) (lf 131954482479188) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 1080963973643927606) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 118756383326216) (lf 15906676901) (lf 15906676901)) (lf 3350935)) (node (node (lf 130304007577771) (lf 100061195714576) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 117654187327572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792429613) (lf 8560117995003019984918) (lf 68726792429613) (lf 68726792429613)) (lf 3342663))) (node (node (node (lf 13355901063) (lf 112155286593552) (lf 13355901063) (lf 13355901063)) (node (lf 30239992635415) (lf 963864884700430380) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 1130531059885998102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528305913909) (lf 127557308317776) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5838921751) (lf 1116999922052169780) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 7527091336166825705524) (lf 1564847) (lf 1564847)) (node (lf 1040479) (lf 1130534362850115672) (lf 1040479) (lf 1040479)) (lf 13872496542763149099064)) (node (node (lf 12282290311) (lf 136350381572192) (lf 12282290311) (lf 12282290311)) (node (lf 99135164195684672269221896) (lf 9298276005921082507318) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 118756651761676) (lf 16040927463) (lf 16040927463)) (lf 3375385)) (node (node (lf 11142328850567594852390) (lf 963882476215304208) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040681615) (lf 1117010363385905238) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590605) (lf 114360350015526) (lf 139104127590605) (lf 139104127590605)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 16174686383) (lf 139646433230864) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 1130485978969063432) (lf 14027432137) (lf 14027432137)) (node (lf 17114734831) (lf 1044953872617767000) (lf 17114734831) (lf 17114734831))) (node (node (lf 13758472331) (lf 783720896249823267) (lf 13758472331) (lf 13758472331)) (node (lf 9076626847213796245654) (lf 9150395804158429397038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 138001864065092) (lf 6510288969) (lf 6510288969)) (lf 66528440377431)) (node (node (lf 1261056277933637652) (lf 1135007169977540662) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 55530505183301) (lf 1144013269855010868) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876131) (lf 792714907404632072) (lf 1876131) (lf 1876131)) (lf 1007723)) (node (node (lf 15637717129) (lf 900814488306286608) (lf 15637717129) (lf 15637717129)) (node (lf 8560226109437932765320) (lf 1080973869248675912) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 7969930266636251168782) (lf 132506789404873) (lf 132506789404873)) (lf 3506477))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 31339638579237) (lf 9371729710346070769708) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 1130512367516958732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792527921232) (lf 9002947957855609290808) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 95667109314694) (lf 819750800632234030) (lf 95667109314694) (lf 95667109314694)) (node (lf 16711622837) (lf 918829987132964910) (lf 16711622837) (lf 16711622837)) (node (lf 12765696389844770111562) (lf 1130534360702631992) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 136905775440055)) (node (node (lf 1351843) (lf 112161125564492) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 7896107283534492270646) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852630117) (lf 7674674271766769500168) (lf 7852630117) (lf 7852630117)) (lf 14093884496544902529086)) (node (node (lf 11745452171) (lf 1116988373152940048) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 9298122895628379537484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 118757188632596) (lf 16040960235) (lf 16040960235)) (lf 3506491))) (node (node (node (lf 4764852231) (lf 3473791) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025301) (lf 7527172396562072010796) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881991) (lf 1130533258775068692) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 129755526299716) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 1135002774548742190) (lf 1220629) (lf 1220629)) (node (lf 137451705614506) (lf 9298122879135705120814) (lf 137451705614506) (lf 137451705614506)) (node (lf 6241820749) (lf 1130531063107223622) (lf 6241820749) (lf 6241820749)) (lf 66528440393833)) (node (node (lf 125906229502117) (lf 138551552344148) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 963870382258569270) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041038983332) (lf 82472767504396) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3514795)) (node (node (lf 130304007577765) (lf 1116992771199516688) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 1144031961552699476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091627) (lf 118757322850326) (lf 139104396091627) (lf 139104396091627)) (lf 3342667))) (node (node (node (lf 4899086345) (lf 117653516083216) (lf 4899086345) (lf 4899086345)) (node (lf 93694038668630720082395158) (lf 9371909854331165917228) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 1130538756467507222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434528969722038816768052) (lf 9003074076237361938520) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 117657878806662) (lf 918834384642424867) (lf 117657878806662) (lf 117657878806662)) (node (lf 17114325167) (lf 9150404814656219037748) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018385) (lf 1130533264412213352) (lf 53332690018385) (lf 53332690018385)) (lf 136905775456473)) (node (node (lf 127005875364007) (lf 138546787385411) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013063) (lf 7896125307828606435400) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577847527) (lf 792716007318929422) (lf 16577847527) (lf 16577847527)) (lf 3408159)) (node (node (lf 131403519221927) (lf 1135019264605519888) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065159878) (lf 9298239994716249522262) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9298240007368016167116) (lf 972878686393663544) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 16174686381) (lf 1135043453861691408) (lf 16174686381) (lf 16174686381)) (node (lf 131955422757064) (lf 1130511267736879112) (lf 131955422757064) (lf 131955422757064)) (node (lf 16040943791) (lf 14496956504) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835717) (lf 900827139401121836) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825655861) (lf 7527091332868290822190) (lf 3825655861) (lf 3825655861)) (node (lf 14564376776) (lf 138004279984232) (lf 14564376776) (lf 14564376776)) (lf 69827109511223)) (node (node (lf 1810581) (lf 918844288233209928) (lf 1810581) (lf 1810581)) (node (lf 97926681115943860034904130) (lf 9298122882434240004148) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 792716006916276232) (lf 1892515) (lf 1892515)) (lf 2056427)) (node (node (lf 15637880969) (lf 94564442800144) (lf 15637880969) (lf 15637880969)) (node (lf 12175328511995280900106) (lf 9150666034429723279432) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15638257865) (lf 129751902421006) (lf 15638257865) (lf 15638257865)) (lf 3506479))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 810742497369554988) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 138000521609230) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 129754720993336) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361882121) (lf 918841538044854318) (lf 44531361882121) (lf 44531361882121)) (node (lf 499755) (lf 9150503890549486485550) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 891820486613844036) (lf 2056413) (lf 2056413)) (lf 135805995245751)) (node (node (lf 1351717) (lf 1117004870861127756) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 9371846809433940754486) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 8560172030501967134728) (lf 7852564517) (lf 7852564517)) (lf 140204310388959)) (node (node (lf 1417261) (lf 98961684070416) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 1135019264605683788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 828759098526203926) (lf 16040943787) (lf 16040943787)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 107213926793232) (lf 9597689991) (lf 9597689991)) (node (lf 1098979476296319124) (lf 918828888426643500) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415255) (lf 16845537300) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880243) (lf 118760544075846) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925125) (lf 1144021519413788718) (lf 12147925125) (lf 12147925125)) (node (lf 1564735) (lf 1135002771931267118) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 1130538759688732742) (lf 1810637) (lf 1810637)) (lf 66528440164409)) (node (node (lf 30239724199943) (lf 1080981571400237142) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874309) (lf 9371909859828724056118) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 1062946278478807052) (lf 7047274567) (lf 7047274567)) (lf 3293449)) (node (node (lf 1062946280693907620) (lf 109956800512016) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966988999) (lf 139646433230932) (lf 14966988999) (lf 14966988999)) (node (lf 139104127639725) (lf 101166076067876) (lf 139104127639725) (lf 139104127639725)) (lf 3277139))) (node (node (node (lf 109960357789828) (lf 13087014928) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730989123407757334) (lf 1144008871808598060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 138000521805862) (lf 5973401685) (lf 5973401685)) (node (lf 139104933028069) (lf 135255768875116) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1543675913) (lf 963877534855512118) (lf 1543675913) (lf 1543675913)) (node (lf 12752191664) (lf 900818887963639860) (lf 12752191664) (lf 12752191664)) (node (lf 1585320401457348696) (lf 1130537662727225452) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 136905641238713)) (node (node (lf 11208532105) (lf 139646433230915) (lf 11208532105) (lf 11208532105)) (node (lf 128106595147913) (lf 9298077857433082495048) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 6789149494732342476814) (lf 16577781927) (lf 16577781927)) (lf 3522847)) (node (node (lf 131403384971407) (lf 131948912214032) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978771065127054) (lf 9372081014206750490710) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9298226494919463764140) (lf 1107986675215024184) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715651726) (lf 1080981565829988368) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 1144050653250650208) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 1044943977013116998) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13624270987) (lf 138546786885648) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418983) (lf 6715425586424339398702) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901719) (lf 1130522264866586662) (lf 8120901719) (lf 8120901719)) (lf 9298276040563618513076)) (node (node (lf 5973155863) (lf 1080963977066709046) (lf 5973155863) (lf 5973155863)) (node (lf 680003) (lf 9150503893848021368884) (lf 680003) (lf 680003)) (node (lf 942181) (lf 16846274670) (lf 942181) (lf 942181)) (lf 1121531563521802424)) (node (node (lf 12416508041) (lf 1135043458626453624) (lf 12416508041) (lf 12416508041)) (node (lf 119310502109321) (lf 1117002666804412488) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820872) (lf 1107982274886811662) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 7527055302971760164908) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1130533257969762312) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 16376004724) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 1080971124496269356) (lf 1140973575) (lf 1140973575)) (node (lf 12416639157) (lf 9150404811357684154414) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 2056368) (lf 778333) (lf 778333)) (lf 113038991888536552793096246)) (node (node (lf 157236471513110) (lf 1117002671837872200) (lf 157236471513110) (lf 157236471513110)) (node (lf 1026932878649893058) (lf 9150666023434607001652) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990819) (lf 882802293115224072) (lf 1990819) (lf 1990819)) (lf 14020088513050138345532)) (node (node (lf 1044936280432230536) (lf 810743593928343568) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1663115) (lf 1080976068271833164) (lf 1663115) (lf 1663115)) (node (lf 136905372803273) (lf 936845489449074708) (lf 136905372803273) (lf 136905372803273)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 93091568025196665124454420) (lf 819749695819005996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254295) (lf 1130485979774369812) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367919587536) (lf 8560181070686570725444) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1225023080250834952) (lf 95668451147822) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11585104751533025017898) (lf 1080959575597416494) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056403) (lf 1130533261996294212) (lf 2056403) (lf 2056403)) (lf 9372063017957968363734)) (node (node (lf 88255274414894044026257412) (lf 6443139139) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 9298077847537477845046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 8560226073697495678984) (lf 15638241445) (lf 15638241445)) (lf 9408965512754617893054)) (node (node (lf 11068532857727317475340) (lf 1135006070465789968) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323533) (lf 9298276018015710412876) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930637) (lf 11812388886) (lf 68727060930637) (lf 68727060930637)) (lf 3162439))) (node (node (node (lf 11208351879) (lf 100066497314832) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 1116987273641623596) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 1130512368188047382) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727329415221) (lf 118761215164496) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 450583) (lf 107214464090164) (lf 450583) (lf 450583)) (node (lf 8523341871) (lf 9298276001523035996206) (lf 8523341871) (lf 8523341871)) (node (lf 794719) (lf 16846028880) (lf 794719) (lf 794719)) (lf 13872496543863466164312)) (node (node (lf 12282355879) (lf 1144031966183538774) (lf 12282355879) (lf 12282355879)) (node (lf 57730333810761) (lf 9150666024534118629430) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 8560262104693537964044) (lf 7986798663) (lf 7986798663)) (lf 3457297)) (node (node (lf 25841409253391) (lf 1135017065582231568) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730767) (lf 1144050653250650196) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091597) (lf 1107982276497424422) (lf 139104396091597) (lf 139104396091597)) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 11879702701) (lf 131948912312336) (lf 11879702701) (lf 11879702701)) (node (lf 53331750363153) (lf 9372081028500401651824) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194347) (lf 1062963873080770640) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740152582149) (lf 139648916504592) (lf 24740152582149) (lf 24740152582149)) (node (lf 7010591510958326464662) (lf 7896017207143898185774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 1130538757541249062) (lf 5973385289) (lf 5973385289)) (lf 1135043461982748852)) (node (node (lf 5973155849) (lf 1116992771199623222) (lf 5973155849) (lf 5973155849)) (node (lf 1728707) (lf 1080962874132299828) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 792710509358055432) (lf 1925349) (lf 1925349)) (lf 1024123)) (node (node (lf 15637815461) (lf 783720896249823248) (lf 15637815461) (lf 15637815461)) (node (lf 128107668906121) (lf 8855401035659521736776) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282196226605860044872) (lf 8781478919489890746382) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3375405))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 16308920467) (lf 8855220876281263800364) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 16845438984) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657386792662171752) (lf 7969930289725995352120) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9961448974183116652550) (lf 810743593928343587) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16711622839) (lf 900815589428756526) (lf 16711622839) (lf 16711622839)) (node (lf 778315) (lf 1130522266074546232) (lf 778315) (lf 778315)) (lf 140204444672215)) (node (node (lf 319523) (lf 112155823800387) (lf 319523) (lf 319523)) (node (lf 1026932878448541828) (lf 9372062981116543303732) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852597349) (lf 1044931879700856840) (lf 7852597349) (lf 7852597349)) (lf 139105000063196)) (node (node (lf 11745468587) (lf 963865983540641808) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 963882476886474828) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063176) (lf 101165002326036) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 99517816152213) (lf 9150404810258172526636) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1130511268542185492) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085497268139327664) (lf 114362363281476) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013723795) (lf 1080959575597277230) (lf 12013723795) (lf 12013723795)) (node (lf 1466539) (lf 963865984212058158) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 16845930564) (lf 6510321749) (lf 6510321749)) (lf 9372063017957162926262)) (node (node (lf 15369412773) (lf 136347495596099) (lf 15369412773) (lf 15369412773)) (node (lf 57729259987013) (lf 1116992771199762486) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 127552476479496) (lf 16443547845) (lf 16443547845)) (lf 3416479)) (node (node (lf 130303739125925) (lf 963870381587218448) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 1080981565829988436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 101165136543766) (lf 68726792233005) (lf 68726792233005)) (lf 3457353))) (node (node (node (lf 13356032135) (lf 112163272884240) (lf 13356032135) (lf 13356032135)) (node (lf 65424633258023) (lf 8855401020266358947884) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 1130533258909286422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329300565) (lf 129756331606096) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 118209782145171) (lf 1135014320561684532) (lf 118209782145171) (lf 118209782145171)) (node (lf 2089151) (lf 7896026217641687826484) (lf 2089151) (lf 2089151)) (node (lf 1827031) (lf 1130537661385048152) (lf 1827031) (lf 1827031)) (lf 136905775554793)) (node (node (lf 15503646887) (lf 136347495694403) (lf 15503646887) (lf 15503646887)) (node (lf 119310502125765) (lf 9372062982216054931510) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 9003056020057410568204) (lf 16577798375) (lf 16577798375)) (lf 3424537)) (node (node (lf 11142328850567594852366) (lf 112156629106704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14966907023) (lf 1135024762163822678) (lf 14966907023) (lf 14966907023)) (node (lf 139104127590573) (lf 129753513033766) (lf 139104127590573) (lf 139104127590573)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 1597575) (lf 1597575)) (node (lf 16174686383) (lf 1117024657037197328) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 1130494775062216712) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735727) (lf 1071975470382039128) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552835723) (lf 783720904101576748) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653869361651826838) (lf 9297969756748374245422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 138001998282822) (lf 8120967257) (lf 8120967257)) (lf 66528440377399)) (node (node (lf 1261056277933637640) (lf 1135014320695902262) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 42336097181701) (lf 963869282746941492) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925351) (lf 7674512142180183867400) (lf 1925351) (lf 1925351)) (lf 2072827)) (node (node (lf 12416589961) (lf 918828887084204048) (lf 12416589961) (lf 12416589961)) (node (lf 8560262138234951729288) (lf 1117002666804510792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145191) (lf 114358739402766) (lf 16175145191) (lf 16175145191)) (lf 3359023))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 64324987412517) (lf 7527082324569524437036) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 1130537656284774412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 114361557975096) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9346855575561) (lf 878301994572759086) (lf 9346855575561) (lf 9346855575561)) (node (lf 2039993) (lf 7896125293534955274286) (lf 2039993) (lf 2039993)) (node (lf 1827037) (lf 1130537659237564472) (lf 1827037) (lf 1827037)) (lf 136905775308983)) (node (node (lf 1368227) (lf 112156629106755) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 900819987475267638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 101164197019656) (lf 7315693637) (lf 7315693637)) (lf 14093884496544902398014)) (node (node (lf 15772016811) (lf 1135002771930857488) (lf 15772016811) (lf 15772016811)) (node (lf 100344827885064449117683724) (lf 9371909871923351961676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 134150351650836) (lf 15906726091) (lf 15906726091)) (lf 3522875))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (node (lf 134702322458773) (lf 900814489111822380) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 1130534358286712852) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662547) (lf 8560226107782356140102) (lf 16443662547) (lf 16443662547))) (node (node (lf 3556941843) (lf 1135002771931029550) (lf 3556941843) (lf 3556941843)) (node (lf 4094074925) (lf 9371909855430677545006) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1130533262130511942) (lf 8389369941) (lf 8389369941)) (lf 66528440393785)) (node (node (lf 125906229436549) (lf 139646433132611) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 8855401025763917086774) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 828759097855115276) (lf 1892455) (lf 1892455)) (lf 3383707)) (node (node (lf 130304007577741) (lf 1135007169977434128) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027415751) (lf 131948912312404) (lf 14027415751) (lf 14027415751)) (node (lf 132507057873101) (lf 134150485868566) (lf 132507057873101) (lf 132507057873101)) (lf 3375437))) (node (node (node (lf 9740205138888510980100) (lf 117660831105040) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93696104730989123407855654) (lf 1080958476085887020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 16845553686) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 129756868477016) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117659959222418) (lf 100066497560630) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564857) (lf 9371765743541136310324) (lf 1564857) (lf 1564857)) (node (lf 53332555800657) (lf 1130538761970434152) (lf 53332555800657) (lf 53332555800657)) (lf 136905775456441)) (node (node (lf 8486322024707295297670) (lf 138551552344160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 918844281589432392) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 6789077437138304417806) (lf 16040911047) (lf 16040911047)) (lf 3440927)) (node (node (lf 131403519221903) (lf 1144026463994478608) (lf 131403519221903) (lf 131403519221903)) (node (lf 999913480043151502) (lf 9372026971011221946454) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9298240007368016167084) (lf 1044936280431722552) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 1974449) (lf 1144050653250650128) (lf 1974449) (lf 1974449)) (node (lf 1728595) (lf 1130512367248523272) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 1108013063494090856) (lf 17114718439) (lf 17114718439))) (node (node (lf 13758734477) (lf 918841537910636588) (lf 13758734477) (lf 13758734477)) (node (lf 66524279136309) (lf 819750795330633774) (lf 66524279136309) (lf 66524279136309)) (node (lf 16644776150) (lf 138004548419692) (lf 16644776150) (lf 16644776150)) (lf 66528440148023)) (node (node (lf 1810573) (lf 109956800512067) (lf 1810573) (lf 1810573)) (node (lf 97926681079912863791333380) (lf 1080962874132398132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 7305586267904576503816) (lf 1990891) (lf 1990891)) (lf 2072701)) (node (node (lf 828759099600830600) (lf 1080958476085461008) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679563) (lf 9372026963314640552008) (lf 1679563) (lf 1679563)) (node (lf 136905372803301) (lf 134149948997646) (lf 136905372803301) (lf 136905372803301)) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 8855247897879028072492) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 828740405016592398) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507191877809) (lf 130854232637496) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1224988445433233416) (lf 95663149137955) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516147) (lf 9298077843139431333934) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 1130512371275055172) (lf 1827027) (lf 1827027)) (lf 140204310323415)) (node (node (lf 29140078338053) (lf 1135019269370642508) (lf 29140078338053) (lf 29140078338053)) (node (lf 127008023060679) (lf 918834385179476022) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 107761266884616) (lf 6778560549) (lf 6778560549)) (lf 1148555360443678942)) (node (node (lf 24741897609229) (lf 963869282075574288) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1144026463994642508) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 972874286602321942) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 95668450738192) (lf 10134560903) (lf 10134560903)) (node (lf 1098977826827436180) (lf 9150503889449974857772) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116164807) (lf 1130494776001740822) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 127556637229126) (lf 16309182643) (lf 16309182643))) (node (node (lf 98966046916740) (lf 819754099167117364) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228309039) (lf 1144009971320225838) (lf 4228309039) (lf 4228309039)) (node (lf 2072797) (lf 16845946950) (lf 2072797) (lf 2072797)) (lf 66528306077785)) (node (node (lf 56628540203047) (lf 1117010368419266646) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 1080963973644025910) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 11812306956) (lf 7047274535) (lf 7047274535)) (lf 3326217)) (node (node (lf 1062946280693907596) (lf 963880277192015888) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730823) (lf 1117024657037197396) (lf 16040730823) (lf 16040730823)) (node (lf 130307900154029) (lf 129753378816036) (lf 130307900154029) (lf 130307900154029)) (lf 3375445))) (node (node (node (lf 5033287691) (lf 131954482479120) (lf 5033287691) (lf 5033287691)) (node (lf 93696104730988573316399126) (lf 9298239971626505338924) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348809) (lf 1130504672680280102) (lf 53332287348809) (lf 53332287348809)) (lf 139104933028021)) (node (node (lf 3825393685) (lf 100066497658934) (lf 3825393685) (lf 3825393685)) (node (lf 1597507) (lf 9150485879449511854132) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 15838699628) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 136905641107641)) (node (node (lf 15637733541) (lf 139651063988320) (lf 15637733541) (lf 15637733541)) (node (lf 119311039013061) (lf 9371864833728054919240) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 828759097989333006) (lf 15503777959) (lf 15503777959)) (lf 3178789)) (node (node (lf 131403384938639) (lf 136347495596048) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770662473870) (lf 1117024657037197408) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298240007367613317292) (lf 12349472824) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490145))))) (node (node (node (node (node (lf 1138821) (lf 3260771) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715618958) (lf 1117010363385823248) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395921) (lf 1144052852273938528) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324271) (lf 1098987172541661254) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 909820592747806859) (lf 138549404860432) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135801968418967) (lf 7379508373079091216430) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287332425) (lf 1130533259983028262) (lf 53332287332425) (lf 53332287332425)) (lf 1135043461982863540)) (node (node (lf 3825377289) (lf 1080963973643788342) (lf 3825377289) (lf 3825377289)) (node (lf 1614019) (lf 9298077846437966217268) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1130538762775740532) (lf 876647) (lf 876647)) (lf 9187586568371679461560)) (node (node (lf 15637880999) (lf 1144050657881211000) (lf 15637880999) (lf 15637880999)) (node (lf 128106595131529) (lf 1135017065582329928) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196226605860044900) (lf 11812323342) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 16308936883) (lf 783720898799976492) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 1130534357481406472) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946281) (lf 16510222454) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 25839664226311) (lf 1116999921515298860) (lf 25839664226311) (lf 25839664226311)) (node (lf 136901614297269) (lf 9297978763947629002798) (lf 136901614297269) (lf 136901614297269)) (node (lf 761939) (lf 1130511270958104632) (lf 761939) (lf 761939)) (lf 136905775538391)) (node (node (lf 157236471513102) (lf 1135017070347386952) (lf 157236471513102) (lf 157236471513102)) (node (lf 918844288368394372) (lf 9298239976024551850036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8929278100447367282850) (lf 891809492369981448) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 114852565098911132447113276)) (node (node (lf 1044936280432214152) (lf 819750793317302288) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15772246155) (lf 1117004865827668044) (lf 15772246155) (lf 15772246155)) (node (lf 16712081641) (lf 972874286468104212) (lf 16712081641) (lf 16712081641)) (lf 3408183))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593222676) (lf 7896026213243641315372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1130494775867523092) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919587504) (lf 108864805060676) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10134659219) (lf 95663954616366) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 1116988373153251374) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 1130534361507938372) (lf 2056395) (lf 2056395)) (lf 9372063017957968363702)) (node (node (lf 12148121765) (lf 13087014996) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 9371864823832450269238) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 8707800026287440527368) (lf 16443613413) (lf 16443613413)) (lf 3293443)) (node (node (lf 11068532865973856059404) (lf 1144013269854748688) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 9372062994310682837068) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 7305739397988488773654) (lf 68727060930605) (lf 68727060930605)) (lf 3211591))) (node (node (node (lf 13355835527) (lf 107214597963792) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 1135001672419541036) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 1130517865746268182) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867093) (lf 8707908152260916215888) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 712727) (lf 1080971125033140276) (lf 712727) (lf 712727)) (node (lf 1040447) (lf 9372062977818008420398) (lf 1040447) (lf 1040447)) (node (lf 8523604055) (lf 1130531064315183192) (lf 8523604055) (lf 8523604055)) (lf 13872496543863466033208)) (node (node (lf 11745419399) (lf 131952334995552) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874249) (lf 9298239977124063477814) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 8707836057283482812428) (lf 7986798631) (lf 7986798631)) (lf 3490065)) (node (node (lf 61026049777679) (lf 1144024264971190288) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 1144052852273938516) (lf 16040681671) (lf 16040681671)) (node (lf 139104396091565) (lf 11812519974) (lf 139104396091565) (lf 139104396091565)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 132503030849709) (lf 136347495694352) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843385361) (lf 9372081032898448162936) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194343) (lf 1098992670099800144) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217707533) (lf 139646432993296) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653869361651925158) (lf 810743596881182766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 16845684774) (lf 8120901717) (lf 8120901717)) (lf 2023543)) (node (node (lf 1261038683465875464) (lf 1116999922186387510) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1613893) (lf 1116991671688134708) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 5534662808028219293704) (lf 1990885) (lf 1990885)) (lf 1040507)) (node (node (lf 12416491657) (lf 810742494416699408) (lf 12416491657) (lf 12416491657)) (node (lf 8560262142083443769540) (lf 9150548940839411433544) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282196226605860028488) (lf 9076626824669780443150) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3342711) (lf 4630814725) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 9150368781461153497132) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 1130485979237498892) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662171728) (lf 8560226100085774745656) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11745222795) (lf 810743601377476654) (lf 11745222795) (lf 11745222795)) (node (lf 1515701) (lf 9298059828740921819182) (lf 1515701) (lf 1515701)) (node (lf 1007711) (lf 1130531062167699512) (lf 1007711) (lf 1007711)) (lf 140204444672183)) (node (node (lf 352291) (lf 112163272949836) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 9372080995515052818484) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1098975075229401096) (lf 7047258181) (lf 7047258181)) (lf 1139548161054703836)) (node (node (lf 11611234443) (lf 95663954444304) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 8855401037858544992332) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 107762072190996) (lf 7449976939) (lf 7449976939)) (lf 3391803))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (node (lf 134702322573461) (lf 9297978762848117375020) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415315) (lf 1130512368053829652) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913395) (lf 118760409858116) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 1080971124630487086) (lf 14161207443) (lf 14161207443)) (node (lf 2056371) (lf 8855401021365870575662) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 1130517868967493702) (lf 6510321741) (lf 6510321741)) (lf 9372058511608756486326)) (node (node (lf 15369281669) (lf 136352529055828) (lf 15369281669) (lf 15369281669)) (node (lf 40136939708425) (lf 1135007169977679926) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 129751499767816) (lf 16443547813) (lf 16443547813)) (lf 3449251)) (node (node (lf 130303739125901) (lf 100062001020944) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 1117010363385823316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630988) (lf 107762206408726) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3244363))) (node (node (node (lf 7305658333200028598407) (lf 5637693456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424633258007) (lf 9150548925446248644652) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076770979996205891734) (lf 1130534358420930582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329300533) (lf 134154378182736) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 118209782145159) (lf 1144021519816441908) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292335) (lf 819754094670823476) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 1130538760896692312) (lf 17114587351) (lf 17114587351)) (lf 136905775554777)) (node (node (lf 15503515783) (lf 136352529055840) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147973) (lf 9372080996614564446262) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 9003074034455920082956) (lf 15638257863) (lf 15638257863)) (lf 3490073)) (node (node (lf 11142328850567594819598) (lf 1080976068271767568) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040648847) (lf 1144031961552781398) (lf 16040648847) (lf 16040648847)) (node (lf 130307497500845) (lf 882806693846089784) (lf 130307497500845) (lf 130307497500845)) (lf 3440987)))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 1450157) (lf 1135039055815114768) (lf 1450157) (lf 1450157)) (node (lf 16174948553) (lf 138000521560072) (lf 16174948553) (lf 16174948553)) (node (lf 16175194287) (lf 1098997068146311256) (lf 16175194287) (lf 16175194287))) (node (node (lf 11610988677) (lf 878297596391964716) (lf 11610988677) (lf 11610988677)) (node (lf 9076653868811560468630) (lf 9371756733043346669614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 138002669371472) (lf 8120901705) (lf 8120901705)) (lf 69827109511271)) (node (node (lf 1261056277933621256) (lf 1144014371850010678) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 55531042086981) (lf 8855401024664405458996) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 81372987424776) (lf 1990887) (lf 1990887)) (lf 2089211)) (node (node (lf 15637881009) (lf 94563637493776) (lf 15637881009) (lf 15637881009)) (node (lf 8560262142083443769480) (lf 1135017065582428232) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 118756785979406) (lf 136904835915977) (lf 136904835915977)) (lf 3408175))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 31339638464533) (lf 810742496564248620) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 16845471756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 118759604551736) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44531361898509) (lf 900827139535339566) (lf 44531361898509) (lf 44531361898509)) (node (lf 516157) (lf 918829987938271278) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 1130538758749208632) (lf 1810643) (lf 1810643)) (lf 140204310421719)) (node (node (lf 1400995) (lf 112163273048140) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 8855337975369133785142) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693605) (lf 7305793433487435923464) (lf 7315693605) (lf 7315693605)) (lf 14093884496544365527102)) (node (node (lf 15771984011) (lf 1144009971319816208) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947084) (lf 1080976068271931468) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 792724803948953622) (lf 15906726059) (lf 15906726059)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (node (lf 828761849185206420) (lf 900814489917128748) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415303) (lf 1130537656821645332) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662515) (lf 8707800060372300988486) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704687637) (lf 1135014320159031342) (lf 5704687637) (lf 5704687637)) (node (lf 8389107765) (lf 1080959575597514798) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1130534361642156102) (lf 8389369933) (lf 8389369933)) (lf 66528440295513)) (node (node (lf 8412526040113556504708) (lf 139651063988308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 9150548930943806783542) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 936845488912203788) (lf 7449944167) (lf 7449944167)) (lf 3178761)) (node (node (lf 130303739076749) (lf 1144014369366392848) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730827) (lf 136347495694420) (lf 16040730827) (lf 16040730827)) (node (lf 132507057873069) (lf 135249997512726) (lf 132507057873069) (lf 132507057873069)) (lf 3391821))) (node (node (node (lf 13490004103) (lf 10939531280) (lf 13490004103) (lf 13490004103)) (node (lf 93696104730989123407855638) (lf 1116987273641721900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 138000521789476) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641320629) (lf 134154915053656) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 963870385950048390) (lf 100061195821110) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564849) (lf 7527172400960118521908) (lf 1564849) (lf 1564849)) (node (lf 12986944728738600517712) (lf 16846225512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 136905775325369)) (node (node (lf 11879637157) (lf 139646433230883) (lf 11879637157) (lf 11879637157)) (node (lf 128107668906183) (lf 8855355999663247949896) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 82472901722126) (lf 16040911015) (lf 16040911015)) (lf 3473695)) (node (node (lf 96218744414351) (lf 117653516222480) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071971074081079438) (lf 9298276023513268551766) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8855504637150434525356) (lf 1071957878195994680) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 1144052852273938448) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1130517864806744072) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 1071986465498316908) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891447050372) (lf 107213927120940) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8120639543) (lf 7896026214343152943150) (lf 8120639543) (lf 8120639543)) (node (lf 136354006221000) (lf 138004682637422) (lf 136354006221000) (lf 136354006221000)) (lf 69826975260759)) (node (node (lf 14765162636) (lf 109964249694280) (lf 14765162636) (lf 14765162636)) (node (lf 97926681115941660810297348) (lf 1116991671688233012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 7674521149379438624776) (lf 1925315) (lf 1925315)) (lf 14020088513050675347548)) (node (node (lf 1044936280432230564) (lf 1116987273641295888) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15772262603) (lf 9372081006510169096264) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 792716007721582612) (lf 16175145189) (lf 16175145189)) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337380) (lf 9297969755648862617644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1130517865209397262) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 134152767569976) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035389073414974177288) (lf 95663149309998) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 516139) (lf 9371864819434403758126) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 1130517868833275972) (lf 1827019) (lf 1827019)) (lf 140204310323383)) (node (node (lf 55528894341157) (lf 1144026468625399884) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909063) (lf 918834385984782390) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 7674737322161552801800) (lf 15906709733) (lf 15906709733)) (lf 1148555360443678910)) (node (node (lf 59926403915789) (lf 98962489376784) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 9150666036628746534988) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1071953478404653078) (lf 1941613) (lf 1941613)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 107214061027344) (lf 11208302727) (lf 11208302727)) (node (lf 1098979476296204436) (lf 9371864818334892130348) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 118211661586583) (lf 138000521674774) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 129755660517446) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 107214463991860) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 9150666020136072118318) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 1130531063778312272) (lf 1826911) (lf 1826911)) (lf 66528306077753)) (node (node (lf 10847144907794593103878) (lf 1135024762163740739) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 1116992771199860790) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 8707691942095406694412) (lf 7986864231) (lf 7986864231)) (lf 3326223)) (node (node (lf 1062944631225090188) (lf 109957605818384) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027382927) (lf 1135039055815114836) (lf 14027382927) (lf 14027382927)) (node (lf 139104396091621) (lf 828759099599945766) (lf 139104396091621) (lf 139104396091621)) (lf 3391829))) (node (node (node (lf 9597722763) (lf 136350381572112) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 9372026947921477763116) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 1130511269750145062) (lf 66526963769431) (lf 66526963769431)) (lf 136905641205941)) (node (node (lf 5972877333) (lf 100062001127478) (lf 5972877333) (lf 5972877333)) (node (lf 565315) (lf 918833285667848244) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 16846258284) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 136904835801273)) (node (node (lf 12416589991) (lf 1117024662070427760) (lf 12416589991) (lf 12416589991)) (node (lf 128107132035269) (lf 963880277192114248) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 936845489046421518) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195173)) (node (node (lf 7010555477762724118670) (lf 138546787287056) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 1135039055815114848) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 891820490170613828) (lf 1957999) (lf 1957999)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p29157 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14e42188672903f182c3c587b7103d3ee601b807a9f6f13c474c47ad909a1eb4162450f8a1e16b27dac6530d893ece29f85b30c6a17da7d8c2651f093ebe019807a9f273cdc32786a51f261e2a7d6c6b505253e7e02c8f9e9eff01647bf8f369f571ad42374fa9860e0caa7d3c4c3097e11a27d2c03100f53e8e13281609f43130c2344f9f9efa3ddc79b4f9d873a0fe279bc12d1e6d3d6632d86c686ef15bc18483771eb13d8618082711ec23e147bbcf770f913e6e22e84c89f3313b42644f7f9efe1e2a7cbc561066511c6238878a9f2b07c40e5808303710a2632b82d2850b0a1414482d29f271edc4174f0d9076200c28447c19e1a17da22fc45f0f813e4612986888707150c1c14f8f825a012c79bc5671e6d3e362d985f69f1710fc13080f687070c1c1c14f6b9ed617ca7c4c1b505a53e1e013883e870701041c14f85825a15a40b04f838aca20e21c1c38306553e063e48f7702bd3dfe3db87cb1e653df6180856508820cd2746c005002a3a327bdc7bd0f8d3de612980dc9eef1fcc3c44f758a3a188a22ac52b0b15114622a845109913dce7b6858a9ee3162c7b7c3331edb3c5c4064f6b8a3a1a0a41fc2ff0a7210b418f44718f6e1f2c199437186120dc441f446f88de12f42384f698ca615342934f67885e0c7a7b2c4a3067212721c2c54d07093d8e1838e8c9ea709c47a94f618aca111c19a475b8fe61d6a14ac57900c20d12149c293058e0a527afc0311e8908de09582369ea704b47a94f5d81ee002403d4f5b825a099c0b08f250b193d6622c83449eaf002400280f09eab00140794f538aba01540b04f518e1e138c17387351d973a04092468d89da0ce423440f985e63b2a07ac0f9002203d2343c39d07e917f6346850f0d0d17e62fe850d0bf13d3e38684d7011e12a42e681c71e9b21143c8c8270f2102161fd83f3010a02ca7a5c55b0b153d260d581ec9d1315440ab4e698ca61a12730c6531c5f15343424d63811e358a716c2ef051935b67168e2f1ada3982731c0c701e538ce285850d0c4538be7168e2e9adb1b847344d6983da1c3c7444d658f6e204a0a0c1411ad21b7c6b241418dc61b846b64029825600a40df81409c5b38cc73186df1c5938ce37186dd1c653d1e06380dc80ff01fc0594f4580fe027a366cea105a6196c11746c98d92145c3664f43826a05d62bd817487770bac1dd4f4190ae1ed616287b90f693cfe13b8f3d90a21ea641a87a89e770c1c2a8832c9deb1b1c362828b08d51b6e77a86da9e7304dc0d780209073013441c4f3784ce058279ac0130a4d3cce2b4833386020cca798c30100b20cd2797c22305a53cb609a85770a4d3cae74587569e53016c7834f279e4e271433389ba9e4f19a433589fe9e4b3a2c406483986020ccc03a87c510721d5a791c1ad03fd3c862198f1f90861f8641a87e09e3b188405983f4870b0c1c1c2883f806e0caa419c5270e321964264474d907e1d343fb84fa8e9f1d3c4194f1b89a21c7a18ec2ff06393c663be8f1790721f1278ac12b02811c8638687209e27017403d471f8e1a1c7a788c70d05ae1c82785c7191e153c3e17f852f06b60c72786c1cb05a53c2e32a84c8846f08dc298802b02853c26297835f0b153c1e0d6808301653c1620380c09e071c5c27786c10e813c0616f80e502493bfe2d284190c9912a616c85cd0e490eee0d6820d04090ed61da84a907753bf638b82ed0e853bee22587e70ee91cb626c872c9df31c54395872d0ca6151c2934ef780820c9a70ec4610991384e27e87371beb39fc3fa476d906a1db236dce131bea1b6c70e4ef59dea37cc36c8e189deb1b8c36b8dfa9de70bcc3a24ef18a6205021b9c30906e53bbe178873e83ef020c0fb80b28a0b1a94282858a9ddb08ac1694eeb84460a3a773cee701653ba602080dc9dcf005c0794829907220323a4c0c701ed1d1638b874488bf1d2441443db87aa0f6c22f84c89dcb1dfc4074ee38aa2010c1944ee181e2005c059477f90761dfa76fc6530d950dce22c837306893b7606482d29d7b031c3c1c03f04aa03723a5c74b0f051dc675e87709db30f7c76c4ed19da21dc276dc5ff04091d563b887550fea13f276cc3dd04093b5e09a81749bf319a43428df89dab03340784ed3818e03c2768c84d0fe93b3e28e86849d9b3afc27e4ecb8e2e13c431087429d9304d42be81749d8f104c1e54ec58b7e070a40bc82d102d3b0e32986829d831c5439647bd90761ef23f1c84d0fc51e3e420878e9d7f3a143fb4ebd909a20f23f3c74f0fcd3aee10882fa9d7313641e84eb7856a16ac384473f8e2e1cfa75ac7bd1076203a372c6eb04ce1b92759c66905ae1c8a758c5b30be93abe410862e9d5b1e8441a88429d571d3c3d482769d5306b41004ea7835a17bc0a581da9d4b150434285170b59212e28586c6904b15cc36348219096213441047518ea22092751ce7f10793a8609b813905a53a7e0d681dc9d3b1d543d282768ecf1d443b280c08ea71d4c3b34e9b828e07623cfc8410f3d3a66185830d09913a5e23c841f086d3a5620f844a9d2710742644e918eaa1f8c2254e8f83da0b0c13b4e8d8a9a0caa745c8390f093a2639b88530f33209c3cc4e8780e206923cac84d0f293a16420883e9d0721343b84e8190aa1de63ff87789cff21344254501857e071a27fc501094a13fa73ec3a307e5) (q (ReplayFast.packedGroup 6 0x3a14391505b8d321cd282cc14704b1415e19f8526a0ab18147575053815235ca828c5e71d81413e42387b709ed413612985fc9d5f3abc39b504b8f3207aa824c2e70e6a3a0409350479e161a22756cead0481411642790439d0a1ee2820c5ff154602841dd503f8592076a81ec4d50cce1c8a81dc4ad076d40e63a78850a06f1a8c39a503585c240ce34d8734a0631d3c4214e738cce39ca782c8450fb20eda770c1d9036217ca6b7c5470d0a14742f94d6781be1a3c1484d5f9abe359c3708d6e9b7305940ff4d23811e02a40938f051a3b1d943bb4d199b72347402c80571a3134766dc8d2300aa34726dcc049009601346dc437b86f63b82817c56902bd40b67978688a057204c1694ffd80ca3ff23d7c1ed0f321eba7dfc4311f7d40a63ce8240a04f15743718f08a04b1eb43c681c687a714f41e9502385a6408632b822ea03f1d6c023501d86da3ea280dc54d065940660dc82d2902716ec0dc450d8a3a143434440478046011c40950158aa2405280bc45906da3b9a7b1c5511ec540561be8f6380863ea26b2cd6500e9114e1ea844d88a6113426443338aae0cca1bfc54306fe0fb2404c0411ec50fb601e880887d30fa41f650138dfe128a41cc2391071158e29e831c88e3158c01180b508e120e629d81428ac3158401180bb10713cae11182908eaf3f643ab447183ce01d4795815e82c711c40b15011887e1282807c31d1d6a1622806c05504ca3e8a805c7e10fa5402611182ef0521401e25a846ca00b1f0c3a58142a00700d403d5001859207727ffcf410e651f16276846887a700bc3e28142879b0f3425c83d29ffb07f47fdc5771dad3e6e02b8f9a9dbf15ec76f4ff98cea149a76fc28b1dbd3fde0e78ff58b6e3f8a7f9c2e905f53fc627d8fef8f9e1fda7f6c3c706593fae2408a069fd306d42934fe79d6a16327b8c55b0a5e3dc27f2c5bb1fc702040dc45859d6a16127f0c49509022fc2787c3ad1e1d3f7e1ce83c89fbb0bc41694fc78a9217ca7cac0551f2920a6297882886670ccc3148fc69fb720347eccf171e653f5e295862b0b113f5608e84c89fa714bc37181609f9314b436f858a9f7f14e418f4fb581d20cd27d8c06100f53e5e7b6858c9f2309947ae4f8b8ada1bb47da4f7b9ef60cd22c7c39d079516362c785030b193e162a48fcc90831b644204ee180c23b827bbc3a1010d3dce7b0852f005a203c3de831e9ed33a0c0924f618a5e16227aecf331eb73ddc7444f4f8e16194c3844ef19de23cca79dc5a10de61be432f85269deb12f426183f49de31f2c3c5815e9d6712d47594ee78afa0d12770c56f06893ace25c83f48f83151c3e04ea78af63bd2426c0631eb921062ae8f5a906b15747e4482f8ac220ba416c2d91e9d209e0218f3a9037018c770480b80c63b9a404c3071ee5201e1aa8fbe8acf099c2b34805860e3da23ffc6fd1f211ff602c8f608fe701647d847f182563bc2254c70d09511c9e3868726828b04ac0a241438256050a18dc2ff0635058e0968162866b0c0419a415f825a057a399c70f0e651ce638787388e6b1c3c39a47ef84163a9a3dcc70d1d651c8e3868722866f0c0419b47258e1a1c9239bc70f0e6d1dee3dc877a8ed31ee43b447b78ffe1ff23b7c7ff0edd1d7e3db875e8ebb1edc3ae47b18fe61ec2001c7f300051f263f987c88fb3209c3ec47cd904e1f323b2c8270ec91e8641a87a08f9f21043e7474790821d1a3ebc8410fad1f4642687d08f4b21343d24421903610823d9c82d0f65142640585088fdb202428447eb900e14223edc8050a1112ce3f884b28fa71fbc25947d18fd612ca3e7c7ed096510863ed842087371f4c1cd47b38f9e0e6a3d8c7d107350b163d982c48f5f1ec416247478f5e0b12001c7470005014e0298f969d1301647c2453782663a22014c53700513cce02c8f328e5b1c543964ef7860e3bda1b9c06b06e507de03281f68cbf1c6432f41b9826e06e239ec7170e791d0638b87408e871c5c3a141578266055a193c307064d0cb6183832c8b7b1c6c2de472b8e2a1caa394c7150e510d161848344845f04e41174429861a10a2397c7150e5d0ca61838328864b0c1c192483b89e220ea40cc57910313e0609b8f809e070bc47814ec980da3b22771c3071dc53dce1e083289ecf0b34164828e8663156c1808f7306613c961af8f6682c315740968f2502c120a62ac8f251ea50a561bc830908ae0a523c2c55b0f0a20a47a547c5846203723c5c7b70f151e1609683010f0a1f140b08f8b06693f4621f80f69f9f00cc7894fcd873a0f3a73ec5b31cf93f2e2b985b30a4d3d9e0168f091d6a3d9a7e4c6d91e6e3c96792858a9f8f3db42c44edf8dde3b7a7e2c4c308e53f0e3fb87df90821f7a7b3c2ff0a5e3d9a195c30706553e6e1808f9a9f83032c264431f85fe0c7a24fc6fd093d3e8e09681609f2b04b42ae8fa29f0316dc7ca482f825a3e5c0f38f80902702d403a417580d204d414581748a0b157409681610f161edc409882f0a093efe29686dd1e953ef605780209f37110c19a4f938ab63dba779c1cf05a535963ae8d650b1120ee3108ef288c7118c7cd437780d60dda1f6c3ed09912066184806b08ce0d12401c60b0a12206441d88028657010419545678096159c36a8f929c27138c7094fbb85d20a4240ac83b10290fee1ce84c887ef0fdc25f83fa8ce7) (ReplayFast.packedGroup 6 0xb3412c50f3861643ca8cac0e716a5464e113865e88bf117c01651919142228c293496792ce25a4293518f8b8e296a8c6c3a30b79462e1128020a3130b8c846426b83d209ac090518789aa3a14393518589b6047a8b6c76d02291afe35f916c8743130c1f9439f873e0e840dc4fe99d423fa416951838cc21c828c0c5a50c9545fe11382d2a2fb0c1c184838ea2f702a4093517981522b628bbc15303c1196632c8526a2eb13c439e5173816e35728b8c1db04920b4a8b7c1a903d545b635c85269d8f022476351578b9a455a8b5c4e9024d45a62098fcca2cf02740ee5131815244c28b2c13b033d458e07584e90249424e2e29092a2c305340d3515f81be05647d68beea2bb149c3548173051d456e3318f0ca2b31c6c2db82d28d531aa43598526a2af023c0e351558276087c12c460d8c1a183c2935153882e192a8a8c08f20f5453e05083ff228f13b41fc50d989b64362691c2e31a45415617290549c271c3c709427b869a09ea2c2c3690b090cce1a88332a21b1574886507d899a41f2238c05108e13f4e1af8fd29ee30d347b843258a9a0c92834c2e520d13e161ce8f84a273083c8a3511d89c244e288dc52d223914ee29d911aa18f0b5c86350f189d243c286bc06301e5108618284208f670c0c3d9439b86060e6a3d8c3030f6141ae27590d6a06f0b8481b46ab89e21aaa2b1c02f0ac540be02c902e9f7f13548354f8786c23e1a016c02d1f7d41e616c90789dbf116c76f501d8082407280bc06b202d3dee2a58f7aa243093c890511f8a9a447a773c4dd0e5501b60368ee68a6f010c29b514d8e2a1cbc2f585d90992108c2934fcb85da3bf47e58740a2970b9c7418e7f09d6435c092868f01be11b28a4c4cf080a13f286bc2e70e6938b60b28e2ca06f139c81b4325864a136c86b4f859f0a0f2a8a3c1690c223aa2747c2df053e039409087770eea1e643d48e8e9df73bec0925145824e3474061514389d2039c0925141890213fa89fc4e50e1e13f470987f50bfe3a0c1dd80a1024d44f627d913b9bea1cd289cc4771d2936e61778db8a26f19f43945135859a051c0ed46ab8c3a1aac39e513388120302898c0e5024140ee06087610ec63a0c3eb903b024d44be0328f428e7f1cfc1fc512d80824192895c5f10e5944a630c8526a24f1d540935125882a3f3239fc07f00ce0fca30ac2f30c2a1cfa891c26303d13dee01d81d702ad09ee2ad80270a5e09ec7a5848f090a3dec18f427b804e203c40687bd1e2e0c7c23d910484f309ec15e8278a243032481045858a5e3e1c36e858487a71dfc1e9511f80820cb27b5c5471ed544762ac86d30b15446e11e814286670164199511988261a1a88bc8b70c4224aa88ac26502c1444e1df85f2a2230a447644ef180b23bc2417c059105d3fb6017853d1e293cd600a8f349de315a47784ecd8a9200f47f646739d9a1c9222fc45f0ce5441e2a69106a21f13ac093510d8a561622885c4eb206a3a04780456186a61582884c7f509f10e060548a9e8653152401b83810651431e06b90c6a09313ac824510786fa0c92767cecf0be9439e01f90e6a20b013419a51038b663cb2880c5590dae162a87fc54906fa0ca61df8328a1fb17d487c872a870f0e1c7d450fb8a2a17ea87cc5410df216b287bc3af06c60c7287ac4d121a31394868481f903e057a879c30907f943c60738122a1df121c24489e28bab17542f08526a1db0c34184846aa1d713743958ec10cea43922dcc71b0b721322874c4a308dd439e12a90baa1cb177c2e98526a1c719e43408526a1c3138c8198df509f5437e28b850b0d1140ce1709032a1bb0e7486b83c8a1b73b4427f480189fe03043b4c7691001436608f88090799435e2a688091f52435604c811ea1a7130c25f846ca1a3049c0e4ced109f507160e482bb0389432610990c8a19f39fc74182e72136049c2ff90cd81420ff27e2c4ed1f8a0ff2865c68f01be3d427cec4151f3939261ce83d09a8b39246a2834f1ca943260b28202a18f135433887271e3e430a862c44d07e9430e20f847b086d387e3028e1ea183137476050bf82ca067285ec5470bea147434550bb8a9e055a85cc661086d42de276834107f942d6356820789de1d02101c2070592080a254c4cf209e12a2859c5e5079142a6854819ca163059414950af8c2a429a856c5fd1c4942ae34787409ecf3d9c10050a98a8a055a853c2f30e8542963ca81e8a14704ec0e150a189a21ee2416c1ab1059427e21280d0a11f13ac17386a3211d41be8378842a13b181484dc2e709d61cda84cc4ef1df9021e1d28086a12f04ec84ac08903813dd628b8f74a127135c39250918e1e1a6c1108f410e6940e637390390e693cf679e8738a11f03ac39c8e8102513b6e0508edaa11b421c0f6508b89e23bf2844c6af0e81421e3bc879aa10b0edc25684f6a10705640cf5081899a122427b507f8a9e152c397503389c640ca83ec489086d41ee0d581c6a0f3173426b8726a0ef135c25450738f1e1e7c83950758b4e069a839c1c705860902838c67d0e553e362a38f8ca0df1f8421b506d80061fb22ebc5e30bae149a82dc4e720b541ae16b86710e4520de3db8836a0d3181439b50678446096a832c5491f5140d62759034a063135437390310e4509d60ac82749d5b0b5c7568722a0c709dc830c7a90ee9417e73f8736a0bb))) (q (q (ReplayFast.packedGroup 6 0x1c8c8e782bb251d2286937821d1142228c95549378eee473c3cc928e838308740e04645a2f625e44be864483833bfc94482fb058e0ba449b82e31aaa2d848ff8c071806070407287750d360a7c15c8eaa9aab49bc17191bf05b2070693786611aaa0b8c8df81ab015209ac3b0878d018207041ff813b0c9a095c2d4811921b1355617191bf035643745b08c0301520a7c6aa91ad1af943767a68971977a2cfc8858bb8926f1984937867f0cee437494389338356169c32389331e9a25c44ba860c926724cc49b860ca1bb0b8c53d80a922f61ddc3b280c107fe4a1277fcadb1dfe16fc9378a2b05b20874330928905f62b741748aa124062b0c8c387729dff49bc5158eff0112023c55b84db22493bfe8ec8add043a3bfa322d297082a19142d290dc9dff49bc515866105f60ba49518aa124061dcc3bb8e850eca41e455b84db1dfe2ab403980c507fe4372955c5a7252e191a954d05b254f21543bc9142a54b056414751d38a963ac27ffc14d04b1057617182ed0e1a0b640d592211dfa1e342ff91bd03da04ec3cb8fff04b1056e0ae815b20d9120e23a848323a6295a951c2ed05d2495a950cd911b3a1b7c6cc519189e21d0c30c861d232144a645188a122514a7e6028bfd05ca18140f6529d881e031294cc67f25314a6e0d1807102214a6633b9128a52f19fc33b860c9e9b0b6483c8f4d22ad4a562bc86c6a5270b741728b62a4430b8c7418795024e07b426f922084d73a0c135917b16c5497e92f908a9f77088c7dd52918af61b1a947c15903d14a362e38720a42f485c603528b94f648b453a528985da0bea91fcc07247e300a8dfca7b23ea3a048df5287882a4a162d3864ca2471dcc3bb87470f32448a8ecc2ed23b147be20b91eea50715341e45281891e2f5293fc5e7218143363eb8765076e03041cc90cca4fb1a7420f8efb89d23bea93dc1ad24f3082c0ed525f8c32497a93bc2df228949d603083f6a4e7075c08f527185d60bea937c21724db0abc17d9215828e0abc10b9214a07f40fc17d4ef38e2a137477390c104a6092c779811e849309240e6526b865a209c01e81d8a4d30bac10682fa82a305449065265a2561c549325267a39e2b72932c4dd1dce43042ed81d50f82093c08f52638aee188a92ad25515b9498627887430e82186435f525f8c3a438a8e7c4eb05ce088c147924d0d1e037c8e7525d89aa1c7a92dc5ff213545b68b68774a4b30cec1fb525795ba2a8492ad10b15b1494e20a8648a327108c3538677232546362eb918d0a4d494620f8efaa49f15c43844ecb85ce13ac765909a9a7f0d3469f521185ce4842926c2230519490603984970229081e34782069aff03ec62d41cd839a0b4a6aecd5d1a61354607292409a2334446a880bb1afd34a625a84b907f934366888d0d016e34a2925c39d07f949268fe805d01e1491e072829f248b35f440d8dbaa4873c1c03f81dc9fff087c3a3426384c63ffa920c29f1ae948fe34d9048a47b0ce491dc4ed07e548e66be8d73020a36021d0c4ed074147ce8f98d60a46f15b43635235800e02ca917d22f154148ce2ff908aa25313c435591290e8548c627482e7206e03ac765522f96ba2d8c916c2e3242548ae172905a849b093416952298fbe430a7ffc2dd04ce07947ff522782a2036c12b52259c6e374c911c1011a9548862ff8742a43f15cc7ba86c6a43b00c40ec521b8d1e1ce28ddc0a922f618148dd8776a12b17fc84a52198bfe426c42a8779240548460d681ff1d5202842ff9211221d485e9098bfea42b0b1c164825702323a6a6accd591a5602d46c04f43834e067c02f8f429ff7017c7fd52138c0a45ec908ce812135483e2739068a41b025c0ec4e9588f63a52905c0e504ed48260388073034216a45cb5207892e12345eb520585e24762901c4eb1e013f3604e84db1f99480677a846aa3ff2b6c8988b60a3fb089406382568e8b1b043a251fb8cfa3b9a8fcc7910eed08261048177040947de302908ca3eb45ec51551d78bfe475a6aecd5d016a361a8f9c0b51a6947c60a3821903c147be2d28396a3db17245dd51eb8112023c08f84db177547a605480c0a3cf19fc0a6825ea3cb0e741e891691ec5478e2048baca3c306d48c643a1874211aa81dc40909a640ea8efc339072109ae74180a904d612bc09351dd9d323be28edc68f1075476630990948bcb179439651d781423e728eac0a91559474e2d5870aa3a30ce41fb51bfa37e29221dac40306220ed28e7cecb20d5359e8358d670249473625b84c307a1472e09c918a9db7426c76d910ea3930b1c12b51c78e3606c416951c582a619fc12c426b9d061e5413587aca38717fc05091c189da3e728dfd03514ed45ee275917a8d5f1abc8cd47938e1a1e3c3a39157043e1e4c5db51bd8b8e06ac0e151bb8f3207ba8dcc0a915ad461604e9184a12b13c43a1479384ae136c09d9095023d1d9e3b387768ea703043a98792a36f45ac53551b585c6049a8d9c77309aa3a143924fbd81623ef28d8c1e9058609f2818c667091e40c286ac0db21a945ae05482e322d546be0548aa0a35b01fc0028f44a357464429381ab1191356e0478d5aa353178c0a981dea34f1a0c12d40d981b2036c01051a589aa430a7b9c4311ee5468e2d981daa3430b3412681d8a33f3a64293519d885213228cdc4f10e8146661668fe8a32f) (ReplayFast.packedGroup 6 0x7bc1748225843a0bea0f7c0a91492039414f821d248907060ae8ee70cf219f433090c10a8e1c5446288c915ba2b0c56c848f038249545509267205a05b42db90e283830ba455080e524061a6c14f87750eda1ea43a7811504f21ba403881590b020bdc0d2415d8f2607bc11281ab02ba02a417184f11dfa17fc0f6879b0ef245ac8ff8f0317d905760e086450f2607bc11280a905b21c340d582e302ba1dcc3a3821f114505761718791024e137c0ae48a383de08940d582d90f260bb40e08645015248843c691570e2e096412d8483023604642df85c723ca2eda241c25905a604ec0d481c2844b07bc56d82d90c8a23243c982ed0e2e3a8456182251542088c7ff9260844b039416f84f10e821a3c11290b5159a089e274847b24a1089656c829f206107be93781c10f260bb43228a79145602a41719233044a088c0f78a4905764234898422585c602a493788a30e2e3a8412c82d3029a06a40f6879b24c21de48988a4883df49bc51582e3015229d41138223149244c43b987771d0a1e643a881ef02b208942418a771d1e1c84369862c890749bc51582e3149244c43ba876d01ca42d45358483225205348f385a101a64a6a112d26f145602a42e28a5b09b6088c5248225044e1c5c278839d0e8213243478e8f14ee42d42144793838249bc755879315b6301c5ff8d8b83561f8617180a91b1d1e4e0e086450fc20b8c9378eab03560b6438690d905f61e4c6c587730f1e1d1c8aa91bc9b1702a449981210446037c12c817724991e4e0d582d90e1a30048bd87730f1e1e4c3a391570232046c10f8bb704b204ec76291e48fc349bc0e08eab05b2191456e8ad709d6171c6c582fb0fc2088c8e7817704b1362e17487e195422b0c8d98f008c8b07046c5871705da3a847dd864512ea2b6c0d580a905c64a642788c031dfa1d042ff868f03da3a3c3cd8b610ef23c0c8b58bec8c8b07046c58fbb0c8a06ac16c82ed0cc202a4910883d251a0bb40d580a924421f7417182d90f221dcc3bb87930f32034c0f68bd50bfe135477e90c309de2fa23c8c2e3226245ac5ae8f0317d1191616c866115ae171c8c18843108a1f843c890a5057e0b7c7a681c715422adc0448f0309b6047c56686451585429617688c90e2e3a84330929909e22b6477e87410e4215cc30c8653107a149c7418547228638ec566829f1e062a827ddc2ed0e2e3a849378a79114628ac53a80a905c63eec94c84f114ee3bf43a085ff0d1e07b4747879b14921de478191b69f770b8c05487170cc249bc0d482bb05a6089c111824f149244c43b987771d0a1d948528a5b1f76151c8c850a589ae17143934fbb89b6047c04480c107fe46441ce92829b1749bc0e08eab0cc23eec0d582e3015243746c58c0717fe363e8fb917a9b1702a4171926f1d5606ac3308d8b0446363c3b987771d0a1e640f48159051e1a3c85290491801429616c86612519363e16c80a9035645ec09381211802129406f85c7249a1c9c0ac90a51079362e75582d90e1a02a417181ab126648bc3b9877701ca448c3a38799043e07a41368d8b0a8e45642fa4d8b83560b8c0f685ff0cc23d346e6881b1aea363c6c580f50b8e13b4233924b176d437605482e303560ba449987770f3207b486c8c070c0a2ffa86cc2e305d224cc05481ab0e1a0b6491780e522460bdc9224fbb95b62b7456b82d909d60b9c2e38721107a3a0c73f9203024a41ac55080df0d1e3eea755d28b145507068ec81c097471de416249798bfe192a0e0cba30b7e25e40e0821d05f60b1c16d82e904b2096c09d803f01a6046408d8eab035602a449987730eee1e3c3cc81c3038a07b416c808f0bfe2eec20a864b0b1e16a48324eab95b62b74550925709d6039478085a70e161c0c3b987750ef211d4347878f0eda215439c8eab022217fc55b80730c9610645564ba392f22e8c0d582e30152087417d82e912661dcc3bb8e850eca1e640f685ff0c8e19242d385a907fe030c0398b9717022e5477fc2d920792e8e0e08add09d60b9c10e82fb05d22e8c9514eab811e17340e24d558eea1db40874ba39542169c3818f010c8e1a3c3bc85ff10aa1ce24bcd1d924de070451582e3015229ec8fa87770eea1e643b687a9043a0bec16382e904b629248df80d301ca169c385870308ea1a3c08891b100e205640d241c1a3b20702322c0d32349070677f926f038216fc32281ab05c6198405489790112023c10e82fb05d224cc3b987771d0a1e640f481591746136c08f90e701b6067c0ce85a70b524924251807b00b648e25d1cba31776135416c872692f302a40d582e312f2301c8bd821d0ee61ddc3c787650f32071405e81e902760564904497985b2071c3c687911d06211409384b1894a1c9a1d8c48d062210cc25883b09143067c0d3805f1dad191677f82e324de29ec8fa87731d0a29e40e085bf0cc2497453041c1a3b207021cfc39f05a5070610e8eff0152070445081ab05c6022493782fb05d2191449987770f3207a40f681590bfe19241ff89790eca47ac06190e7241125e605482e3035624cc3bb879903d2056433082d921ba09ac26d8761023e439c0ce8071018524ce8bd913116c5191605481ab05c6198433f86770b4e24cc32384db0c8a17fc84648a19dfe0b8c330926f14f229ec53080a923ea13543b987771d0a1e6445091bf05d2)) (q (ReplayFast.packedGroup 6 0x4a7c591426da0ae08940ae85c71c423b3c7128669180a415c11285c71c420b640ae829905d609b4110827525322f5a136cb5f0cd242f47124225a14a2ff2053c4b1014e4884917822504420a6c94c8ac2844b12c41108eab0e1a0b6413685c70356141415a82250f6a19a4424450589620a6c2588dfd05ee1eba053c4b11d561c3416c826d0b8e057417482a92492029c2828ad9242e19a471d8ecf1c7d14162588eab03561ebc1508224896305748d98a8e814f0aa417492491d561c3416c826d0b8e05740538add05ce13ac28284b1109e1dcc9439143024a2b3406f81011f5a060c0c08703217a353a282cadd096213ac173884f0ee64a1c09280df05222b0c10f929889633a1490f40a78da2098475585c703560b8c3d784b1109e1dcc3cb8823014e02a48b5812122be07a2053c605241e1ccc0f581ed0c5e18b4053840f0a091ebe75585c7197238ec3d78e3d015236447c082d3043e4a645ed47af9d6216cc933426d98022b5c8dc82e722f641240d5868f04da48bc17482a9231d1e6e05480e505364912258c1ab05b21c343c78747046646f211ac5c703560b6438687af03da1e5c3cd878f1d0a1de48de8127046a12c28c7c7730eee1d1c3cc821f254a07a286cd0d90b8a463a86cd0d914e9026e0a4809aa57f19d439552a3a5460b4a95ec2ad051d4aee0a588a0a573052c0cf52978032004c059423f85ae1e7441e823f252e3c4295bc29b04ed4ad63338b0a97b319ac5ec52b39d420b4c0ed92a30cb6052c29352b185c62ada04dc09b03b14abe176924a8cbb1974212822ea55b08ac1474f3d841605941778ea88cbf109c32f427d85c23cf413e4d679ace0672955c719045a0b4a951c523003e08ba94fcb1f22162bba94dce831cfe3b6a94cc67109aa035c75652978b7e04ec93d5293a45a2eda946c77f1e294a2e32683e50c8d4a1e34786b50e6a139c5665285826604d40cf528385560bea81bc2c3043e40da713cb23151e2c743028aef163e388c34d8e26a503085c92452678a16188a3d1c0e90f45487e7df8ac29c4f487c71342758d3609d2930c0e7022517ae26c85eaa14702848515083833e420c0d2427585c20a7411084eb20d641248488851014206a43d4827503fd497e5b1829d1809497632986c6a4a70844101525185d60844925c2b505f517ae2f5867b0e5d1d1617887449ff31364396872b0bb217ac7fc524985d20aa417d52478cd6090291fc56f0a4d48e632990df0d8d48869498aa105c22b7290bc2a115b13d9e177816504220aa490b877910aa41ac84d868f0bfe3d9a90bc2a904220b9c275910f024a028406f92099c5a36e2903c2df0f4a3a0c139812102b202840ff4e2d859a38b2357c2f10d5d432630b90c883f706ac550408383f6020a841c035217540de147815903d53cfe09d90828f470b843518f3f206d1dbe3b787a2a4030a6c1508b5ea3ff1ed4424c8490e413b3e2a38ece85070a0c0ff51f79d0639fc3c882cd1db538f63028e3ca3eb15140f051eb88ea1a3c38451e78ee21ee28f2c5410d15473e30b92529db70b9c76d516385be458a830c83d0f714116822903481d703ac274827720c204928dfc21524e146de2a08684a3670574591922d163946c60548adaa34b480c60051918a62050a8c3c3fd0672106a8b4c5b507f93ea60728dc4801f003c002809e9d7313641ce91691f523ae28c1c4eb05ce0492887c2e7221d164e20b859306760e4a8bfd2071702123c5ca51599eae3c4a7cec6171f3945562e38cfea1b317345db4f89811243620aecf890422057212fc5450a82097a894c33921bb13b490050d981a6047a7c4c2af1f1143562ff80a1040542965ae910b1801428e30b8202817b02f40aacd1d0241036e06d815504bd42362bd86caa0bb41743b9508982ca067a843c54b1939415e5248a7b221629da81dc54b0be93e26938815c8cef088c33f867722b9355e38d8f889a23186c30f852684df0b84275906b04de0492686d23f16c1204e38c917e8107020c40940b59a1a344405a80b91aad3ffe2478bca9f77136c86a4f4d8b52454a0aec2af02b9212e329884b0d053b1621284c8844b0b8c1124e8f89da492a6c7c0df02b20a325dcc5c91771359e2d5807a97ff1dd43b681129773023c81d496b8cc2034c86143f987f20fdc1d1905691470b8c90b426d815245ec82487730eee1d1c3cc826d03d11e4e56e920315411e4627582e71d0639fc6b346e985e24222372c2570a9e096a322c68f08e509e603580f683df153c34141c5974645ea0e0c68f0e0505760ae871509ba3b9c0e082ed1d421c547db925e838349bc0e081c502ba3b9c33c867d0cc243042a385bf09ba1c5494581ab03de3a8413c8223205a3fd42db81b9023e003c00d852702da493414786c31cc509e617181ab044a02a4499922f0ee61ddc3ba80e5053e1e3c3b287990eda1ea43a781ed03d2056413c8c0117b6123c08980d3023e022406086290dc909e614f80e5035648b434d92810dd209dc08a8581057201c485181a2844b02a4602929f210e45ea0f7c0a905c60ba449987770f324a7c91782f7248d07160e0815d1dce19e433e926f0bca07bc11282e903560b8c86080a912661dcc3bb878f0f3207a40ac82f7015216fc13c9247120223f40e28b3e84f316fc4b7896b17720716872808f0b2a45940e241ef94ee) (ReplayFast.packedGroup 6 0x18b42048ddd19fa2eec9588a5b037a2c0253acde91eba38aa3b7c76f14e929de1f583ef00ce186494b84a11a1a34640d191d30a6e29dc2a7814f1ada35545fe8141017629e46908d431a96110c5f44bfd9a6a38ac71c8e2904f638da53bc527001a055a11acbfd163e29dc56c8c0305c608d26aac11d07923d12686c05b246a01ea600c54f0d152f562a5815683f7019c0fd92ae977b166438448fd8a6e055c2a583c88e4f137439390c083f7019c176821704220ad485a815d11fa03d436684f11dfa17fc0fd91af01ca2ef46e641fb81ea35dc0728bb903f629225dec0a905362a3a5dccb53154246248b546cd85da1c5c51584f11dfa1d0404186cc976f005c114902a974705249064b1d893a386a066c28701992ade8f98d9094f335346a4862b1a9d28ae00b80110165196674c8659099125f6845806692ef3cd400d80b292e302a4547496987de0f941c7496789e20f7477e49338bda19ec39448fd8d5e019a470c4ef214d0336066865b045d03ae16f80ea918b151c34548a381ca481a424c0691da920ce33490ac904702a48a247af8ec2030a3cdc2e522f508ce17791f6837b0b540de8239046647fa3c9c2e109d603943c6cd5502491dbe0478bb68e670ba4941472783aa047a0adc5c702b51c4e0f38de68e2300fc0ec463384e20492316d0d923da29e2282c423099112c6353842308d1100e35386b10bad0ec60078fa4857715e441942778bfa38fa136c403018909ae06b90c2848b480c34d82438eea1ea406a4241892e045a11fc1c30ee5089616f82e716c5070e0d582d50e8d056e3348720827f17a48b340d584420a6c90540a785ae1c9a046c50b0a962282045d0e7023d019e05390c10b7e3b9c33084dd0e2a057403382172256176c924808b011a085c2a382eb035a3a8495182d30cae149c0b48d111d5102360ae9221245e389c1109201011a30046028add177a02a4072893308121ddc3ba87650ea21db43d4913304ee022408f80d302261b5c319408da40248bc110922102ba023492a929301521f848bd82bb0ee61ddc3cf876504823e24899408b80ce085c92490c10bb644ac2df8ee70a8e198426e815d24a20ad495f924b24420b24935808b01aa2c8c56e879b16c5035691082b502ba035447288e1151e2bbc580852709d602a48dd84090b320564743927681ab0ad4910823f09d604fc30287e122f646ec06a82bb0ee61de40ac879f10aa1ce4133890111fa2d2429380d70b324594122413f918a232455b8ac30f2612c4293840909a61dcc35887d70fbe09f41d88aac81ab0ad406a8def056a03949018dbb0eea03d440d87a91afa09dc054868f156e2b0c13e8311155903565508b3f0c0a02a42048df71afa0f946f8408b963a2d748d2896717aa088414d80e50ee61dd42cc80d70f3e1ea41218f3f04e5019e77386612182137438a815d00ce09b404582eb04220bec14c80d514f62c8c6028b6305aa08840728bdb091e035c089876f048103560ae929f02ba035482b870f0b7e151c33082e70d12195c16981a9027e088416a90250f5a02243ce811f01a6090209fcb5f04ea0e745a984ed1e1503562a385f70b6606d46ab82052242408408f80091e89023658e8b5d17fa469411082e70d360394831408b84da019c86085bf1dce1984917922102ba089453d8b2312ee25ec56e925f05aa06ac11080a9226209ac3b987770f1a1e743a3879920f6070c12087110e2607a4046808b027e03540ad4225a45e0894916925484db019c8608ee709ba1c540ae82e924920844136427585ce4aa2136c5470d121474115826c80cf3b9c928806704e90b0e2769187228d09d6910866102ba09d453d8b2315ba2d8c5ed82d50356088414d80d704d640a213ad2210cc20894282823f04ea0b0a136c26d05a50b0e5508a2b15861e4c16a80d705361dcc3cf824084eb1f848bd82bb03561dcc5308a490f3e035c14d824084db3fd40dc811f000e005c06e423f858608843f08aa0844b057458e8b5d044209b2033c2b524a24304773854709ba0574174806714f625f46008add17b60b8c0548bb9177a1764112406785d21c547508ee70cea0ad492890c10a8e198426e815d047e17dc28f85b30b6e16d4169821f045209b403382750a0b057451d8d8b151d019e92886b509da09f420d873f07f20fcc08f8067246a037213ec4991d6d09d621484c909be12c4302827d04e912c65618acd156e0b9c8a184d301ae48a43b9427d85c609f420480a90fc245ec8a281ab0ee6298453587df09a6041c861427584ea102413ecd8b14b509d671883e301523632136c70f02ba29d456b91b9163a0b540d582e31746443a11fc7151d4219d42a3815d0bb2089428c88c912d246ac3f042258e2a3a843548ff90b3205b43848293257a0334112839d08a10896079849b000a01dc85d81a2814f057405382172492089460388a316422d8456d84eb04420bac92892111a1a300c0ac80a10d3603941dd85ff04f9089610b924902ba09b4175925105f608942828299035a09d46028b630cd208840729207047d09d616b81ad24224a6c0bc883d03b2424c04e897084db4924258922f04da0ad492b80a901ca361c40d8dc484db0a6c6fe40a782ba029c53c8c0711462c8456d82d51ece0bac108925116c209d460140a782ba029c175821124a20bec924826d0a0b)))) (q (q (q (ReplayFast.packedGroup 6 0x1204537497792ee3782752c2d90e4511f623e8943924211dc48f44878af21b3a23ec47d090e250a743c0a910ed39c60348e629c7b02a48da47b589da11aa25ec4bd0f690d1603583449c0b2e4c27e4e018afa149a3a3c2e71c2516f62498746836f06dc2de4dff9c7a38041ac83631bfd3806700834f1c09398629381b12319094612892729c7b34b4692834d1a4d25f64be88549c6344ec27e4e27a0be1fd2703cfa107f937de00b8009013d37c61c983070642149a6f7c3091bcf130426383f29bc701cc08a4ddd867615fa6ecc86d080221a26dec30d0a46146436384729b4f133c2668ab29b3b1344266895293cf27d420089e69b33133c26689e89b2f0b9c8684d8f80ca06926c6d0e11391362e203840d092a2de25e8c48b09022f426bbc2e905d63b226b6d0e30e5d25a625a89689abf138c89e4d5589b20f226a7d1cb04b6096409980d89a5f136c1e44cfd85c62e12529c13314a52ff628590fa839313940e4812297b3134426789f2979f12542408493171d2ee6003800501652ea600e80f094a704d40ce43af875e294a5c9ced102492e1627281c902492dee38b82231fb92b5e22e83e894f312542458493170929de2068b7a94b73a848c582d292fb1edc27e4491a1de27f424889da92ef079c70a49718bd210547e6496989720fca4b3ced1024d21de17190d090af134426784cd175120ce20b807a8f6b130c1fe47a5892a3faa3cbc25b0ca61cea3c9cdbd1a5603ec6d347718f6e13fa3b7c481092a122c5e747478916276a1b5c49300e610341b5473b8dca469a365c5230a321b2a0f2c2e303c91b8629185110d111b363558ff88d730b8c8a146338a8e17da242c33f08e50b1606a822103861e9a121c48501ce2ffc8a1415b848613c477e861d0c3203e403389bf141a26bc0ad89cf0536056c4e782dd137e088443b82ed0e821a3c38b80bb14221c3416b82c5141e19a406a87a71d0a070c3a38f11133606a42df821725650b1617690b501d6280a0adc6e9141e3c0c5018877137e0bb43a087172492085c4cd82d505c602ec508815b0ee2450a121c24305520ad40338a13137e019c50789cf048b0b8412242778cc21caa0f2ce830f4a1eb409081e504e5090e162824300ce284c4df887710f628344e782e1044218cc50882fb05d626bc13b899b09ba3b9c86085470bb6091414d80e52406283c3ba92bf0f5227e4293827301ae16640ac8e870f2509de30284eb04420b8438781c30356213c3b982768c6713ac17d82eb135e41a44278e850c5b3efc4fc42c5a492090e03382170422284c4df899b135e0b5417281ab09d6090c15482b5139e4244507424380ce284c2758217133608444d781ab05ca283430289bf05aa1c3c12189cf04420b143da87470ef2215c13bc7970e7218cc0f54243842e084403389bf142613ac4cd89af03560b9450686050e1e0ba484d884f10a621540e187990ef2087c0f58d8f024907ee11081c280df06f46e2406780ce0bb4037919a837b03948ca406f80ce1c5c1768ea109e23bf42b9861900de02ee26e91dc80df07ec037924900ce0bb417d82af0d1e03e412180bb236220cc4b840bb83f601bc924806705da0bec157868f01f2090c2788efd0c3215cc2ff80bb03761c5c2fe8277087e1adc0a08d83145644bc1f7881b017a06f46f18e071b8214a40a582d300aa15a46ec8f29066e34bc3e380252519090e58f8ad916be0b8c121913084ef019c38b80f50d96196c16981a91f522ee205dc06705da1c5c75080bb09ba3b9c86086530a8e09da05dc06f00ce0bb417d82af03f602ea204c2df048502ee03380f909e23bf42ff80bb0bfa0504712406f80de019c17684092335143e14f81148813019c26e90c11dce151c38b82ed1d42194c13bc4f10e2e3a647e5406f80de019c11ac2ed233501be03780f900cd07de2a78684828305045ec8b20828319a495a408383ee0a12037c2f900ce1c5c1768ea1042e020c0fd815d00de25f42ff873b0ae602ec11a81410d6e09dc2d18e690c5a115c1c487170c323acc8cf42778bfa4a820a0c1fb0bfe02ec11a81410b4639a424e862c846b46c44b88669054209da0a0c5ff017612740a0406f80ce057410b808303f610244be85ff0ae602ec11a84a30a1e060c0cc8ea50b5a18b4288853f0a8646e48ea840f00de399473786e11c6901be39d871705da3a844b3841b07ae136c72484c901260264230842500de0082287c141237247542c1917f1ce108d6365850f0469102603382ed02ba1c5c78186b9094225f42ff873b176e02ec11a8ea50c5a46e48ea840f092e1024732462d9b2e36443708d9c8813106c1eb84db233908d62508141237247542c184971ce105066cb8d990dc6364205dd1790469020e03384f1145602840fd871705da085c77e85ff0c3215cc04182d30cb602f40de80bb02ba168c0a08234837b0aa4157822e8177343403384f11dfa0fac2b983e50bfe085c05081fb02ba1b3411a8f030176050205ed29712ee149a05dc15d014212842d68ea50a7e150c0de83cd017a18b46af8e6d0176353a05ecad717d22e4c3b782e301ce01cc05e41bd823a0f248d6414180ce0bb410b86cd05521c5c2788efd01060a14781826105a6033432d83ef0ae60f9430c929714ee0d1c24e839712d245f40c5805b1cc2149c03f8d6d0642152453a81410ede) (ReplayFast.packedGroup 6 0x1b243688cdd18ea062c10582130bea04046118c27184a0d2e29586270b0d062e38b86c90da215547d18e8b101a06340008c75031618941bc81011846345c1aa83510b0e306c1a58c1f0a56010c87f8c2486f300042c681011845062e0c583471f21062e1bc818b0202309a0c5c717070a062c59d43858c0a062c59b437983162a621a5cce706b230820c5ccf706b230b202bc2cf05960a3400084c1098a04cc0d2854503160d2c2aa85990b2a15ac2b784731a16346416582cf051a324464a82d10596080438b805718ba3224134844706ea2d6c3028b5480af3cdc3c487c900ae317a1bacaa5153e1a645544357999a0d3c616434b82660b3c165828d000206942a2818b0e361c6426084c51b9e149c184847306960dd437c85ab06ae0e144878cdd06f20d3c6318ca71992111c2b343799832304c133844711f50dd626084c5061211cc16782cb051a0de41ab838506ea243e6158cdb069e332a1bac71706ea099c1388c60870b3054640834f18fd0de618482cf05960a341a38371191e1304262830908e61c5c685826706eb246447d8699121d0dc663e8c6119521ff465b434b86120b3c165828d06960d5c2d58371183231840818cac86e31304262830908e60dc462e8c81190a3234220826911f50dc6184834b09821314239837118e631a47cf8c6486e31c5c132891911f6243c34c8c2b020633ba1abc4c1098a0c2423982cf05960a3438b88f1124224ac3518cb7191a0994639434b86963084668834f19810d2e1a58c1b06ae32f21a5c34b06c230720c5c71b0e32130438b856d0d9e1b1c29386f321d900060c5800106ea0dc41bc83850af2373c64c835f19250e161bc8c9506aa32621bcc347052a3d8c64a834d19250dc61bc837500021304262837108e60e141a3849a870b0d1c7b1838498f7154480e4c3b9972213636c8d0a900b0f7465f437986f200023abc3471ec50e161c2834d06aa33021c2ccd106be32f21bcc347006a3c4a1bac1930316326a1b8c06100020d1c80140018316064c64d8de9031e062c0bd80008637080440d40019d160b2c1678c7b192215747ca8c5f070a203c3de831b051e328c1338f371d12014464a8c3b00020de422c884c8003324465186d919320004649855106e1000600080351e4a20fc6248ca104aa3d1a18dce8b19220e1440787bd1f2a317c78b871b098e130425d81330eae32647998c95061215e440c82bb1b9e0dd42a5854f1926325c64e831b19411d5e78b82951e6632521c2cf9518be157438b8133070a3f246518ca1100a326414a86ef08b632543ab86c89bd3063c0c5817b03261c54099880d193631ec648855d1f9232842a783851946201464c86ef1d8520162ae8fc919421c6c81386e31926163422a8805193a15cc1948c9f0c52325a1c2c55d1f92328436c858d0b1611542978c9d1926373c1c283291932325c7cf8629192a15d464f4dcf8e361c6409983070aa2149a18dc533085a0eb418d4daf8ab615746404cd399a6330c1a78c229b230ac48df4d61880a17143394d219a42285c2e689ee9a4317242e389f29a2f14bc1a68f4a88bf15ac2bb81a0866f15742c5405780ae111c19b423b8476117a141c2cd05051f2e3028e128ebb1044054875c8f870b642e386728ebb139426891268deb0bb43a0438781ca3c0414d8bfe86ff0dfc1c38d4286571bcc1b7832b0eba1bd41a387c306fe34f472388190202373a3e1c1050216373c7e78dae8deb1bcc1b7832b0eba0d1c1b0834b0f8620646a181990de91f0e379836f06561d741b081051a4206646e2475d868e393c6fa81991c350cae1958199006e0d1c1b786f31c3604147898dc486571bcc2d0836f068e0caa3abc2611d110cae195874b8e96352c0858d168e9704340838db28deb386c704834b1c050e1e72383611cb50dfe1bf8d4b069e393a1bfc34b06ae34f21b7c6f50de638dc1b78fdd068e0d5c71588190eb90dbe3a586f50b420dbc69a8037070d0dbe37986f51c6e1d743a586f506fe38ac1b7881886ff1bd43ab837f1bd11d5e37a81831bf90dfe3a586f50de638dc3ab837f0f963cca1bfc04d0f8636446fe837f1c6a02e46b0818d1bb53586012807486ff0dfc0238d608f87018c3c581091d1236b43ddc2611da51d2e37a874b1bf91d760818dcc8e971bd471486f31c6e1bb471f8fcd1a6a3e1c3e1874b0eba1eec78b80271fea16ac0c681831bb614ec6f48dad009601d40818dcd023220640638ab71c56435c21f8f309f9b1bd47e64f318ad23cc27fac6f51c521bcc71b83611fbb34d47e6c1991bf937d67ee8d4a96ef139427e8df520d527865bb89e1080227ba5bbc40d080e2dda73ccfcd1cf138c62718e3093b3102c20889d89fd70b2417d4fdd869e040472d88191ba53f3673a842d1ca53f2e24a84fe8f47039416f8b84886708843d143ab8912199c26b870d083e138484087f50fee1f7c74284330e3e0eac3e84fa18c5e1d443fd4f8985ce416a7a0c70f03563d04834447f89c211fc27d465f9f7e19c4837425185ca357a124c2490976094213dc04d04f514ee015853a845b08b432f461b8c3647823c2c0590f093cfe173913e9e7713748a64f3589da4312794c4eb219d3c4616a90729d63166479d467389a219ca12ec0d92396097243bceab10ee236a755c2e71c4f138c71384fa868b11641a24de1892a)) (q (ReplayFast.packedGroup 6 0x84e297802706c60c741d48057197207bc02381d30e361c54099803f018e084c025810d02c2098406e814d028e17ec13c8cd50232008c61942798e36131c26084bb061209e415d845919dd084e063803f0e36131c26084bb0266320464683090576053406e41d386c614bc16582cf0d1e1564147858b101e20343de8e8b1f1e3204645806b1f0e00b46428c4708b21d22023c3630a5e1c6438a854f03a615642c5880d1d163e3c3458255008d074e2a7871b098e1c6426084bb0e2a04cc0e983090576074412a868a83a71c6438a8cdb021a074c66841ef99721c6438a86d10dbe07bc68441d1820e3162085c71b098e130425d8ccb197a0c2415d4047820e311a021ccb9025a010c10980470dc61b7c67640479972042c09680430426015c0c580c7061e0744023852d021a33b2023c359066e2044086875b0f0a011c0318c4083a300042c081a50666373c38a852b0a5a30d467d81d1078e2ff2199ccb9021604b4021830f06b23f6c19b42138aa21c6438a868b04aa062e086810718a1010e647812d0216373c2a88cb900ae1c6438a818b0ae6010c0e9c6ef0d05010e6e7855500860d640e9810718ad010e1ac8dcf0aaa154402180c7065a3d8c1be821319c2338c417852d0dbe30fc031878484270d647ec880d1f9234043148561221a30d41e38cfa8317042c0968cb90316342a0e9cfdb1f91062e1ac8f7e825b0004616410b9b9e15542a88307000216040d28cb90e36131c26082cb09761c5c167813303a6305460e812d057615d41478c2b184e1b64133882903163084109810b0f122da44838c250a5616bc1a5880f1e1a1a7c19f8b548217000410c90e702163042109cc2b0b021c5c61487070a5a193c5b2890d16da161c109880f154a181c78641d399ba32e40008581034a074c2a883070e36131c26082cb09760b3c09982bb051e062c61d8709191e342c0258267108201cc4e9430f821a32120fbc10d19a1074e6e786250f12074c6408cd5009614ac3138cd70ae6336c3ab883483a7373c2a883070e36131c26084bb02660aec2ba81d31a06189c73d41d39b9e15d418781d319f23224295804b106a0da41c28c7b020e31520e9c627021a33a463d810718a5062e1b68f6280af000438c82cb0e2e0b3c1468057031a062c60c8c7d195e31842ae8371196e159c0e98ca7066607dc654857902061b3c22b8cac866714bc38c87171ec2162c31286d10f1220941bc8cb083ef1574025880d1d163c5c7da8e8883a7000460c818d195e159c025871b098e130425d8133060e154415d8ca91f26373c2b98cb3098204cc18384bb0e36131c2a882bb1952010c0008c19031a32bc2b3855d0e321c541998cb50a6e051c0e981f719621b4422a43338aba14b440383330b1232b4655862721fe32c229bc5370e2a0b3c8738103195a1bbc3cb456786c60d646538ca90af2373a1b8c0010316306463e8c6100ae06346578f531d1620341b88567068e0d8c7b18ca68acf446c65a90e701f6312a1b8c057031a062c6578c7d18c23d4c745880d0aba000460c81d306e232c41b38fd686e3015c0c6818b195e31f46308f530f0e1ef40008c1903a607446588c310046329c3ab852b18fa31847a98e8b101a1a3c2ae83710b12159c1bcc6271965008e011852b21ed062e02b818d03160de462e805703160de43fe856f100a1e2436c855906f23e3c745880d0696243a402c6d906f21894402858d068e0d8c7b18ccc900b20347458f8f0add1ff60c5805706f2323c40287fd009621041b3810118de18f463348058ffa1e24402852b121f040463648058db215642c3880d1d16243c1b38f8f100a3222487c56f009620d23fec7fd0add20161b183590ace32023fec6250f121b642ac804b1e6e3a2c406810118de31b422a862b06c60d642b38c648f131c6c38a87888acf15d46e78804870b33446608ceb0aea373a1bcc18d0002308c60a8c130db2159c1bc8829184e15d460e83850ff90de67a98e8b101a015436c855d000221042c383470a5e0de2414c71b0e2a18943138c250f13074c81d45679ea63a2c406855d00021c6c38c81331b9e306c29788291a2e161c1ad8c1d183e0c24293854b184a189c1ee8c268317015c0c682cf05960a3400087190e2e062c2b38c23182a304c615855d1f2a15e47458dcf0d9e1b1c4068c1b08ae1b447848c208acf15bc3c485790acd1e2602583090e361c6438b81331b9e149c294854f0f12317462f86cf08ae243a62fcc731a0e1b7c88a490f8aba012c38c84c10e2e131423686c70da244542c58c6318e231a4487880e98bb0404635490f8f7a3e1a3c4c7190e2e1e2467a8cc30d9e0d8422b8ce68f131c6438b836906c6332c660859588ae1b3a0c5c057031a0b3c165828d0002062c6e7859519a61e2447dc35906c632f23c4c001070a30722cacd190e321c5c2ca8789184630546158c1b04ca1b1c29786d102c11e2608085958e321c5c6358c7318ca318c6d786cf0d8e10fc36883351eda345a0c5c001031630542b7c10118b9062e000818b0ae630ac2b3c10118e5062e0008d1900ae063416782cb051a15fc0c5826518e9062e2aa818d00023e8c3c487c9031610fc2b38c65020230722b3c001066a0d1c1c283591ec6334a1c2c3470002308c1a683799ec6306a0c5c5551f463a2c406850b031a000438d87150e2e) (ReplayFast.packedGroup 6 0x1c5438b82cf0a32007c0068523031610c462d80dd04b2051415986c51a1608f4333898b0d32258211ec7170a4614643628d0b0612337400f801512ba111c0798c74828b062c00f800d060e33342188c5b01ba1c1c21f8001059e062c00f800d060e33342188c5b01ba096411e85390612337438a8757068e1d744c286630ebe342c2b281450f8e3cc48828c8f030a30b20a2c307199a000463c802f02561c5428f851105fa1ef43bf8f0d0ac605142e083a9037617ec67f475f8e2e1464291875e8ebb0004167801f001a0c1c666843118b6037412c87170a32148c333875d0ebf0a8c363475d8e2a1c5c4c58001059e0964685869b054a24523abc7150e92249c333892483170c1c6668539047a062c1a3874883170c1c666800118f200bc802818a8e930c2466e8307002a003403d83568e0f000416782b304b108f60008c79003e0034118823d0db3037462d469f86160c3468484c88c57136c04e83d08c53101c27e45d186160c1c85945cfa13622422cacfeb03b116361068e9e8b1324fc83b88aa8b0b1a2c385457b8152233a2bcc0a911b515be2b789390b9a22922b7c5c50b8e22722b3c2eb1e4502b63af80ac86ff00341a3801500f60dfa2b0c771108d155e27784c88aab254c33588ec86ff0c1c184837e8aa30c2418687c48a6f24c44ad85c512c114be43e888b0b8e216a281c309060e140a296c4e505be3812295c34f1a91141e1b18d3e8a0738ac714834d1c71121e10b92ae88af0054006807a88ab234445a9163216a230a221c2e30eb90f1e2d4838e875b088495b43858d8203c21bec4e509f90de625684fc86e7104c4364333866613ea1b8c307061216ac1c7436d90f60574472433389c6138426f83ff06120c2c4b283f30c26256c2088874863f1254240895c861f3c04478427b883245f211dc50b0a2a17da109c5310b1107de16c85c709a21c920f7c5b324ce17ca0c5c02f063d06262218c7482fb101c5df417787ba34120a7c83f1d6a0622096c12d1a09053638c87170af609fc363412d8e361c5c0f99262809b33dc3698d08808723ec60e834d183500b62d786270ba1009e22c849a80471c6438b85790b29000616882cb059e0004021817d02ee05e4011834706da15f40368dcf005a0134611835d06c2337c0138ce6809b0d1c036857d05a20b2c167836306be0d6c6108027183d00b61a3806d0afa0b4416582cf1836330c1b38369197e3304013ced9068a115c8884023809a0ccc099804304f205340a7854f0a9615f40fb81ef025a05e40bb817d193632446508c9d192e00b40118373004d00b631383dd193d008e36f858d101e1ef401680230202311408c8c2e804f009c0c58cb5195a1b747f3883e83173d1c0c541f783ee07bc096804d008605e465e8cbf194e15f4080810d18c60dcc66041f783de04b4026804302f204cc2a882791952333c80a81f683df04b4021804d026607bc2a7827902f232a40808c65020e3af462741ef825a010c0bc817702fa04cc0f7827b06da15f413c8dcf0a52053c0a68213193618ac2c4880f0f7a0c3c653810118c5084e7a38371042608ec6578ca7196a312c3158f728477326c6498ca31942312436c864f04750dc67a3818b195e329c65a8cad0c5616121b6c04d0667010c0bb8c94861f009c787427b808605dc843804d008605dc0998c9504f31c6c38c83091c0107be021817d02ee05e4026812d0aaa373c000813303de013402181770e36131c26084bb026609e42ac8c9519463274184854b057509e6021817702fa326a0f7c1ef0c56326a0f7c4c707fe12ec2df83c90aaa1c6c38c8279075a07bc8b0852706120e4c48d4279994e330c65e855919960404631846704f107be26383ff097616fc1e485030a0e009c1d6831d0f7e1ef440b880f0b9e326c2ac858d0da209ec66c8cb51a0e07bc371845719d909ee333866915fd095640a915b0b9d013602181770002013460b421388b609e2026c04302ee05f464d804302ee1c6c38c855b06b2013418385511b9e3cb42bd821300ae213422a858d0c4a095438d8715193a444c64b42558c52327a109c04302f205dc648404d808605e40bb8c9104260134021830f04f60954676810118e23dc436886d91a0e116c0f7425580860ccc12a827b009a041c0808c51188a3b7c62c86d91ee10cce2a787190e2a1a2a187c2131992041c0808c4d1d7a318a13cc7190e2e15ec14586ce8427010c0bc83590ab601347b7821283df1c6438b81ee8427156c7e48cb883df15ec36241d18e321c5c37b81d083a71c6438b929483a315e422b86c483131b74784404380860624652418d8e321c5c36286c7087e09840854043808633dc165818d05f5042e7ad8f30808f1c6c38c8309247d010e0968043000216040d281ef008e01347b883590ab6015c0e8858c80af0d640268f92808f07bc02180010b02069465c80570266011c63f8cbd009615740858f8f1d1620340e98367197e0f74663834b198a19043c441d38aba21040e8c4550c4a1e24662410b997a1c6438b8ccb0216119c2bc88190a521b3c1a3826102c1011e0f780010b0206942978363008e1ef4407858d0b160cdc31285571b5e1e246448c8707ba18ac641404780ae32e40f7804703a60d8c10981d104f2322c0168c4684f30d8c29787190e2e012c0b08261020e062c627845b090d))) (q (q (ReplayFast.packedGroup 6 0x7621b9c36d08aa1c5c1b883ff0a220c2400f80150a460c341f08621047e14e441b868309ca13f43fa8e8310ce0dcc1c2855086e7106c1ff836d106a220c1b9888b075621d241ac51f0a2217cc1b68871106a25fc4ad83ab127121c64b0916b11ad20d61b6844311a2213441a486792962304438844312a50dc628f851906120c1c1b88391071e06640cd882324e2188a1b8c5ff06e20db41bf892509ca22943fa8e7f10ce426c1719116914b0dfc1b6889d099a247a44ec49509f521ee185830709b602741e548679cfe3a0c1b6830906160c342728125024e426c06f80a10f6a0fd4278914312c90dc62ff836d08aa0dfc1b8892b1246205417384e306160c1c7098eaf09a2133c2df89271aaa246a2b3c20d0acd218e26c85f4906b122473942b3856620d22bdc57b10f90e161c2846a909b22ec2e288d685671014159484189021e8a41fc4d10f4520de2658e9888ab139441784f105da1ba437a90b50d1e1154171883710ce21d478080e509023bec74184a72211115627886f50d1e03e417690b50dd220bc2728455118622d4741848101ce0b7c3fa84f9094e3bea41bc82f09ca184c38b80a905c6049c74187f5047e14e436584f917a2110c245894a906b24e4203887c905f0ffc411445585da1b4435780f908a90cce19984fe9053230c27282e312ce13e2411c4f106120054185801b1e3a0fca40ac81510fa103449148158822102c434480593c210144ec47e186120c1c3f08d45069a1ff61ac8d388fc30c241838e430a0e39523c1c48101ce2e123aec3470eb9184e18480150616006c278861307fa03e40594771a0861fda393c5a900f51b2e26884cf1279159627786ca8a07035c1c3424b9da213e211fc4db1d3104f615882fa8117158c29c84df06da1594895813d047e022c42f88b50822092c4688f011da23f2a125c01b0a3e44ac0dc87150a22007c00685230495022e2b2912b027a006c28f81b90e2a144400f800d0a46022c125d1fb02ae08bc16982b505ee1dc2045c5630aca44ac1b6813d047e005428c8ed7003602cc28f81b91dce14e426e87270dc23b9c29c84df09ba007c00a824b01e2022c281886681170b8c054808b1a3a049a281c88301ca0a7c6e6408b85c610440549145018201c4044808b034508fe00a801b0166147c0dc853909be1c5400f890910fa233c45282df0152049c3b9823f23f6092c0788d5112fd08fe484801f0a4608bc47382d304420bb40e1870f130504f600a801b0ac643042b280b30a3e44ac0dc85bf09ba1c5400f800d05d20b4c10f822301ba047c044813d10fa233c45288e712960b8c05481ab05aa035c61c9024827b3b9c2b190c106da159492482a905d21c5426e85390cc244ac09e800d003e006c28f81b905a6088c06e811f078a08fc288815706120c1c28181a307260a1438484ed0935140e00a801b01661be42d5837f123e22dc43480a9091610446c9423f8612007c00a800d060e01ec0c08199071e1bbc24c80f3052504f600d851f03720b4c111821f04c20c2400a800d047e04f403d8181068e140c3c1886311060a8453a478380e2137c208878311a21f1617188228f0710440388783116212541508e37071638d23c1c41109be3f2c3fa87fb1cfe1d9483480c309e215e2281c015003602cc184887d119e239c4bf80a9054235ec7ae8d88827b0034288801b0a3e06e4169822302ae005405984df03460a143c1813d10fa2294473897f05c602a40d582d50542049c61e918e827b0034288815706121f14431885b11060a846ed8e410a0638ac69a813d1f051f163e288a703561f8427889868f8b104426f87bf9f961e263fa8e831c791e0e42f88b111a2233c20882a11c6a0f1455b423f8b0208fc42f88b111a21e0c467423f802a006c05984df0f1221f445288e712fe0b8c05482a1024e30f411f4789802a006c05987268f070a8420884951f9620dc37547278a3214442d683a909be147c184872706e613c431183f68e4f0b8c1858307082202a409387770eca3b1c060424b9dce1c54125859585ea0b4a2b2c56321823b9c26e87150a3e144400f85230bee15942ca811f1fee075c39386e10e6608bc16982f50ee3005428c8ed7001a359c4504727a182137408f81d70e0e0bd47794707a3920bea2cac5632182147c28885f70aca3b9c08c801f001a03743c182530b29159600f800d0e4e0bdc93280dc8ac7087477390c10bce13742b2811f21ce179428c8563237e0bec17487070b522282383c53909be0db400f800d0e0e0dfc25191fb01b91c1e434889b1236348c45b45639dce13742b2811f003e00347bc436d86da08c42b18707003e003400d84dd218217942f3809f0d09174626c85d08ebf1c5c7db475d89460dfa342c0dd023d18ae18583070bd218aa2b1c70706da08743428563053649244804563843a08c44ba85630a22148c6d1875d1bf225ba342c9750462144400f80150a460ad4154896f0d0a2404078866901ca37023aec87b002a006c15a92510e66232405989011da602a4072829b1ae91d5e2df83d08e0f019c43d4565801a006c2f2927f013d158e4a380d706d90a761518ff281d7088414e869d01d514e638a84dd1d31111e333866911bd096e11182a304b510c611182a305fb0ba414642b3882221b211ec0a10245062e1728e26828b3a641838ccd0002) (ReplayFast.packedGroup 6 0x21a440a823f09be0c3c1b6886309fd0c3e3fd830f0eca47a445b430f82361fd43fd8e830eca0c3c06080a102ca494a1f8c3f106fe0c3420c836d0a3e1464288830b060e205426d8d2f21fa1f821f8c419061a0f3400a8fa4879b0c2c18383cb07e20f32186c419008608fc26f830b060e34bc2df830d06fe11d42f2836d08ae1034295445790b621c4445430d86da184c20c85e500860c2c183889b1256249c27184d105b234bc11f85bf0e4a211c3db84d106120c3427d84751286154423287b488330db420c87470a5e162422b85350332383229ac3070a5e162472583091cae10646a3834f0a69162628f85110bee158c2fd44578a3e14442c484570bed1626297841906120c1c72b8e4b1cce0d3429ac91b1136003400d809f1ac621a2297c5bf023614bc32485bf02360c2429a83708a5f16fc10e90c106e1106628f85110a5e17dc20c811b061214d42c4464785d63aea2c4c51f0a2217dc2c4464390da224442d887d10be138c2e490548b130dc4736453592d23b0222bc21d08ad14be10e85a908ad1066184811b07ee028418583f309e2137c20c847506da0acc2b186cb21a213ec17387f713163a142c444578236192a20cc30706120e3c1b685a90565010e08d83090086379a13dc5a904f5010e38a87170832010c1bf836d08ae05161ff84131136249c0a2892a88af1c5420c851f1105106620b841500860dfc38a89271136147c28885fb1236173467f431b88260dc20a2c4e30f86248a021c4c10976146434f887700860e2418d90f90289010e321869f0e2a147c2888043082a17d2021c0430c860c241838c9d0e920ea41838c930612326c64a85350002046c2ad8c77193e00bc313900e8087190c43b80a10d3e0ffc23a84bb0e2a0db4184830b060e010c20c845707a233546628cf301120d3432344578a3e144432085f488331a7c2098642808721dc34f864301420ffc23a84bb0e2a0db418583070b7e0f44044804308322004297404388ae0c2c1838643097616fc1e8808910ee1a7c05083ff08ea0db418480430c8f20044344643914a087434f88a50236147c38a85110bf621dc323831b85a21304165871702360c241c4864305f61bfc2509249030e0c6c6de48a58a3e1c54441c5110bf60dc467f48778982046c879487189a20b6441ac74d0e491a7e08d8dee8c7b0b4441a435186a20d9c69b411b82360db22e7c4d5083e035c32f4145828a1a7a1e3ce9905a200040ec41f391ae24f469188a882370f1c31e84e303e6046c2ff85630d96173a431c48b123d173e4be909a878f17fc31e8863023607cc436861710be0b9426785cf1c4e1d1c184830708ea0f1a431c63d09c607cc08d85ff080e185c45d82e50e6e21543bc879a8e8f3764203840d123514ae22b8309060e39342958e588c7b046c30981f3127e18f420388908c7b173c70884e50236184c0f9893f099e13f43fb8e850c72086441745cf8236184c18483070c7618f43a384170b9e24aa417c5892182262a3a3c1f3023618dc41783ff0bfe1d1a417d0c10d9515be20b892a85c30b8470941f383e6046c18583070ade34bc2e8c6391c21173e22b8dfe8adf105408d45559a7a15bc6a141f386160c1c1ff8d2f023618d42f485bf07fe174430985ff06120c1c0f9898b11221344206892b071e185c23a857910ed07ce08d925b10aa1de40f9888b0f36185c46b41f3a4b621543bc884f1d0a046c268872505b2216c3cd8617112d046e0f9882f0235111e22385548adf0d346a643f18a3e144443185f686e315bc4c088a90b9224f208dc37103e613c431087171d3208fc1b683730a720bb422a84750e821a3c24e8f0308b6046c3d189148237219c28885230d0613fc3fc811b0e9e0fc433386e71b6a03f46ea43f192fe220c22188d0875721c444541f387560c2c18488a503e60fd42e784ed12b6260c17385ff254e426a0f9c1f30756147c288830b060e0fc469785390be922961d5887b03e5173e2e781f307560dc423a85ff06160c1c1b684111a5e16fc43acfa109fd20de15f82b7038d173e2ff8371075620dc44882e706da173c42a87790f6e11d427f9143102a126443a48379122426c42a877911220c24185883709da0fd4050910e906f220c4488519003e005429186c510ea03cc34c80e71bad20d600081da83e70db415988350a3e146431183ab03c60c2472c81f31de237aa0f9c1f31c2120d61b683ab106a20dc18483071c9a39641a68e6a906f0eac18483071c9a39641a78d490332384241ac40b080224e21f0c27512610eae1f083ab106a0d1c11f841a906b0db41f083ff06e211d441a84ff106e1fd241ac3ab0a3e14641f0862306e217fc209836d07fe11d428f851109fe14e42f98e99114a04742c643ab87c2146428f86230bfe0eac1b64749868e115c02143ab87fe20d42098749075520d638a851f0a2217cc41a40438086334a41bc30906163ca44954373906e1c54365437186e20ffc1b6837f0bfe147c28c851106e6188c1f08539075617cc36588b51d320474464848b09fe163445248c98e8e255a460c94b0b8a24ba45ac36d06e20dcc1f085390bfe0dfc28f85190c460eac28885f307fe20d6365883506fa22963fa87f71cfe3a1484d8589131520d600082d124f10eae29c83ff082608fc491892712560b4400084e30f86226c1c2c20d013a)) (q (ReplayFast.packedGroup 6 0xd7c7dc8ccc830308bc0cc8cf70302323c0ef8cb9000231e416582cf1f5e316c11b877d1d163e5463a8f13001200dc666834d19ba0a5422c828f01ed08be0cc8cf70302323c0ef8cb9000231e41678011000a018402e8cdd18ea0d343f98ccd0f0e3a343bf8259046e1b620efc1df045e066467b422f9972000463c85310aba08bc67886e30b16203c406877f1d1608dc7ca8c5b1f9e31d2117c55d000231e42988cb90e321c5438b82cf045e316c12b82370efa1dfc745880f1f2a3f2419b8c751a121b4461d845b1cd2142c362422f997200cc7d78f1300c231d47c88cdc83bf060464741c1999a33fc0008c7905a2131c25d8c3703be0f440df83ae82370cfc7e2408b801a152c881408380123d52021c48b14d1007e111879080371a3c88e4015882213fa006c015001a08fc43e804306da0c2c18384db013a21ec3af83d107fe22442f882e71116134479f87cb10bd00561b6800d10da133c11f82b30086005400d801f0166020c79f8890803f0db4006886d099e08fc159887d0086046c184830b07760ff442f84f105c61f2c448400d8382003426d875e801b0704021811b001a08341dd84db013a21ec1f183c6801b070411f811b0a3e14642888309003e0054006830b0a4602f41fe8d2907ee13b41ff841301e601ec045857b12b6248c07380731a1d022e1b6822f11b6110c045898a845f0db411788c3063f0b9c8a1848121b509ee3fa84fe845f0db4272804306160c1c82a809d0ead0706117836d047e0acc199837309ca046c28f85190a220c241858523060e494405e808b07ee0b0c36585f3083613f43fa87f71d0639fc74283ab070a0dfc158886704f61c9438f82b70cc2394c6cd8e79085a15e41c481c11abd09ee1b6823f05660ccc27286cb09fa1fd473f827b063e14dc23b8456870b0b5c7df88c10e490dfe11f836d0832239a1b9c23f00860db44bf898712760b9c90984cf1e7e2342199c11b0a3e146428883090616148c2788083017a0ff218fc84d119d09ee4c1893f0b8a262a117c6d100860db41858307045e132c26884cf0ebe09ec276831f013a21ec20983d1094217c41bf8926863f0f8449f427b8996010c1b6811b06120054185801b07fa3a641b980b31e0e00041c2422f8da20db418f808309ca09ec3fa8e830665020e08d8043061a06b41dd820d05d608fc00f85230e2e208c278883b05a63a6429c8083045e0f0c89a427b80860db413d84fd07fe21ea199c36d09ca046c02183bb0142049c88782df1e7a246218fc6d106da046c28f85190a220c241858523017a0ff41fb84f109da0ffc18f83330fea3a0c23e8579015209d4461447da1e220a21e1c51f0a220f0c2f9414585d2051222ac2a31dd5106645888ef0793138c834437185ca1f2a18dcd870e26388a186c2eb041a3aa211fc0150a32010c11f821b0e66494476b811b001a0ad42d3864b1066069211fc563047e0db430980430c56139413d87f71d0a0c344c589870f7223bc18d84950f46246218dc04304360a72186c04306da158c11f862b09ca09ec3fa8e7f1d060c340d682eb04363b6a186c11b0a3e146428883090616148c05e83f707fa105c27684a106fe12d449282e720b6248213dc11b061613ec27e831f07fe48f43a3423f80860db431586ca83e7138c31441c9843a49220a2c2a31e55010e02184dd0ac6147c28881450bee3b020a2c0430a72137c0e483ff06da159427884ed093611f41bf84ff125624843fa82e701ce3da2021c043028a211c3db836d1b3a07241ff837c8087154402141458a3e14442fd80430c260724417836d1b3a0ffc27284fd0fea0c241858417061a3ca2021c30b060e0c6c28f85110bea136c1e88043047e148c0f9868306da04640a283c909de096c24e831f04f639da0a2c36d063607240f9875d02890c6e18d85110a4607cc341836d0a3e17d408d851906160c1c1b88211017a219c161849d1cf10c6e0f9875d06da36740e483ff06fa1fdc74284191152226c44f88a70cce0c6c78d441986da07241ff8d9d03e60df43ae87f71d0a147c28885f5001a006c20c888b124e104c1b8809f1ab624f220cc1f705b2252c81e897e83e70db40e4804308aa07cc11f836d08260514276849b06fd07ce1b684551b3a07241ff811b0a3e1464288830b0a460dc434f8643017a219c161848b083213fc0f9856f0fea1fdc73f8e8508ae1c9416c88968d3f0dc428f85110bea0844710430d86da367426f84ed09fa126c3fb837f1d0a0c322c4c2e7228515be49f88ab1a46236a2b2c4130391154620a81c88a6b087415a90748a5f1344752452b8422492225ac6130add11962d2870888af0b94834857b21a1111e1728f408833138c270896487e302a487a41c58e1e0b9c0e243c982360bb43a1856522e90c3e82781f6861b226c48d9077124d09ee223898511d619c44a741c982360c2420c83f701420c2c1f984f1061a48f4187836d0792179413d8475039225844b283cd89a2365a0e4c0e708ea36740e443c982360c244b4830708323f7c18583f309e20c3491e851f0a22256c4c185f5079a09d44bf430f82360c2418583f30832189428f851106160c1c25a83c90bea0c3c1e6d25101150c3e20c8625060e0c2c25a83c90a3e14442fa830f0dc21caa187c51f0a2217d4157864701150c3620c804306da0c341e6808907e2) (ReplayFast.packedGroup 6 0x4412015c00118f21c6c38a87c70f921dfc40887f1042606ec31286270bea33fa014c02719ba01ac6168359000231e40128d0b0ab614c42c0830102561c5438b8029191e015c7a586d1009a00b4130802b1d12042c67f87870f161a64349877f0a122e7c2e087f0805b009c66e8359000231e4012855b0a621c5c01680490d3a00e48828f191e2901260858699167500e60dd8581009a1b441ac800118f200942ad8531060204ac38a869d0d2a44143e387c90efe3c3440881430b82084c1188cff0c4a3b3a016c7150e2e2e7c34d8b3880571c6438a85470d0500a60bf8022804f008c01c8cf1004e00a467b8377070631d462d819b01f630b2014c023009200a4672836700d900a6011803919e2009c0008c790a6200a462d802b0efe203c3c0881700aa342c1ee8d0500960f040168c36809715640008c790a62160438d8715220e01342c3834b0c4a3f1c67f402d800231e429883a9077e33fc0df802c8053000463c8531004e00e467884c7097640742a48ef719fe0ea40258c37079e06fc0148781102e00b40bb404b804e3bdc02483c119ca0d9c61680611f4901260008c790a62009c01c8cf100aa342c01184c7097601240258c7500ea00ac62d901d0a923bdc08c83ce80eb1df43bf8e8b101e3d4c88d8c8f1a1204d42a682788057000463c802b0e321c540a1853b0462342437e8e2e809700e4678802700aa342c011800118f20d1422c850b093e40746848c5b22363b9429d404980d630b40248c751afe009c02a8d0b1012342477b911b07be0f044088c43203e30da024c027007233c41a2901707ba142c64783df1a0a0fb46218471186d009e01c8cf100aa342c0118ccd009601ac616810d19ee01240138c748093053c2ac800118f214f4017804900ea03ec62d84a30da2162c40787bd0efe0c747f6808f023230da0a7c559000231e429e802f0e2a1d643ad877f1022050c88d858b0462342436885fc80d701ac011404b999a008c0258cf706c601b6616806b832a3292025c03919e2404c011403980aa342c26082cb059e131423a804b199a00e463a846d088a01b4647829704e22ccc1af836119ee0dec616403980aa342c025803900a3060467b4039800231e4666802f00461c6438a85590dae0d7c0a78f251e12342462d880f04a6031c1e98039118a0702025c47500aa342c0008c79098213140c08cf70a620144880880d1d16012c63a846d1ea601b4647404b80aa0604028802300d6057c616804b191e05fe0bf8ca48097000463c8d0b19ee14c4880880d1d16156402581091f461eec62d415f80d63ee2028c0551a16060467b86d70ab2008c1b48365185a33941ee832907be341467f8c43069606144068c8f1d16079c028815e8303008c086c1971949015601181d1103231d402a8cf719e2008c0cd81031859015640c8c7500460744678810d185a0614647855d00aa06041b2835f19ca33341ee832907be341467f8c430b5e189c0f3881e8303206463a8023021a30b40c28c8f00aa000463c80610a62060419b8161101e09843bf81d30de2342429d81de8303008c40c8c7503a233c438a86d10dba342407f904d18b5043640c8c75004607440818cf0804732e40c08c2d03060a4411b8cf70046043466e8819056504360008c790a6200941ac8f4b021a203c678877f045d008e0008c79046e33dc29881830522008c65c8181185a342c2ac8239051633741ac8f4b0202041c4068c7518b63c5c0638fd1220908e611b80010302068a11bccb9030230b411b810d19e108de0c182391a161bcc11b4239801a32e40008c79030230b4012871b059e131411c86f91a1220e43be8e8b1f1e323c09a8eb08473003465c823903060a440c080010e361c64167823f04b22bf457988e904ce09a46478c750ae20d142938cdd0a860d5a148ccb90da20a4411b8d0b0daa08fc68442918da232e438a871719ee1b7c61d884b1a11060e148818319ba0a2e2be8181185a32e4080810d18ea0d14678418385220a2c67b818319490a2e65c8181185a0a2c159422f845e050a145c55b000231e42988181185a0d64148802319720a2c61d8f4b020e203462d8f17018e441421f80f28523098465c800118f20604616802505961c5c1678c8f051e0a3440c8cdd1d121e1c3bf8839021a3424678822f08b6050c7c5853119ed008e65c800118f20604616802505961c5c167802304c20a4414a8c8f051a03bc0358cdd1d121e1c3bf8839021a34246788f8b045e464467b429582d6008a148c2cb059e0a3c0348290804732e40c08c2d004601a41594023801a01140098cb90e36131c26084bb191e0a54685830719ba01ac01181d3057631d467885a10e1615341328cf71fa63332183cc8f0ad20a546858cb9000231e40c08c2d004a1c6438b810d19e20c1c68488390efa3a2c817900d18ea018c22d8c430d9e079c2b98d04860f1c5438b86ef10950a5664780451972000463c8181185a00941338f370f0e1dfc41c8d09060e01ac66e82951eb90c1e65c8181185a0ace0808c74852b3a341ab41818302329211fc7190e2a08fa11cc00118f21c6438a82310472342437c91b6847f150434142378e321c5c91b422f800231e438a82310472342437785fc83bf3ebc62d41998ae61c6438b88250d9e10fc19a8355065633da0c0c1df033233dc117818119e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d021bdc4ef06ef0bb40efc1df1df90dce2768f9c86db0bb485a413f835a04fa09cc13702721c5c17682d286d31c5416942f385e60b4a1b3c4c307ce11a2194c2f706510d962728d2286bf0a04054876686af13443c1431d854a0c721aacebf08fd0d162728f00856703941594335a21e435484d42c589120742138c4e5092a08e626884fa846f122c0e840b38722066c1c7401989ba047a005c35f05d20064059813902660ac412c82570472002c09a82370dda0d5a11cc0131da502ce00c82af0a4a0d7c17682e90a361b1c0058135016608de1628239046e36ea11cc2710472377a162cdfb0472370a059c0131751002e00c835f05d60ba417682af06ae02cc47a890b14a6002c009848f0e4e22cc48b85210a36144c31189050b5a18141c68e1481670d7c00c813902660ba444c82af04b20bac45982ed122e148428d8513016619f4311890506aa17d470f40b3856a0cd200cc2c506be0bb417582e9122e004c00e80f101ca236400980190166414c44642c586be0d941a2801d06be0ba400980f105d6006405982ed05b6146c29286c7058a242c46e886501520a8417a8d7c858b04d416280a91af236141388d72858b1c3c43f886110b21a6c162436585d20bac45988af0026007407880e505d20bac459829b05ea36ea18dc5ff06350d860e1877324050bf606f82fc86bf32947504357855e4a121aac9110b8e24121a5c3db1c0d0d1615a81350016004c0998d6725090bf609a813905f90cde1109298866b169c942433399723a82194c7151d410906039824086471b0441d420582163bba045c2ef035a081416982290456022c048809700410c760b28eea862b283c509869b139d0c4e6908995133a17144d0430b8616347c6e481071b410c2e1858d15020236aa185c0fd01f634ca184c15d13bd0c1e276833922310ace23c927c855b17c48b3427f8e1a13543e7425d881a13fa052d0dd07ee037c2ff8eca80572d744e884e504fe09743fc876d0fea39fc74182ad053238f455180f916d20b9c887909b20d6450c09280a10bfe1a3c5aa80df1f8a02941a0833916822cdc01184db073a124c039844d022e352c069802a84ff24141ff89d1080e2d0426d839d04fe2da438b82ed211613c430e80f90e821864551865905663e1404e8a4a855b2d744e882ad14960acc3238aa284ff0e7417384e507fe103459b827f024e450c0508b5509da0ce4343427f89ca3a0c3bc87f510aa426c2ff923d16aa09fc15dc48109f50ace27282e31a4602a471e81ab16821ddc74187990fea07b412e85ff07fe103459b839d247a2d5413f848121a10ab65ae84e513a249a45518e3d0ee63a0c74287f5042e097417d840705922d048b3912b013a16fc5b38e9b1e362bc43388b4a852b3c443b941df83be1d02148c4e103a1097612e84fe85171af435b80388503139471e427f899a2d2a13cc4e3099a1d347df426986721ed2133c6ad0cea08fc13441ff9f8610da045c1ad03fe3a7c04581d8814b138c26789d1080e13f43fb87d70fea39fc74183a90e1e241c48182e7024a443c84d906b0146029413380df01c202842ff868f0abe292c7e282c3011e0ce41cc8b370fa20ecc1db8315062619442e1906c84d313bc39e4267a21e1e6c820909a84cb13748608ee7042618ca130cbff024909762458b4a844f039c113423f8c3a186401c423984d209946f242379b86099c6db422f86aa1b5c7cb8f7c80eb145415382230a2e142c03a4213a57e24cc76085db0071077e2b98ec10b6601220e9c5b30aea00e20e8c4cd09f507061918099079506fe16787150002095c345419989ca2e4c27c403d807a3b34196854d0e5d00360068d4e832f003412e418d801a39820c4c00d1ad9060e0068a5a81b3003406c4181801a1b320bfc00d080505de0068ff882c3003433b415f801a34420a7c00d07f10536006860c828700347de412b801a3fa2086c00d2331042e00686be81ef003488140c7801a175a03ac00d22b901b60068f3a80d700343544057801a43aa02ac00d21c9014e00685d480a30034871404d801a3ce2025c00d1e5901260068ef8807300342934021801a0082016c4d109c620d2015cfa5023d00a626a865e804f3a8c8354025804a009c51a85c51479009e2e685c7160500965838a3f0b922c9a011c051004e33740008c790a6200a467883550046342c22086d70661008e0168d05004e33740148cf106aa008c38b8039029a323c0c6850b004a1b2413082810312042a012c02719ba00b4682802919e20d540008c79194a156c011843f1e6206540158025185900e61aa855b000231e429886d10de2162c684880f101a1dfc78b853b1f36014c62d8c751886031c14080630f0a03dc647843f030a4414616402d804e33740148cf106aa156c011871909821c5c262802d191e15dc01c8ea704fe061437886cf185a342421f91051eda201a01cc00d0e321c6c0138cdd005233c40168c8f1e5a0d542c080230532130438a84c51a1611a422086d717222e3c380867f0cc2153457c8b7f199a10ac2178ead04420ab4599402d86aa000463c853100b200b468591011eda3df2016c059000231e41aa855b0a6215cc0c686d1066e058440682611e2e0662014c02900d630b2014c02300521bdc0a68c8f004e33742ad800118f200941ac818d0a1615cc682802b2022) (q (ReplayFast.packedGroup 6 0xb243c843258fee09c450143058d1e0c0e06f814485ff086c399423f88ea09fa11cc619047d057e35886a70071002611c815f00120bfc4b6430186720e74209923a85ff123c4a2400982be00244b9894505fe238c0af83e285ff135406b843c8013057c43c815f00121794033400988aa057c49a894505fe0c04004897a86030c14181870f07d90bfe86085bf1dce198417f830506061f543ee83b908760224069801882bf08e4180815f07c2124c245891d064a115427a833908263962192c493091624741f0837709c61c3c23a82e70806037c07283ab11ed09fe869914683130ce439b87350bfe1a3c1fc415f8472057c245895482bf08e413f815f08810106020832508e200620afc00906ed024e04980990041032e2a0853f0e51002627884dd0e2a057c77390c10d56065c33a867b03be06242648429002e0024065809f00311106245895086ef122c24a894c84ff09fc11c84e50e1a13441bb877306060c143e887f509fa115c1408411091611044aa4457892a223c440848106da21ca220d1d901f2233221ec2ff060a19c47df8f1f087509fe13f823907c31204245894084ff08e423a84930916125413f84d106060c1438684e31fde13f213fc3ff04fe21bc48e894d1292101c2d2892d073a13b419c923d064312c41c78321021509fe208886e847308e41f0827f0e1e116213fc23907c21c3c13f843d0882115a21ec23907c211f4387843d0bca11fc22b84cd129221bc916910b117e3d9c47b447f887a17943878457099a25244a6886f0822053427f833f0fea13b41ce8f2888fb08e41f084e30e1e25441828303099a3fc2020c04110124194394443d89c61c3c1828303087a3fc21f0c3e1047110d617482d0885f087414e43e1928a10bc275870f05fe10d44b983e109d61f747418f0111fe21e43cd8f67118d10d6182830309aa402c17f830509aa10d2238cecd0e510b061f48472847309fc11c82c112e625644bd841989ba0992160c47104720b0426584cd083209944aa4419899a2542160c471047211f44c4888908ae1e8c160891321a20c8c20c447d88e21374132888f05fe0c04272845709f60b043fd90d10f9a02841b5892906720c1c01e8cba88e309fc11c89630856257a220c4cd128110ae26e8440847308e4215887888b3134422b442b82ba238c215894488af0c1418184e51fe108e6272823888ab10f44a284d3126910f626684cf125908e618183050e1a13443e787f7047110ae26a842a86ab13441aa87b884ff039c21e8301060a138422487e70ff213fc27d84d1099e09fc49689510bca21bc2088948888b13c4145444189e2099a21ec27f12890f861f086611dcd00f626e803d0032010488f832d0a921ca221cc6fd0e5510be43c80d702ba238a1f1c15d10f1055606b815484ff0c1418184e901ce0f8c13f87e90fce1dec09282c10fa613342698973126a17940338878885b3e947d7801885bb0d0403d40c385ba039406141a383460be40d041558cd60f82061c0a902aa030a215c2ff060a3efc3388f20883302a446a43ed89d61f4213fc4e9060a0c0c23d827f07d9100e182830309661dec09243f99f4e48f21f6c7e507c5029619c80a487cf1fa43bd916287c70c1418080e708910f8621c84a708790f7e08c871101b90d8e10c814b0b3e069a1acc15d14210d3e1ac8e51069e39721acc36306b2391a1eeca7717750ef61de8fc11dd10f4e10c837b828e3d0a0f9c4d703e50dde18183050f9d00a62458fbf0052211c25587b7046d0cce3188821213505060a08b1f17ae19c46014329841636e2184c4cf03e50bf604781ab0ea60dfa145c2ed09b2002a0b1c30915f5016602c8162851316cc8b441df8a8e16d401c400b8016077a133c00b06ed0996005837a847f002c1454205801608120e9c00b03a5084e005823e832f002c109418d801609920c4c00b04cd022e005808a80eb002c03a40478016011a0c0c00b032d05fe005818c82ef002c0c44161801637c206cc00b01b102ee00580ba82bf002c0c0414f801605fa0a6c00b02ed050e0058160826f002c0af41338016053a085c00b029903fe0058142818f002c08540bd8016031a036c00b00d901ae005806a80af002c02b405580160152029c00b00a5014600580508093002c0244039801600e2010c00b00410076144872a802703fc0848d1a801702f409981370016076408c8013003a49246528da901e23a846e282f501fa37f2131c2e51ad104e62e58802826b13941e840bd8422085c19485210a36144c09a8525017a0be417b83d307ba221c42c885d0e1a0b6409c83331d422234647826303ce219417e8eca87bb0bdc19483dd1d42225446985210a2608742fa915511950f7629285130a42146c05e82f701520f4e6218ea086670bdc19943d188221f0a1e3ce8305010f0e06f86448783136439743bf8c9616cc32643b3a2ce16fc3394035834a00d40cf43af8452427a195c70506561c2a1d5c3391f550586153816086cf12fc1b341bf8e3206fa0e6c0010399070626d81c085670b7c159435b86b6141a141c2c705050e3614d8432870b0ba422a410d85920432131c1e704c50e0e16e912281771c5405d42bd857a40da0b0c2ef02c1053e276814e831b05340c6408d8a7e02321bfc2d922ad035616f80d485a30874925410d85a20432145c4ef0516) (ReplayFast.packedGroup 6 0xc1403381c500de47645f741c580de0c140e281f3076603e427284d117ea10441e884fd14e61fd47418f0116b60e0e1068382876703e45fd41f3838a01bc18281f30766100c10b83050812139422183d1145110261828acf14da07b614080a905c606ac3bb8799246607b2201c2ed09a24abc20182fb24921022201c0e50f4614b42088fe087672b542218bf483e72b4c5f98bfb050202a4171841105da1ddc74187990fea3f2c5fb848714e206ac84a81ec838b01bc0f981c523b20eca1f1c0e503310f865ab815316310ee62458bd287671344175821505a22fe424a87a316b60e0e154927083e701bc0f9821d076613942688305050202a41718e8321a21fd424a84fd0706101c8ec897117690e0e1c183b3a3b22b521c1c38323b22fe21c1c30505021ccc07a80a90e1a4abc15a8a7316b60b640d580e5070636ea0f9c06f038b47645fd406f860a01bc0e28bed00ce057458a821b03e62b340d682eb253620f47df8bca8703185c18641f38436057458a879b0ee63a140f98beb0f72135c4b88bac83e71ccc5a980f5037a0a6c15a8dba838b01bc18281c503e608340d682eb07024a6c3fa83b2870306b45f9929b08221fd45e884fe83e70e0410b83b30fea3a0c1f683b30fea3a0c3cd87f71d0a134417481f305560a8c1dc8ad08767134427184fd046e10445e641f389c61fd43fb8e830f223a143cd82cd04462b3c546841105ae0ecc8498ab4838b138c0378305043607140d682eb027e0f8c268929b0fea07cc27e83ff081a0f8430b918116e50f8e10d813f05d606b45d9929b0fea0c220e2c06f060a0714268821b09c60f8c1f68e830ef21fd442a81f309fa0f8484d83ff081a17fc324864b0bd216945b943ed8f36480c54f43e389a2086c39983e10fea1fdc7418e7f1d0a1e6c8c1906b15a21ee406f868f028a2a321f0c1f304e225c45d841c5860a2b4c3cd8e830fea0c244b88bb28273051c74d81190e0d01be182813917da019c0e282151ece03d403741c594d60b64275830502ba2c5456683e1105a1e6c05481ab038a2fac5d6877304c6088433484151d0a17fc5a9872105d216fc21482f90c910f8653582d9060a057458a8acd03560714110843516a504e6182813907c2084418284e30272100c26883e107c60f441f684d117e2442c1388b550fee0a7474287b9162d0fb618284e307a213441f68b5507e21e8a1f6c30509c60f4415582330fea08dc5e643e389c629b420884fd0fea3a0c9018a4707da0f8a201c30507c23d9c07a8fa916b10f86271838109a20b9c1f083d1159e02a486883f189162f321f0ca29245a29b21c0cad3245a2fca09cc21d02710a5e0728b56827304e414b8299237d0a5e182829705ce0f841f8840309a20b64217849522160e02217c70f15a22d5c3cd80a903560e0a1f8c29905d20fc416c842915a209c415087f5003e2a32214c2e70e1e1e6c05481ab20921a3c8c743e187c228a21f8c2e705322fdc5388ad3054206ac3cd80a9126e2c6a14bc299060a1ccc17d80f505b60a5c2688dc5020a03941c0c38121a10a5e1828a7115a61e6c054836503561ddc5d98799082a169c4bc81ec8273002414b925103c618941738f6701ea0fc420184d105b2371407288f916ae12547138d5f005a1a4434b85c102710f8e5388a6f07c609c415182330fe910262688b5704e20abc3fb904315d9100e5fb910b16b10fc6523910b14dd0f8e5388a6f14720eae268877104e10a5e1d5829715a22b4c24a910b05ce13441388b851abe2a7c3fb80df0d1e3a140a283b98f722a3214bc30507560a5c07a8dc50f3603947418b5907722d5a14bc30507560b941f082e903560b943878305053a1e6c05487730eee41246c387990d1e202c0f48159052e087c0e281c305b22c6a1f0ca711bc20fc21dcc7f504e10eae15a8dfc86570514738838482a7102478040c796f60a8c0638153232d0b1681e8ebf05890c961589270860b0c942158304864b0c942728a02864b280c5048305064a0cac3fa842886571344182908b0bfe13c41718e830f2a049478080df139a1ba450382710fee3a143dc89bd08622dec0ac916e864b03e44d64305860a281450583e3135a427442a87b709d610ea182c305141249fc1924305864a282c10d897113d6280c26b83e109d61ccc3d28a0709f60c143fb904313790c961f189ad133206ac50582e7064a281484e8605109e214c765879901be07ac0ac8403135a282c4cc870f05d210c44de81c3043e0aa41464325864a08741f0432594160c945048a030bca27ac26784eb086a0cac3fa87a509f50cae1928a0914160f8c4d68a0306560ba44cc89bd05aa06ac173870f06c31eb410f843c865717944f584cf23f60ee2192c99907c626b45058325140a42744278e8503ee280a192c99907c626b450582e70e1e0cac4de8325139a08841b04325865626f450184d1086a0c92195ca0b07c626b44cc8a0309a20b640d584eb075610bc4e6910b140e09bc3fa883d09f63a9423a866106561c2c2d289dc84df0b9c3878e831cfe09bc3d6443d85521e4221dca03085308dc4fb440381ca27321fcc85501421de488743ed855608ca156c1ad04160ab21f1ca0b04223d9c1f04325940e1ee4742832487c3273407a8fa88773281c3d2830585ce43845c28d5f060a27321d5c2b10546281c88589cc86ef))) (q (q (ReplayFast.packedGroup 6 0x27fa105c1ad041607621e7d1731c210f2e1e5912d079d0fe63338436849b000412643f19a8a0d6c3fe8e4287db29e470d43e18c82106a1e2c40d080e2df21cac4b7084a1a12019cee900660e521d2c49309162e221bac0d700510d3e1a78554809b01347bb421984322e8a1b5d28f0afd0d964028e1086bf06b41058ba2868700cc00c4337868605bc2bf409181ba0084048801884ff3d9413f4297812e05240f04253897a1ed2127c0910981083e2f68688837312542458be4818b1334062410589da1ed4865846882030fe40c440fd95922abc188836a81b306b410781d88193126400540c5899e2eaa04fc9f1080a2852040c29b066d002e20b8188800f01bc00585e509ba414406c8df7001e03cc7738ec1018a46fc08c800707fe085408085bf0e2a0c1492482af049e06a4040809f23b200c41ba84e501fa0322080cee700ae1bec308864a81b301bc0058ee7018a46fc00c825309ba414410a82eb1d8216fc2f28715060a49249289121093a0b4c0d491d906ea139406c80c8818b01bc00580c502020412062c06f0016087426e8ee720a2006487380c5020b127410e83a51c3503f624e84950f25001e0058007237e08549249251055e47641ba925101f903261f081050d1e1852003c06f0016179426e9051000e37dc7608ee7060a3fdc0dc82970e2a0874924824f01910a5e1b28bea849f0bd415790228193087492492890d92127406441b9800e01bc005810189ba3b048fd8f7b043a031207ec2150969001e037801900163b9c07e849d000e46fc1298215249204048ec83748203085492480f50201041658c8bf914de2d5c5d8822105aa1c3c173808f2049040606c82971b8903f6005800705d60b4206cc4951c35032636d863f1c2102de008800501b9001e0378019016e002c77384dd20a2439c1829249018a4764003815d06e9001e037800b003202dc9248ee709ba414487380c51d8212748ec86c92242174c2f28715060a0d9406c86db05ea094c06482d30372001c06e40d98b5218fc5e78e0a818b492415a85a70a6a3d0c0cf8ffb0e12192c1c5849a816f0874005c00b060a0fb4005806f016e006426e830523f63b049288733056a019c7bd80d9029a0f142cc8101033e093c0b7857700fe4962005c06f09ba3b047738547016e0064182806705ee0be438a82111fee007400580c5093a0e948168db31c6e03d407e8dd2818b006404491fb018a10445fa8acf179a0fc417380a908e10316272835f15822a3456a84cd046e122c06b82e70ff636b40cc87650189002e03784dd05ee002a05bc0b7020a0c141f6c4b500cd02de10880b6870f17fc25e437597de2fac58a824516a5041692880b781a601bc18280b705d20bdc17a80f500ce0dd424e8dfd1b8a041470d437589ca47ec0808411162e2d541f883868203139407a84551d061fd46fe8dc5020a13fa06cc4e5085e115474187f509a613f205bc11900de0c1406c8101081202da127c411081a2e3205bc4dd00160dd408c849d074a3b9c6b580b706ea0e9424e84b509fe0be43fa8e371d060a0456a849f07da093c3c840b7882202dc5fa8bcd05ce11c626690d08813137438a91fb1d8205342f58ee70bb2032406e8ee9000e020c2c781b908260b4c24d902105561442064c01701924062080c0d900de13740058119060a04041ba84e5085e12741d284d309f210243fa8e8308e2023c6b54101860a10bc06c806f09ba002c08c871523f63b040338ee709a608ec2728409031a16dc16980c920420374155808300662ee455b84fd0fea1fec741876508e2023c6a980c58202031206cc06f02320c14895850901b200cc5dc849d074a072c6ac449f95a20a84546437597de2fa49168acc81b301bc26e800b2256142408c830503960dd406e801101b10dd61d2842f02ba468427284d309f21fd4741828115aa0fb4151879081b301bc89584dd001614240e583a5093a0c1408c80d901ba032451591c706e910be24f842f17d10dd66ac8ee705f6492486f81850d92188c70c8d8112ee0dd206cc0d9234206bc1b441cb89ba1c547608ee70a8e176c0e587c1003a093c344451180d6493c1494509842e492a005c4f10015141e85d8f7b0e510e963b78fff17d50cee33c80510216164c92c833b1ebe016c1f98019074a036227ac66b0dd51106044844083ab075400c44d3899a133c5d044c1812e008225fc66b01ae41f20e3c08f0b92071a25dc5ed0bb600e225ac76f16390a1675482850cb64232199c583066511c61408ab48007000c23844b389a213f475f90768957086495c436595a229bc1b28bb086eb2b54568869b06e9128627287550501127e20891e288ff051c38342558e323bb2004c00904a911f600487da88e300243f6445980123c3222bc0090fd5000e004800287db0fb45ad8ad505be44c222ace3d1e022a7a053c4d50ce2029a1bfc1ab06fd09b6039826c888301cc94e440fa21e347405f40c380e6103c061413f841e04fa1bcc5cd011e211442387d90f6e0de41db443d994a0b4a192c20d064910ee75f8fca885f10442038bae88530b5c6b0440988121044536440994e628a41b88a6c8807086c09e41f380120b643fa87f71cfe3a140f9909a8767002416c82e709a213f470987f50fee39fc74281f3a0d63a94392864f0abe14cc2e08802838b02742c6406f838a) (ReplayFast.packedGroup 6 0x43a20edcf7503630fbc412881b21d1066e31e917105f5064e24a848b174d05fe0d891a281ef0bb411c409785d2095203bc0f7042e01dc31d86350a76066c0c9903e80ef0a5c07b860f042e13b403b800103ae052c326817f07ae108c7ea4077852e085c92480f70c1e49fc8ec813d11420abc04b80bd0c6e073c38c8e110a7601dc32d859480ef04f442b85fd0a9e08b403b824e812f025c924860f24fe13b431e864d03b6105c1eb82c9023a17f419384c90aa615ba14bc217249203dc09e8d5d06ce105c31b9159052e47c41ca84a305b90d9e1e78d8681ef085c276813d08d238cc07b856b2492188c2d681b10b660e8c19c81db21820fd40a3827987fe117a07bc4691eea38cc10b813d04f20d9c77390c103ae03dc0cf82af0d110d9e09e821708d249242b8827903de0d9c0a3845e8ae31044203817d0056442c5e1445f90ae14641b14367842e18f47ba813d2492209471984ed03b606c4311811d08be161470883670aca11d4054858e84f313b46ae8f75249220947198ffb04f23b9c86081d30ae2051c344457180323b9c0ec819f05923bcc3ff817084f338cc0f7827903ba063c7f54469842e3c0c27682ed0e821a3c30e861901760bec15785710e2e04f4234811d1c220f5c26488570a32113c70d458588360f5c03b8ec5049d15c6208840700561614272815288d3085c1768d5d09da18743a08619017604f42b8841b0716215c28c8e1a82e311bc2348f570729022e106856702e2022a026c56702ce01322dcc4ed05d606b42bd84c90b8202c41f580ff0b720c322e0c4ed0776159c30f88491eb211ca2dcd2ab0b6b3b549488472877b106c1de4519892a14622abc7170aad16ae26784cd174d16862458b4c8a33128428c456d8a7e47d219ec33d0ada11ba2c9c4ef0e89163e20384110aca2e945e184cd05ca43421eec7a3168d0f3620380a112e20f741e28d8b079905260a4921c8b0713fc3b480be8abb1044203817d168243845e1451188461b1a255c7a315510e1e0dc8105070e3b2a1e9c55d00310a3642b868f07a60d8c2038511051a43841288a9a851b160c5d5422b89560a34115817e8b170ce475943af81da0eba2c2cb071512110c581458396120dd45e4436389420d8a2a7c407081a362c1e28b3121c22de223fc81b04d100de01b870a86f716ac384837b0e121c2c23f854f1e8515c61e78d94806f0e3c01b83968a8310445e04037806e406a28dc06500b606921a7c48b170509e677081e0827b04f4260827d027a085c26e81971dce19d426090c1126644ac8fd927f06da106c13c86fd0df249a417d82c90bb6137438a8ba3069e28ac6868d8f01210d3e2768f35067e04cc26192630ae211ca13cc13d09ba065c2608219856a2ef209ec13d0436092c10c82b108060b2409c424b89da12642d284170672192c32684b10c1e02f210cc13d04360bfc1b682b5237e0bec16489710b4e08641a7807b00be12ac23f847504f21034125836389fe1fd474184e51e022a1454e8375154d092e206885704950d3e4b885a704320d8c0d2832708fe3b2423a834f04f3215c28d8407078a0f7457b827916e1146e25087a31531092e272824b050111fe7a7858485970e74276918509b60ad417d82c905962e8c76280dc86170464185442f8d620dba1e5c45d03ba07bc2f9851d02650dbe2dc8622827b0dbc1588217027a046423f413d86de085c09e82c91d350ef6402830a86cf13b409983671d8a146c1fa415f82be1c221b7d25106de461426d809d09da0e7405b8461060e008c1e584c9077a108c1ca8e49007e10bc10b8faf067e117c1fe446194562ee406e436fa4a20dba22ec1dd0a9607621b7c36f042e1cca1b7c21706de12641b2c41b06c90dbe10b82b505f60b2c1b6858b023a04642a086a7012e0bec16582c706de118416e909f08ba093c02d807708364372230c6b109da118402e84c900f60e8c2d592bb02bd0dbe1b7870b1802069a1b7c74b06dd150627687050e12160c2a0881b0d16108c7ba868d06960d922c5c2fb05920db40ee81d903de152c2f9851d07461a2c161870b0e0a28ac0c9836f07be1d2a2c3c41b0a75160e382870921a63c2c8f2457f84aa10ba2b1c57b09da1a342b1802305a515f60b880ef1f5915ee262865d05a515e6263923d004515d626884cf15790b7613482dd0f6915c678981a48adf108c32e91c70071159620884071571158e32e846908da0d0476a43c7878e1fd2255c59f0955157605b8ed28ab710141b84555871e00dc1cb455189de42ba2a6c64b0c92164405e453d9d8a03fa25bc495178d05de26c8176841f12dc211872b041e3b021f9c39d082a0fca29dce111b0e02e469843218932105427683390b4a0c8418045399d0639fc29bd10f23ae426a083ce351b62041c6a44531873a0fcc7c28212812b1954239404d809a025401045278a860cb2179c717035a0bca292ca1b13fa0dd44e1452380c63b4a290c41b100a399228fc4e5224d0f2e26d809d073a0f2a28dc341049d14362ed850d0e5114662458ac682fb10440be451381de03b40104511978a2c141ba8ba68a1312544f844c189ba1ac40cb448993a612244e544bd8916280225ac48b13fd127e7938e7688e312dc8034455891612544fe40299402271c06b8a1f140200a44e3442f8bde177401c404d809a0082204c4d1099a)) (q (ReplayFast.packedGroup 6 0xbe16a82a10cd6035c0aa86e70dd6091c08b802f062e0c442ac8d64831f128c869418b81ca1334296417f931a26a40bf89b6830f122c5f04185896641dc2e684ad1e09060624a85aa82ff138c2594179892609b426787630eca1f5c3fd908482eb1fdc86687fa82cf122c5d5414b94fe171454140f1978607dc5e440bb93de27d430289a881670e9c0db40af80623ec203cc157007e00ec00c403180620d0a026c4ed208d00a60cf900303490076014820d05d60bec026801d0052083430b830d05d602cc17d401d80520e0c014820d05d60bec03c80bb003a3bcc057401d8052028407c820d05d606b400e835f01e203fc5ec814b25564844173929121a211d42b140bba4a200a203cc02901f2083417581ad003a0eec30f925100f2066c40984bb17b2059c05d4079803a00a407c81ad05d60eec30f925100f22f640a58167805200741dd85ff1d5611d42488489014a0ffc17041519b1a27c20a5ca1d143e0eac4e3411d892a2872048ca1f13aa442c50d40858f46275a014d26f0122086c00e927f02960074048927f0812047410d8029010a0ad4172815104a20bec713868f0bfe2e1486880df01420c6c6bb8fc482a3024410d801d049616f209cc5ff23a102164da89ab06ea2692031c4a309da3d9420b80850af248f48e8896900c6130c160411da3b2024206cc51f05ce0b8c4db40cda2560bdc86081cb03a902f6302818a8177275c25e87a28123024405d82172492206c93784ed003a052c38a820f0a1a137477382c121be0122048c21724de0b2c15a80bb042e28ac5dc926f017a137404881970b32146a05ec0bb24de118415a8217249202f424c837a817b206c68683bc817704e405d821724de047419c83070272492400e814b0e2a083c2868ee721be497431180bd01b2033205dd26f09da085c00e82ed0e821d0c35e86190176052e29285fd1e4e389209cc11d042e492415a827d093213041bd411d823a44ac00e813924de052624884a30a4a17f424f4139823a085c15a82fb059204e4165411d803a0474248813d900a106c2518e64823b106c10b924906da0ad417d82c9023a0524276915900f60d047598ef507ee10bc239411d842e0ad417d82c9174604e400e836d09ca0b6c402841b1b3216f427c87f51d06049406f830b09da0f2c1ca811d0982121208ec3cb03ba176c0c64107942e427450f40fb881627ea07bc6bb2559036627683f71a520b0c7e2838b098e0d2a05ec33909da47442c58ef506dd026e50c840513e9007600e926905d6026c1c080b3a27206b40bc816701b249ec12792ab0179026e059801d24d20136175820d035a026c0269185013a082c0008edd01fd013610681ad01361fbc17583bb0ace01342bb8179255605fc01c40af816202bc93482eb041a06b40cd824902a23dac0c040b3803a02cc05880a101f2083493482eb035a04f492482af0af60d7c07f92ab01e203dc038818f030a01ec105830d01122094346885708ea15742c140f1835a0bac2bd871509ba03c41b440f7803a0bac0d680b306be03fc955820d249249a4157857b016203e4276813d087e03dc1a3833901f60c340b48179030e4a442da927b1aae0b4c67b8cdd1a1601e46b785f31a1214a4369833081f70ce41f28ffd026e168c0a540f7803a08341b240f187d216e203cc7152182137403c40b3803a03e4106926905d606b409e8329055e15ec05983390b8210f2059c01d0ace49a410681850b0d01de6c080b91a55007603b801d042e461404e8461055e3fac74d4077803a0c1c10b813d0165007610b926d042e01dc0788f4d0039033686085ed1dce0ce49249099019a0e2434492390cae3f141e981cf03ae0b4c17a81a6819b430419c84ed04a61a3407d8175019a02ec0e6859b05ea069200ec217249201dc84c813d0ae200742768e1107b2117c38a84dd041e132200ec13d00ee426410b924901e2474416184c30972131c1d180f71dce00741c592390d19007686085ed1dce35740e781d701f60e240d3868905ea007207dc33909da094c34681750176166c0d040f78ae203dc42b836281ef0ce423a825301be0e1a078c217249201dc84c813d01ee49fc07883cd08bd03c607b927f042e492403b813d04f214ec1b3803101e103de10b836481e349d403d40b389460fb203fc51108dd01e600e84ba80ef085c03b83ef09da04f492480fb00b6041c03c80b301ee183c2d4928b0bce02f42118a2b01e211fc03f847308ea063c146407f9e0e01fc0ec40f780b649241f784ed1eea209407b82fb10360b2409c847300fe0e5207bc18f055e06440bf81ef0c46437c77340b380b60fac1f783e509da0bb43a080f705f606442a480b3089e155c08e8f0708b9064602d9242820f01dc68680fb80ee085c9248ffd07ca04f407d82fb034a067416482ed027215ac2a2926b08c206442d491df0c4611d428688570aba041a0c8c81b07de06c425184230f6903ee03b821724923ff41f783e501f6052c2b581910b4603dc0bf85a90c45052e1c98827034103ee03b821724920fac1f284ed027a052c0c881db23b218d42cf810b0c7a078421181190992206c265854f01f5076e0a5856b00ee085c92483e5027a20142d6856d0232206c07dcdb11ba203ec6a4414b80ee085c9248ffd07de0f9409e81a1029603dc0ed864d02160bd440d81cd0cb6) (ReplayFast.packedGroup 6 0xb943988e271d0e02ea004c00323b200244fa81671d0d00260018009009311d4249848b03ba27a2004c009030a000c27184fb0fea3a1c4f9804900ad00260c280030012066c23a84930916077617284e309421e6c1ff877916e206ee42a818883373a1c004c6250012122c4f44009834e0b6443582e509c61b4421f825109f6389c01687f50fee181c3048e831d0a27a4297866300120a320c2d1d90006066c00181931d0e0b94271800323b206144f8850913e6064412884fb218217fc34787f500c608e20c2c185033727d425b8e86830b066c0dd819309c606120ddc2d909c627c416289e88337138c00e81a714ba12540c2c78909f505fe35a8184827305d413d40fd86da031201ecbc104ca2f0a001c4cf007a000c1ff8405080e03f40dd8139100a26c40bf804e827303f4001840707fe00f42678139136a41dc8ec8e85033626da09cc0fd0376000c20383ff007a133c09c91d905ba05f40bfc83d108e3a0c3db817e827303f4001840708020ffc01e84cf05ca07744f284b50271077627182d920ee173441e802d1cfe11d400585bc830b0aac232417f89ca0b8c093812509f6028406f828882f302ac09c40fd8006101c202840107fe133c00e898d132626748ec89a305ca265c24581388157138c398820e800700f42678003015605fc07e808f030a2b842e482e102f22b94557836d15d20c243fd875109da0ce40ee862e85c32b8426784951f9620043fb887501421f5c2ff83b707320b0a0c2c4cf030903f60bf80ab007a03f44da417f8156000c00e803d099e10fc4c68a2d1462224c2e2817f145e0db451984e3061235843fa87f7056e3a0c7428e311c263c6c32786010c06289c3368459051b20ac90186a482ff3f2c3fb8e851e36199c51340ab800600f426784a10155032624a848b14c902ae055801d062603241b68a19143e268c27287c28193133c06480fd142e286c50f849510ea17fc2c987a313a903f627284b2819300744d0899f1f961fdc7428f1b0cce265a055c01d099e138c1b884fd0fee3a14250804f942e41dc4ce4003803a00f42678003009e02ac1b680c915d20b041bc8a32819302ac01e801d0006013c27183090fea1fdc7418e85019241dc10e92491e022a9a064c3090fea138c7418f01086a288a055c003003a00f405591d9051a1584160404fa3b2013a055c003003a00f426784e309fa1fdc74280ab092a00f400e80030e62013c27184cf09fa1fd43fb8e85015603243fd87cd095205d4197833901f9032673f90331462288c85082e914420a8c00f40ab95ca41dc517404f82fe26d2001c4cf00060db402784a1097a133c27182e509fa1fd473f80c90b79013e26784a1007a007400184ff0fea3a0c2728f01086a264425489d48007133c001851908a9000e8ec84cf094213fc3fb8e850fbe1fd473f8e83003a00f426784e505ba094484d868f0f46157c303809105c212a450d888519fa443c34880df009e03844ff80ab028a000c4e242e19342267c8508cfd0606263a048c09120ee264216eca1f20ee268a165c48b092a2b1a160cae920ee28ca14bc33902e90a4627284cf1e02076c2148a84851b1254573428988ea44a213cc5e322ed094e3d18aa6849f1e8c5b7423f8b8a17245274049867e05d201ec23f009200f400e91fb2182015c2ef80790c1e015c35885910a6a0cdc216424981be02842ff811a847f00f453c8049007a1064267823f02fa138c27d87f52182128c11c423f807a43042518e6507c2386a11cc4ed02ea452c19f842300a9012601e8419099e01240ef83a50ab608b6249848b1555077e249834e8093012401e801d083614840c6c4ed0e2a13748608ee7047619d40ef818d089a39f2024c03d14f2012209ec401080a12545cd4049827a00f601e8049006f105c01b40d989422b2a024c03d09320ce427684b10e2a00748fd84dd21823b9c11d818d03be0a242648bb91e8a0e5201ec41901b2105c024803d09e6083e23a81b9014a0b9c080403d8672133c27284fb0fea05d426784190092101c27284fb0ff21d3c3b687f70fbe1e7c06c801d082e18944d18a1d136e0b8c5c290d1007a013c4e3802f1401012619c8419099e01241be820b0371012606c84171cca13748608ee7007a174c86f80490ba2018a06cc4cf01b2083c1ff8405080e027c4d8849505ca04e2107c33901b2133c0f7420b8fea05d673f8e8309da3ca48c1817520d507be27184fd0fea3a0c2768f2916ee460c0bac4c30785036620c81b9083207bc00e833909da133c27f80d904162b8c51985c9011e43047738f8d02e9082e26784a081b307bc26780d921823b9c05082890c6507be203809a83c31724047883683bb17fc0ba41db8f462a8a0bec3c513cd027e0be809e807700ec28341d588ee0a420e7c71d00dd01662b48058839b0ba479741cb88f6173a0dbc01d000d0656177831c80eb0bbc03a40098a6600220c6c057031900de24c83390b4a0e3c2aa832d0a9247bc01b81950c9906c67408188834f00744ca419b89ca213c3b987f720d6426c8c1910f09f61a3c2ff80df014208fa0cbc2e7032d00f686085d30bbe13748288ee709da00f419d4197867213b47418e7f024e049405080df23a23bd42ff921b08e504e68688e27014204e20c8c4951c4d0556028872a822f133c2668ba48007055418c83170005)))) (q (q (q (ReplayFast.packedGroup 6 0x50c37280db004209640d9824c8007000c92880fd003a013c017800309ca0434031811d0822139400e802f1f961fd47418f0101823f2c3fb8e850fea3a0c272801d009e00bc001832314be032c0784063805e000c03189f50a121e8c19189c8818303dc5a383d10181047652e8bc707a210645e2410d97862efc0c2849509a21e8c1918b4081fb00bc0278193023a04341ff8411100a366407e410d809e043208ec10d07fe201408b80fc821b047427f40c99d7e07da060c4191689013e02780c1000615440be8617042a3d32027c00324a2013c06080030aa200bc0c98123021a133406441239b320542086c3ff0a9e03f6173817881df085407740c180060bac16880c081ef3c0452140c18006154410a802f018212dc27284ff01df1fd47418f0124922d1a064c5ab22162cf2060c0c110ae430401781490fea064c27f40c181824304271823309f9030627184fd0fea3a0c00e8625005e000c0f1804f1e022d1447983b3148502ae14f82d50442035c923409f8142482202cc2af0c8d00be27284cf00b2101c27e87fb0ea21d943fb87d7005e13bc00190af013e0304001801d005e016404f836d09ca133c20384fd0fea3a0c7808323149a106427284cf080e13f43fa8e831e021fdc742823f149e1c7c3338a44813f13bc85784cf09ca101c27e832301f9016601780030156101427284ef099e0db4857809f00b22272055c02f09ca133c27e87f51d063c0405584b308323c0c4ea40ab803a3c0c4c840599e0603f2017c0c9005d013e7b38002805f00bc055804f080e1fd474184e51e021fec3a887650fee1f5c017801d099e047402c80fd0182294202cc003003a047427287f51d063c0406580588183023c2e483b7018218bc1cc80a10bfe0b0a065c4ed09ba1c541758211055205940f780f70d86063c09180ef15ae39f42fb80cb0a96067a077c6c302ca36e41019209021a3ecc077845b08ce15241c78028824707bc0b2819701420f94091820101be38b20cbc16509da080c90483d71c39063e394861b00a200e4065908280b3101c00e81e30bf202440a58e6d08360d1c19c8e5f00b205946f6414b829612cc2e48c0c825739fc835868f213617fc741910f0142460c06f81dc823b1fd473f906b0d1e426c2ff8e83221e02848c180df031e05d2027c02f0fea013c27283ff0136065c402404f80060bac02787150fea3a0c2728f01099e06d408e8a1d13ae0844154816501ee07bc34786c303f203b4077828705a604ac0d980cb004200c40d241f982ca1fe43a78431138e0a84373866b140107be0b290b1051e037c11e8282836b3a0c73f9183221e426c83580df014217fc34781ef031f0b0c19c818e809f1fdc74287f51cfe3a0c00e85f905ba013c1899183221e426c835840501be02842ff868f1cda0b0c1ea8fc4805f00bc064d251000500be10787f90e9e000c10a802f07fe101c06484dd1d821cac8df8661053208cc08e8a1d0c2e1bac2c0864a8193000c10a82eb0fee3a143fa8e7f1d06007416e8335253607e40da86490c9614fc2fd402f8fea3a0c2728f010fee1f5c00e84cf000600bc06484dd1d821cac8df85bf0bbe08e411d8a51011e0edc1cc82af009908ee10a92488193000c10a87f51d061394780801d0192492404840c9800608543fa8e8309ca3c043fb8e85003a0b9c7b380c9092a05d47b28e1a81232dbc2598a50805f000c10a87f51d06139478087f90e9e1db43fb87df0f3e189400e80910472047450e89d713460a744e3802f140108e626e8ec104671fd40a4c2391eca05d2048c003042a1fdc74287f5003a024416e82330546052429285fd1e4e105c737420f89ca133c27d84fd080e11520fdc4dd218208ec0aa40c9899e032483b8b6a83e7303c83b8a80822704f4597402f8542035c01780e30225077613f8174834f0a9c80440ab89ca133c055914909f61254605418d89161254587413da0ee2a043dc8a408093139402440fd8fea3a0c780802a8193032407e40ab89ca133c27d84fd07fe02ac09e4181854649a20bfd29b20c103f61f18a4c80ab12640bf40498916140a01ec67d232644dc15880550b4e1ac4381400b81ca2752004c2e50e1e07ea001c0091b4e000c00e8009144a26a40058ab90aca00f455f836d15763f2c3fb8e8503ee106455e403d800600244d4800b0aca2ae400e8a2509c60f4427e8abd0fea3a0c73f910f230641ac84d80a101be1a3c2ff82c303de434c1ea818d1ec9002e00180090016476455f400b800600240058ab309161e8c21a8a9a8017138c3128003003a002451288b91576125427d87f503e605d455e8f6509ba08e476040098012134426580030016012401e806301fa104425284cb02ce09943df8bc682cf104426884a50f7e2f12031c4cb17b209944fa40499b3248b408b400b8012002c8ec80c48017000c0048d99099a129400e82e5001629640d5879b0152215c3bb904904c6015c3cc868f0bfe164419f836a801700240c080091b32000c00e8009009206ac17284cd094a1e6c0548e830ef2412413187f510aa1a3c2ff84ff081a2dc4031800a8093133452c400980060024024816706da2f0c4fa819b882212820b3c1670336125404f84a083373a1c0b34185807a13745e0416793e227bc4fa8167085627ca0b3c1a7017707dc42387b704e1012600480030092) (ReplayFast.packedGroup 6 0xdda08bc1412159044e237847103a63b02085c12f02621eb207ec41f07f103de8f3879a81db16742f1864c819b042c2a6408b8f3647e41bf402581160314176800300de009400780cd01da458c1688e830fea0472076c0e7090203b442040cd89020332076c4a709a2044c5e2403b818a10ac01d40c7893a374a01dc003000e120401280c5001e03d4073803b018e374c066829b1b9a1bdc11a40cd968a27242688e8701f22a6a063c481007603b407587a309a22f1201dcaeb107e2c1a012c0250546031407e86af0076031c06692888077031435780fd001e0314012803b023a045c3fa8e8322860b8c87880a10fee3a1438b80f701f22af455c80bb1449045e00681810cc2045a08ec481012213fc268854117b1045e3fa87f71d063a148a182b705c615d43918abc81fb48140624025804a022e21580c4804b0314007800301de01bc01284d117821abc07384a7090213845ec8167082215d427f883b0fea1a3c74840258d5e02443fb8e850fea3a0c38b878300c643c415b80a101ee00942958abc804b1c941aa802501162a2207bcbc5177e2aec0fb808b14b903be8ec80c58006003c0778bb501ee120406283dc81ef000c00780ef018a2ed41748063157e0aa475d40ef81de03dc07e80c1090236642c4841121b503f608b80c081df03f406280ee82270b7c34e8efa81fb03bc26684a7001e000c269848101ce0b9c77d86a303922cf2077c151001e000c5da8091090213844fa8e8701de2afa07bc003000d03b65a183551689036607382e70331027e07486a31d29024627082ba8077000c037400f8122003c215809f000601bc01d800f099e120420384e109f21fdc742878f0fea3a0c8b58783057e0adc07c80fd038e3584518403b801e10ac00780f9001e00ec8ec81b701da133c0db8481080e138427c87f71d0a1fd4741916b0f060adc35780d904a503b600784cf0902101c27084f90fea3a0c8b586af0522094a01dc00f01f200ec00791d9099e06dc240840709c213e43fb8e850fbe1fd4741916b0f060adc06c825300362b2206cc4cf1ac21c8c0ed80cb8cc2003201dc00f05da1c5c001803b035a08341798621050a20ea01dd1d9099e06dc240840709c213e43fb8e850fbe1fd4741916b0f060adc0658ae5152a00ec56440cb9ac22a448508ade818f3b9c34090c116f60a742db81fb0c720812048c00f00060c1421591d901f2024204fd1d9001d0036178871704460b4c0d791c70546489c063800d028a01a4775409189c2133c3c18063056e26d46b089b0807719ac135401b84460a940a3825712d64162007c0030246001c0c7800f003600ec267848109c2101c27c87f70fbe02448fd8ee702261984928826b01b10246267848109c2101c27c87f71d0a1e3c0a58783057e0adc3928a83038e303201dc01b099e000c003848109c2003c20384f90fee3a140c7803b23f6006c0018007031e003c20384cf0902138427c87f71d0a00ec77380570b221454285851700f20ad410e90830a6a05bc02580311e9a01ea01dc48109c2133c06587a3042a1ccc048401b813e00ec2678003000e003c0c780f700360474267848109c2101c27c87f70f1e1e0c3d182bf056e071c528401b855e1c540e681a905d2133c24084e1080e13e43fb878f0fea1f8c741916b0f06039c15b80ed038e29a400d8a3281db039c17484e101da2f8400dc211003607ba07bc48109c2101c00185f90296050a04fc03b099e000c0038481001e101c0c7809f093a43047328641053a03dc15791be813f120420384cf09c213e43fb8e850fea3a0c06587a321e2024404dc0a1219100ee0018007001e063c04d809f099e120420384e109f21fd47418113007603d4240916b030a08442554113899e1204270840709f21fdc3c78a41165207843c1403b899e120420384e109f21fe43b68113054204f415484cf0902138420384f90ff21db43fb878f0fea3a0c8b5878301ce043415f82b7022a034c0e38071003228cc01d8211217d04f6154848101da039c086821102ca04540698071003200ec0ce4113899e1204270840709f21fdc3c78a811816172404782d50a021e0a04fc003000e12040e480f5093a039c6e9409b899e1204270840709f21fdc74281f302260a8404f82a9013617e40a58e3a8137087404d409f89c2133c42080908137133c24084e1080e13e43fb8e85027a1fd474180cb049e43c40b290a2801f063c001800709021384267800f0136271c8fd874d05b9026e0c78003000e120427084cf09f61fdc3ef8e8505ba3b9c330826b1401003e2678193001e271c001800709c2120404d84f70fea1f8c0428a0101ce018c88e89b70d1e0652007c1931432063c4d185c901362874001800709c2120426784f70ff21db43fb878f0fea3a0c2548a1f05aa0a840be8089001e37dc83d89b70422021407990f10552027a0c9c4cf0006001c24081c90109063e0018007250203d410b818581ce37120bec01902f3034c086415180060304003414980560f244d34143893a39d2091c003000e133c060411d96d221045fa410d89024982065c4cf019503f6516907715c103de2408063095503c634e8dd681db018c57140db8c724302065c06305810306173878280eb169c384406385c61e0a027c40b09fd00be35a82ef054e01d41119193034e15f46ab803901da)) (q (ReplayFast.packedGroup 6 0x464c2ff821d00e9010e05482e321363d24021400b80b6002c171804b019602bc26884cd00aa48b45f340cb88ea000c27284bd0b7a0c1c2098100815f11d417184e51c7a12840cd877907fe077c0dd81868097000c005805b05c6012c26684090196033a025c00b00b6000c26d801d05c6139474390d109f62e1405087f501be0c1c73f8023020e012c057808503560b64137814880b7000c0b3800b05c6030c02d84cd0196033c4fd8a0113fa276c302840b0665033e2728e3d1d061fd427f840d08222e0a065c4e5060e0c0405085ff024e3a0c3bc87f510aa13fc84d8a0108222f82061c00305c6139423a845514f206e471e84130361016e00181670e2a136c005801d05c613947438b8521a213ec06f87f5009639fc042909d04a2052434d8a148017000c78184ef05160db4157800309b613bc38b801d09ca002c268839d0992108c02d8a791d0e13ec3fb8e85015e07dc75289fb0cce2852057c7a31321002e00184db09de1c5c1ce84c90846016c53c800b099a01542048b4f01862e1a005c2e31d0e002c5c2405b89de1c5c26d839d1d8a0c1c18083390826187430c82130a620464049825f00b6058203ac6490c961644029405589a213345ef403b8672477c2938396803f1794077400d801a00ec02a8a910bca2a54268801f151a03040ed401f801a007c1b68a970076015454885e5152a1394456801d134a28841d9840d06422a1a02ac00d00aa2a340068481003e2a2c26680c10f462a5c3578a8480ab003402a8a95001a139400e89a507a2288202ac00d003e0db454b82e70076053454586b1099a122c7558b850492434200fc00d1526007c02a8a8d04ea076a02ac00d152600ec00f85e5152a09c43fa8e83092a13443d18a851e062a5c17381912386443a00fc00d1526139400f8a8d00aa2a542688783056e069a02ac00d04ea2a5c222803a803f00345488a93087e007c54a80bb036e288200fc00d152600ec26c8265152e442c5428715152212544d284111f960e7427687f502563ca4209845307b602bc1549224801b00340868055004a032c00f81cf09a21e0c16d82d080ab032c21f802509b6007c0db84d100aa033c27284fb0f461fd47418e7f0239015615882e90446015435a81d3004605142288074823b051c554410d801a4764065c10d09ca00940b3801f0196120424581b7158a26ac1e88a268197134427284fb0f461fdc3ef80cb036e0304565801b1551032e27284d109f61fd4741811d05ce357c8c1868f01be05144d38aa307a2288a00fc4e502ce0ac457480cb1d060d1455382e9003d043608684d1004a0db40e7848101ce1e8c3578aa301ea269c6e984111ba2104c24d410d804a0db40b38ad3030a1fd474180fd868a1abc55340cf864208b2059ce2723864342006c025001a02cc2f28ae509ca033c5528223054603f43fa8237158d03f6174879123b22b9a067c4d105961e8a059c971016609c43fa84e5019e0ba411182a30f22476451982d9032d033e059849509a21e8c2728a2305b20b1454e40b38bca13940598aa705d2088c15191d915d21e44065c7f502dd02ce88591d915d10146157821d251100360128051001a26cc56f8ae509ca10441e884d109fa28bc3fa87f7036e461474187df01822b1c069916315ce430c0658aa4801b02cc0db9185092a138406c80d309f61fd43fb87f91d0639fc3f187df1d0a1db48b18f89019e03640738783021a0adc07e86610daa003488e8aca81fb3a5c3918ac8819f2a9c07e8a9c8167139424a80cf023a442c05982e904460a8c3c887f504e213fc4da841115c104764db8a3315c60f4457440cf892a0bb427284db01b21e8c27d80b30fea088c74187e303a63c0c0379143056e033c162811d1589033e03780e7019d047627280bb058a289a067c2a305da1c5c564911d09e21a3c26483851e56033c0b580f281b313440ca40b3954e288c05d8aa280a344ac028844515ce0b9c4d98adf0822136438a82cb158e13343d180d9170a4344552800701be012a028d12b05961394028823709fe26ac2088ac480a3111438a87f51d060d1402884cd15962a74151811d039901463fb878f0fea1f8c74182cb088a13941578051000e039c2c49143033e28cc56582bf05b60adc88e868f070a3cac0b580f31cc647f484b801880a30abc3fa8e83068a1fec3b287f70f1e3eec38a80b305b60adc17389b714662b8c5548223039a077402883c102ee1a042dd83011d72110455840518e2a16fc2ec805109050776361816d070902ce741834509b21c545c290d101be02cc025c0a105d2088c0e681450862074c35d84631d1e38cc2dd804a816743440508b8501be3eec26c87151552389c6af85ff0d1e0e74276811b216e3b1403680510042176405941dba3b22a5a0cfcacb03b62aa201ac19f006a2f520afc49902bd076e20f80e90d3a112a0e9c4c7073d071e22b847d08421ecc7f841b584ee10da0d9c493009d069e1628a8a833313344d54197858a2b2a0cac4cd1591064e0db898e831f1334500418583aa2b220c0c23713fd05f62ff830082df08dc564416789b241c2081c49304b9004e3c980131b3e040c68941518ae600e204fc4e7013d052e1738699044d051e27685368287123c27a413d894611b2098c0e71d9504be15c8e9c8247412c429407989ba41fc03c411d859a) (ReplayFast.packedGroup 6 0xc1c095814d1c6615cc08982ab103501361ce871509b21fd47418e7f02ea443c84d8463009901b620882e709ca13f4718851f1c261fd4347804d8bfe3a0c8c180df0142001c020c4d90e2a0e742768301023642dc2648ec5008201b40a68093009a4732052c04f08220c7c03fc055009e009400a8ae31596104400a800d09ca133427e87f70ff23a143b68fbf15d201fc0db80790916035c2818aa9055200c457382a1048238d42098ab080ff0054006841109ca133427e87f71d0a3efc57487f51d06458c554912b002a003426684fd0fee3a147df8ae900f205540188ae680ab013c01280a900fe48b4824868f014a1334140877910aa426c2ff870f1d061fd43bb87990ee602a41718055161a44ac53181ab0386002408181e9043e2d2c5c1815905d20c0414780070556416c5ee40a5809e01fc25083ff1d0e11d4140877910aa48b474187f505c613940ef8481046e06245e6407f809e0054052807f1d0e00540c340a5809e0a0474187f5004a066c221841109fe4504266801517ce2f4c1d281b9056a04aa027c025009e06640528305135613b41ce8015136e0b9c00684e506ea122c06b8237136a389c6af90d1170a1fdc38a84d90bfe1a3c05080df0fbe046c264806d083a42e2052c199002a03044db404f804a139417180c9009e2704834860510aa3b2c3bc87b7024e02840738305060e06cc4dc404f8192009407e81b7009e267416a81ab0e1e0b8c27289fb091608dc28187f500560ba41b0404f85c6139483488550ef21edc09380a1014a133418283070b7a013c4ed40a589ca0b8c83488550ef2049c1b880bd07fe11d40508305014a16f207ec0c901fa030426689fa81fb181409840c9804a00544e380c9143e0dd450040c9802a0324182818f09da0e7400a84d914021c54272848b01ae08dc3fb87df099210740da40c985c600540c7878281770d5c4e24063938a1f0c4c74035899a075420f847703fd00761ba8996802b03e400a4019835a15fc2c640158856002c8ec8019001a00741b6806f0902059c1408e871d0613443fa8015164d007600c800d0016476400e84d1006a066c7438495164900d600e89c11386059c05d8192803b2c9c4e2816f1655006600c84870032007403791d9006a072c031835502d6110c5634063803a01bc268806306aa26ca01ac01d00de120401280c9006a104427f87f50ff23a0c3b6828115ca0a840bc9184806b2b8401a8c088193007403789b5143600d617191850542034c1214019a3b200641b6806f01fa1344064803509a21204270810d08861e8c3578a22806b476404886af00690326268815709a2018c04880c91319055e03189b081fb00641b6806f090205a40ab841109fe1fd4741828101f9055e0ab801882d3476453e8ae103da285a00cd1d9003205ac0b483ab06ea27f20b5c37507562f7200cd1d902d605b4208801915ca12842668be28033104401284db1f961fdc3ef816f0032107425f8ac882df10441e38fca82db009426d8a1b09ca006420e81810fee1f7c25f89fe82d72b8450b8c0905c602a424a805521a105a62088169026a110c5174169887642820b3c9c501e7134403140358fea3a0c8b1802a806305342cc82b505d21acc0b68035257a068c02e822900623c4c09580f280eb146c01440478c2e1054023842300e9011e1b98617239e10541ce864b0bc248ec02383e882c3185c8a9415f85d20aac8c7415786da0c144da82e301ce450c3ba84f10d5e1ea437a89d50d1e0eb2046c20702a500d6149816d029900164508035011a055c0028ed682ab138411b84cd0cd63f0c13541438542050a01bc321006d052653c917e828f0034547400b8462002a09bc4eb076500ce01980dc825705342f5872d0bb2165c0af411d8b62182c3d8881c821b1044187404d8a8e013207fc13701fe0822083c4dd2182174c0aa41018672082a07dc641218103be24083b8819f1fd41808103170d032e1ce80ff067e13b409b83fc818f12542d040c380ee0c1a042c30703ea0c0203fc4cd17c101de276839d0a7901661188059001501ae03b8e0a80d303ec4ed405b82d2166c0d2401780fe11aa005c00b0902138421f800d004a005c15882e301ce450c03187751d06129c3f387f51df6112427f868f065e0ffc04282e90446016c0a2838504b61b9403481bf01e601ac5158bb707ed021624080e705c6018c2538efb0d1e13342688025002e059c11a808397ce48c45a7406b84460ac48e282e9230a471c035832a80331c5c27883fa802f009424084e1087e0b8c073914300c61dd474184a70fce1fd477d844909fe1a3c19783ff01860ba411182a300b605141c28257010601a400080f3002e060c1518223087e021400c918510163f941fb40858996461404240c3887e03d40738481087e031a057cdc505f23732042c11f0e7614747f1405b81a60b8c270843f00c6039c25382611df60a643478f2b1ce23baa021c5390fe9003e1d4800e8017001c00680430015014e1ce841509da0fcc39f833f0097014c89240438006179400682e309ca47642768415073a010c20480cb170a434427d80df01421fd418386870a72008c042814509b6118a021c003003a47642f282e309ca38f405487771d061de43cc87f510aa010c74384ff03a213442068a67170e05f47a440438006105400e80c30086))) (q (q (ReplayFast.packedGroup 6 0x540628b291626104409a818b148200d457a402d803a134438e800d00b2005406284e5138e27044dd82e70182122c71381b7000e43442ff8063073a453a015c39d1f310076015801d001a01640168b2716221044245831f00922c6a016c015018a00ac00e805900160ab403c802d008200c40254041801a01640c68048805b138c003848100aa003402c823709fe1044586402b803a003402c8015018a26ec4e282e7099a122c3c18b8521a23aac0208d5e803b003402c8015138e2ca458984110316010c57a400d80560034268800b003a0054062802581820092015c00d00560074007c00b002a03140078025800e185c012400f8016085400f8625001e078c00a8275014a020c3998be28057003400e801f00160854001838d04ea27543998a1a803b013c0068047003a00b424081b7002a0314003849300d2077c0159219060101a6268837509c610441e884fd02022952016c04705ae0dd4268801d001a138c27d802d0fee3a14391866f0cca01a427184fb0fea39fc741870f001e0b9c8879183213641ac08580a301c2157c2d781c680d3003402384d109c613ec02ac7f51d061622023c01d0016011c24a848b00aa49445ee4055802a031424080070926122c02c800b0822013c02a84db00962e1c1ce8413010a0c1c64b81c100ed01560278015018a1204003848b092a136c00580c714f22f8c14d80e50e2a02bc7ab80c2809f00347b3800a809713b41ce82eb09b61c540a685eb09923b1428b86b10c3e0cfc065857b1d1e02640f8817108720bea023c01d001a011c003804989c6005406284db00160e7401187f5046e040c27f83ff08222f7c5c187150382030a011c4ed002a03141ce84db1d060a5c0ba910f2306008c1a0844d014201b2023c00b071a030418f84cd08223d9c5a5401d803a115402485bc803b003400a80c50016011c1ba82d713f600b42df85c7038a0072023c047001a005406284db073a0124011804b000e13b47498015018a013c266840913f6276c0a6840b067e04e2027c2e709c61c3c007800b03c63fc45c28e2721a216c403e839b01c602b2025c00d01820c7c266806880930054062839d001a136c00584130382012400380c309320ce426281048093003400a80c500160e3406080e7099a10247a88ecb1396053434785ff02e6165c6ee4047801a016400a80c5008e012450a8a1b13fa278c266840b05ce03047558b770a3e2e14020c041000d0126006800b0096133488580488097005406284db073a011c011800d04ea001c27684c9083a138c00590e109f61fdc3ef84bf00933d9c4e54047801a138c02389fd099a08dc06087f5052e001a023c00d002a03140058275000e0d1c26d81e3073a104c0e0830706020ce406181fd191e3bc466e400d802a031426d800b001a012410a804b039e011c1ba801507562f92025c37509a2120402580150f462d42025c0910fea3a0c005809b21e1012600683750096013c16b837509a20054062800b09c2120404887f71d0a1c942df81c50091013e0db801517c204d4534404989a200545f0810d14d1003600a804b001a007c0248015018a007c027839d081a2e7c1ff800b0c2e48f400382150e66303c0aa8be6809f007c00a8049002a002c062813f003e2a0c16a82150e66303c5f3849509fe1fe43a787f70f3e0a8400580d7028619ac1238581027601361549088801b012c00a80c509b6002c02683ff08221034606839d173a1c540e080c3000e00540068be0809b0054021804d00932dbc00a804917cd01360059251009a001c2728015009e08dc7e58be4809f0054062871509b61fd43fb8e830fbe0d145b6839d09da2d44264841d097d013624084ff0fea3a0c1a2801516da05545a8400d9dce1984006404b808600544eb80491401010e295800a806b0bbc0d68255230a027410681d908ba000401f8edd01fd000e0058617060a000c012c4ed238202c41f9841509b60e742bc8ec5067e132404984230095003606b80348017013c026862500aa009403f82e70016003406c8043117a2b241d5878312e22b1c0038a27064204dc2068aaa80870ea431280a5000e139411b84ed0085002e026804f00aa01fc173802509b61394140877910aa1cdc2ff800b016602f400380c909a212841ff839d09da15e4282805281930a0474180ce817b02a4824868f05021de442a82e70e1e48ac07980a9050200545888be3010625c453382d50356057a059c2811d061fd4272823680ff005403f800d15d20dd4565407f804a00541408e830fea002c03f8b1317ce0eac08184d117ca2e24743832101dd01fe272801503aa074400381b906420e9202ac04f009a009402a82e700fe0c1417384090166115419085bc80ff10243c14055802a280450f800b06ea271a027c0250bca013602c8055009a0094027807f017a2b3c173800d158a133424583751abe43447138b8515c2010634780a10bfe037c02040bd87522b14052c2e70e1e13942668477083e357c8688e271fe21a84051811c809b01fc02a804f004a0294026806f09ca0b9c06c84db082213f43fa8e832306384c2ff851f01420e74276829702ea42dc011822d089a01b67628093023e3ebc6ac82f9244638da026c02509b21c54052804f082201fc02a801500da1334560839d09da1324211804d09fe11d411682cb0602) (ReplayFast.packedGroup 6 0x35c0a19299048e04ec15482bd006d010601a807d0162033c21f8479093a035c0738db31ba602dc7314035824e10d404040318086007410e8031249203ca018c0310086012401a80a905c6179403481350082011c88580eb00ea012c06184a505da0232024c1350082011c0e480f3221603ac025855101850106026821d24a2019c01a403180f200d4175813f009e042c024813500fe135c0208031035a03e4025817f05a2011a020c043001a0bac168871d008241e441e8e831cfe015c07c804a80ff01e409f804f010501e6027810b043a010c027810b009201e4018807f01074924004407f811647640254079808602a409a82e324fe01a426b8067008e01d4079807901ce030c78180f7009501e602391e7024101d609a80e501d6411409080c300961dd427782ed0f5204e2033c043015204d4171873301e60884072829b02421dd43d4827302b20ad42d380751af9015e27580431c7a00d40239035066a05940794051853e199c09786e6809f1894026c01d008500f6089801d23b20154089801d221607240804037827e044c2c0804c802b0b9409187388017031c06540098216019c02784eb0bca026c01e801500163c043b9927f006e02140898009016100de93f84eb1e021dd43f387770eca179402880b3015a02ec04f808f014a09b401b813480a349fc275805100f20322028c4eb02a61a3c7808773001201fc281847500ad002e08b80fd020203fc3cd87730f1e49fc86080830b7e002a00ac03d0136013c27587310bca087400a927f21823b9c04085bf0cc2014407e8101010603fc065879b011e0a8406b8294807b013c17384eb0e62003406781171e021dd43bc87e710aa027c182803d00fa04c4247829f0e7217fc10e82af1e9a128c6f9409ba37e0abc8df82b524fe020486085df0b7e3b9c8df8299042a013c27587310bca005439886892472195404d401581de0054051409b85ce13ac02880ff0196035c247814b04c2046c06f861709da3d3409e405185ce13ac78082450d361dcc3bc80b3017602b43eb8855011e0ed439c81350bfe3d32027c05124fe0bac10a91bf053247640708059009e0034048801504420b542579251029a018c3ce80ab0189014610e8051001a0414060809b255e0474070805502b6024400a8121044249fc25787730386013a082c0e502561064070405180b2014404040c18182476407040c185be030409091d902b5030614f82df043a1ddc3ba87990eda49048ec805502b6012c7a685ff24fe3d24027409ba3b2018a033c06701c601dc006809b048a041492880e301ca0b7c03b800d0136088414d92030eea1ea4139876d09d6054c347843301820914082810d0b4e09f4384806908ea378a086c4eb021a038c07282df056a041434d83ad0f561ea43bc88510252079c39c4067a3b2019a0adc059015201520abc07d221601620aac0912216028a0a6c2df0f5a06a4451410b803a042a020c041008e19a40344149800617f425181491c2d033607680cc828305041f8835b06a105061f8814106ba0d246a041419a760d4c72240dd884a0372097d031025e20c2092c4eb05ce45b409241158b7e021408581150b8e0f0403b413f8422087400e8112822b040c04285c902150366167800104ad005614d80e505be08840408f010eea1db43d4827302b201e409f8de3022a01c400a40c7818a1a6c0634015802a036209fc1530d1e11d402b8079018e091406240798442039416f829b1e021dd43d4827302b2054c34780d70a061e3423a807100ae052400ac4dd003a00542d4821d00f2068202bc01d0432015a040c1170162020403b813f00fa033c0a0805909d6054c281868f08ea123475b804282831374133841909be001c23d8502827f03ac122800708320162040c117016202040674139a156035209bc5430a921932001c003028104d600181628263000c18a412b800606f2093c00302b5047600182248237000c5a941178006273a089c003135d04360018ada8217000c50641058006300a081c00313d904060018aa081ff000c57740fd80062cfa079c003166903be0018b5e81c7000c5b040e180062d8a06cc0031701033e00189f88197000c5a440c980062b0a063c00317ad03160018bda8187000c5c540c180062fb205ec00317dd02ee0018a3a8167000c58040b1800626fa056c003161502960018b148147000c58f409b80062c82048c00316450216001899a8107000c524407f8006298203ec003141d01de0018a1080db000c56c406980062e5a033c003180d018e0018c0480b3000c509405580062b72027c00314f5012e0018b988093000c5ba404780062e52021c00313bd01060018afa806b000c55640318006295a00bc0170c1e0e82016c003162a48c45774025800626fc3168a108047000c08b401f85ae19a426b905d0f3500560018014803b000c0334015a0a2019a007c00306b10036001815c80170b548a8400380160054062801d001a000c268802480070074006800f00050036272800b002a031409f800d00b22c4c520801f042a13342458b2f0f460b641628af50e662cb2001c01d00b2005400689c705ce007c05d8002803b00740068059001600b401884e309a2003402c80c1036e001c01a8b0d091608dc01187f4806b138c268800d00b2104409a84fd146e1fd424580228063)) (q (ReplayFast.packedGroup 6 0x75c04380b50022008403d84270496001c09580f501a2034c0054011806e087400185a70c9a0ad492880cd0a2e22840eb80b505a20b24006801100c23acc1ef811e801704443b58e832285000e01b91d9006e00340278971002a00dc3128009001a013c4b8800304420b5c000801301ca005c3b5800b021d005e072870d006e08740f2803d05d60532001c0370c4a0024006804f043a03bc07e80e109ae1ee441e8e830f36000c0804015806e1894004801501de03f407084d7004e1ee200ac0370c4a002406a81530f4e12942758e850f72018a001c2eb035a05fa000c001039200da000c0010072007400680f5025601bc0578003002600b49578090800703d409580af00260a6c957800301c1004e0268025053e03fa001c02d00a6038a000c013002e005400080130072000c2fe801d0032010c25140199b0602e470740018026000400bc4990069000600080130946007401b85a902c100060068013094600740388bb908c20ce40008037082e16a4017801a8003136c0009185073a104c18088fd1ffa068c2d480368027004c00e924880030aa4000809d230a118402d80188003136c1548001075e047c049809900ca42a428d4001802e00fc00080dd0055005e154819d02ca1182009c01d006a004c02180408027005c01a80710066004c7ab803b008600d2009c01d0025010e20b8036806700d419c84ed001a01c408c852302e209a421284231dd211840198391067a01241f288e10d8d004e0388012808301c4025806b023204246b880b91b49005e020803723b200d420a84ed06720c0419086171036005a020c307006900e601b871d00b100c61df8040803f072400791d9082e00d400a8057008a0ffc00f80510121007e00791d9082a105c01a801500ae01143128009006208741ff801f0a6a0ad42d38ee3034a3b2401c401f85ae1c34026801f0152039411081e50f5d00c6007821d00ae005420b803523b2343402280a9008600c402c81c9008e03948ac8d7280b318940e48008808f003c20a91d90392007e07080fd003e03ba018c00f002a105c01a91d90122028c3cd87750eda00c40e480fe8087003c8ec8415082e00d400a8057008a02a40218d0d043a0ffc31282d10e660b240048059016603fc17e80e5017640045d181d90c6e3c4c0bd804680b3003c10e873323b20ad420b8035002a015c02280a91a1a0164070829b1af9016600791d9082e00d400a8057008a0ffc0284055814e032a022c21d00aa051c2759249020200f4072829b02a60ad42d391eb0249010e007821d00ae105400a8417006a4764312808907623e94022805d00be01840218055028e00f42758733056a169c08080e50536054c0928dc7045e372a021c057001e105c01a91d907fe0b8c05480bf081e1d8474180430242039407082e9086a0aa411586c321d1015e11d80150c4a002438e82eb042a105c168814880630394018850e80a7072c06540399a4a349c01c8d2c80a313ac01a87c4809f055407f400b81ae002a00ec21d003901361508024807b00f4036404b816a003a024c5a50039011e6db8dbf03ce35ca020c70b0e1201043254043817a1ae402a40418ca60542018c497006100e61a6803080330bac00c4037803a003a01ac073006100be09b832c804b03bc14d80a280370e4c0a08030802b0034007c025006a0a8c174800f027e0bea007c01b000e00dc02c80250072042c01a802f001e1c540e681a909d60a8c17486051d96037c795924d0d1e056400a4039806a0094017800f0e2a073400d8007020e0a7486085170a1603ec06d8f81026500be00d8007006e0164012803505d200e435a802f028a044c06f91830ef2215484e82d1021500e600d8007006e0164012803505460ba41118791107a0104067807d00861c74012803505460ba41118eff010a086c8e39227035e144c79586c30d761e5c01c811904f1010e03e871d004a00d41518223039a025c00080d904b2046434191a90086033a020c2e705460ba4085829d027e181484e8ecb10a6037c3cc924d02b207ac0d4812d039900de78180348037009401b807d04ea016400d842b001d006e01b807d04ea01640678025006a135402087dd107a006c021ceff0109010607384e91d061f8c35c8e9523b6044a01bc0e709d210fc01280350546033c357805905ce460c11387730ef21a3c74288550656419c3308037086a042a01bc02523f601dc06784d520d23a940898325010900d608b8035060a0f9c0204035806e0db401a404180821a3c11a80368083045c07480cf09d23a5201ac07d00821a3c08b82df006a01dc07280cf091e0142020c03705da045c3a084ef060a04ac07a80f0806f016401a8077004a045c01b807d019e1354918800701ca480c8c98ecb0ee617fc7428041010a0b6483b8ea50e4a040c330811509b636440294041822e480c3bc8855004a00dc03e84eb064a044c834810b242a100a01bd10b022d00d608b8035004a47ec0ab4035822e00948fd807d0832033c1598304804b009408581c90101009601a807d0162033c3358081004a016427582e70542123c81c868f006e4a04042403785d20b5415480371ece044a01bc4eb0c0a427422388530f320af2012c041000e033c01a807d010202c420c85930d8201dc01285ff107a210c3ca87a10e9e0b5c33582e90542) (ReplayFast.packedGroup 3 0xf0002003401b821d000e000c92480048007000c01b40058b4e0ad4325864d0c2e183c0024007803e00da000c03700020bfc001c00d007208740114001806e1894004871d001a087400192af05a20ad42d3925105b60004050881b2516146c2df800b000e04ac008801f0199004601b85a7056a1894004800d043a145c76b80291e9a17fc09087731d0a0044847805501fd004604890c70189002e2d384ed0496053c01487031d9202544624001806e007c0018037043a0b441648ba300020b6c16392510b4e0ad407680cd0c9a00c428b84751142))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29157 : (runProg 6 (evenMask 217) (s29157,get4 s29157 0) p29157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h64 h72 h76 h79 h80 h84 h103 h106 h112 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R (R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80) u112 112)
  have u96 := (R (R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80) u112 112)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u96 (R u93 (R u78 Z1529 78) 93) 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29157 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1196,(R (R Z4888 u72 72) u106 106),Z1196,Z1196⟩,⟨Z2041,(R Z5865 u112 112),Z2041,Z2041⟩,⟨Z2789,(R Z7646 u24 24),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z226 65),(R Z4039 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1396,Z5507,Z1396,Z1396⟩,⟨(R u12 Z2249 12),Z6416,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z2990⟩,⟨⟨(R u12 Z573 12),(R Z4496 u112 112),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5620 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6692,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u84 Z1021 84),Z4716,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1857,(R (R Z5769 u106 106) u112 112),Z1857,Z1857⟩,⟨Z2628,(R Z7111 u24 24),Z2628,Z2628⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),Z5418,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2107,Z6004,Z2107,Z2107⟩,⟨(R u103 Z2833 103),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z300,(R Z4350 u112 112),Z300,Z300⟩,⟨(R u12 Z1429 12),(R Z5527 u112 112),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6484 u24 24),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3016⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4568,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1750,(R Z5645 u112 112),Z1750,Z1750⟩,⟨(R u113 Z2517 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 Z1038 84),(R Z4811 u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1906 109),(R Z5796 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2669 84),Z7180,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1330,Z5442,Z1330,Z1330⟩,⟨Z2197,Z6144,Z2197,Z2197⟩,⟨Z2882,(R (R Z7732 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4396 u106 106),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1476 29),(R Z5566 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2320 109),Z6544,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3044⟩,⟨⟨(R Z906 u20 20),(R Z4651 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1809 103),Z5676,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),Z6850,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z1116 u24 24),(R Z4834 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1963,Z5812,Z1963,Z1963⟩,⟨Z2743,(R Z7340 u24 24),Z2743,Z2743⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3998 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1360,(R (R Z5489 u106 106) u112 112),Z1360,Z1360⟩,⟨Z2231,Z6252,Z2231,Z2231⟩,⟨Z2946,Z7797,Z2946,Z2946⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4450 u112 112),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1566 29),Z5582,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z6616,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3068⟩,⟨⟨(R Z960 u20 20),Z4688,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1833,(R Z5700 u112 112),Z1833,Z1833⟩,⟨(R u49 Z2587 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3392⟩,⟨⟨(R Z1147 u94 94),(R Z4864 u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u103 Z2011 103),(R Z5849 u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2772,(R Z7571 u24 24),Z2772,Z2772⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1200,(R Z4892 u72 72),Z1200,Z1200⟩,⟨Z2046,Z5869,Z2046,Z2046⟩,⟨Z2805,(R (R (R Z7659 u24 24) u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z247,(R Z4043 u72 72),Z247,Z247⟩,⟨Z1404,Z5512,Z1404,Z1404⟩,⟨Z2254,Z6436,Z2254,Z2254⟩,(R Z2996 u106 106)⟩,⟨⟨(R u12 Z580 12),Z4500,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5624,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6708 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u84 Z1026 84),Z4731,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1861,(R Z5773 u106 106),Z1861,Z1861⟩,⟨(R Z2651 u20 20),Z7119,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1292 93),Z5425,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2133 u106 106),Z6020,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2846,(R (R Z7696 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u15 Z308 15),Z4364,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 (R u84 Z1444 84) 96),Z5531,(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,⟨(R u45 Z2299 45),Z6500,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3029⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4587,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1761,Z5649,Z1761,Z1761⟩,⟨Z2522,(R Z6821 u24 24),Z2522,Z2522⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z1042,(R Z4817 u72 72),Z1042,Z1042⟩,⟨Z1924,(R Z5800 u106 106),Z1924,Z1924⟩,⟨(R u84 Z2673 84),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1335,(R Z5449 u112 112),Z1335,Z1335⟩,⟨Z2211,(R Z6188 u24 24),Z2211,Z2211⟩,⟨(R Z2890 u128 128),Z7742,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4404 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),(R Z5570 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6560,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3048⟩,⟨⟨(R u84 Z921 84),(R Z4659 u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1819,(R (R Z5688 u106 106) u112 112),Z1819,Z1819⟩,⟨(R u113 Z2554 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3326⟩,⟨⟨(R Z1121 u24 24),(R Z4840 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1971,Z5816,Z1971,Z1971⟩,⟨Z2750,Z7345,Z2750,Z2750⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4012 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,(R Z5493 u106 106),Z1370,Z1370⟩,⟨Z2236,Z6268,Z2236,Z2236⟩,⟨Z2959,Z7805,Z2959,Z2959⟩⟩,⟨⟨(R u12 Z522 12),Z4458,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5586,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6636,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3076⟩,⟨⟨(R u84 Z969 84),(R Z4696 u112 112),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1838,Z5704,Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z7019,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3399⟩,⟨⟨(R Z1169 u24 24),(R (R Z4869 u72 72) u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2016 103),(R Z5853 u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2776,(R (R Z7587 u64 64) u128 128),Z2776,Z2776⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u84 Z1232 84) 96),(R (R Z4896 u72 72) u112 112),(R u96 (R u84 Z1232 84) 96),(R u96 (R u84 Z1232 84) 96)⟩,⟨Z2050,Z5964,Z2050,Z2050⟩,⟨Z2820,(R (R (R Z7666 u24 24) u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u78 Z281 78),(R Z4048 u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1409,Z5517,Z1409,Z1409⟩,⟨Z2259,(R Z6452 u24 24),Z2259,Z2259⟩,Z3000⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4506,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1723,(R Z5636 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2509 113),(R Z6736 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u84 Z1030 84),(R Z4801 u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1866,Z5777,Z1866,Z1866⟩,⟨Z2659,(R (R Z7127 u64 64) u128 128),Z2659,Z2659⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,Z5429,Z1307,Z1307⟩,⟨Z2156,Z6060,Z2156,Z2156⟩,⟨(R (R Z2865 u24 24) u64 64),Z7708,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z4372,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u96 Z1452 96),Z5550,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u45 Z2306 45),Z6516,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3033⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4600,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1786 u39 39),Z5663,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2526 49),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3211⟩,⟨⟨(R u93 Z1077 93),(R Z4822 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1945,Z5804,Z1945,Z1945⟩,⟨(R u49 Z2693 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1347,Z5453,Z1347,Z1347⟩,⟨Z2219,Z6208,Z2219,Z2219⟩,⟨(R u49 Z2907 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z455 u77 77),Z4412,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1497 93),Z5574,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z6576,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3052⟩,⟨⟨Z926,(R Z4667 u106 106),Z926,Z926⟩,⟨Z1824,(R Z5692 u106 106),Z1824,Z1824⟩,⟨(R u113 Z2558 113),(R Z6889 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3335⟩,⟨⟨Z1133,(R Z4845 u72 72),Z1133,Z1133⟩,⟨Z1975,(R Z5841 u106 106),Z1975,Z1975⟩,⟨Z2757,(R (R Z7376 u64 64) u128 128),Z2757,Z2757⟩,Z3668⟩⟩,⟨⟨⟨Z141,(R (R Z4024 u72 72) u106 106),Z141,Z141⟩,⟨Z1380,Z5497,Z1380,Z1380⟩,⟨Z2240,Z6284,Z2240,Z2240⟩,⟨Z2965,(R (R Z7822 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4476,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1592 93),Z5594,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6652 u64 64) u128 128),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3082⟩,⟨⟨Z979,(R Z4702 u112 112),Z979,Z979⟩,⟨Z1848,(R Z5754 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R Z7041 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3460⟩,⟨⟨Z1177,(R Z4873 u72 72),Z1177,Z1177⟩,⟨(R u103 Z2023 103),Z5857,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2780,(R Z7635 u24 24),Z2780,Z2780⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3820,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1240 84),(R Z4900 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2068,Z5988,Z2068,Z2068⟩,⟨(R u103 Z2827 103),(R Z7671 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u78 Z291 78),Z4322,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1413,Z5522,Z1413,Z1413⟩,⟨Z2276,(R Z6468 u24 24),Z2276,Z2276⟩,Z3005⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4512,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1730,Z5640,Z1730,Z1730⟩,⟨(R u113 Z2513 113),Z6766,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z1034 84),(R Z4807 u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1871,(R Z5782 u112 112),Z1871,Z1871⟩,⟨(R u84 Z2663 84),(R (R Z7162 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1322,Z5437,Z1322,Z1322⟩,⟨Z2160,Z6103,Z2160,Z2160⟩,⟨Z2870,(R (R Z7722 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z360,Z4385,Z360,Z360⟩,⟨(R u29 Z1469 29),Z5555,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),(R (R Z6532 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3038⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4608,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1796 103),Z5670,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2530 49),Z6840,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3237⟩,⟨⟨Z1091,(R Z4828 u72 72),Z1091,Z1091⟩,⟨Z1949,(R Z5808 u112 112),Z1949,Z1949⟩,⟨(R u113 Z2719 113),Z7323,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3990 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1355 u94 94),(R Z5474 u106 106),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2224,Z6228,Z2224,Z2224⟩,⟨(R u113 Z2933 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z491 78),Z4418,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1509 29),(R Z5578 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z6592,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3061⟩,⟨⟨Z936,(R Z4675 u112 112),Z936,Z936⟩,⟨Z1828,Z5696,Z1828,Z1828⟩,⟨(R u49 Z2577 49),(R Z6975 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3352⟩,⟨⟨(R Z1142 u94 94),(R Z4859 u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u103 Z2007 103),(R (R Z5845 u106 106) u112 112),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2768,(R Z7509 u24 24),Z2768,Z2768⟩,Z3675⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4031 u72 72) u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1384,(R Z5501 u112 112),Z1384,Z1384⟩,⟨Z2245,(R (R Z6400 u64 64) u128 128),Z2245,Z2245⟩,⟨Z2979,(R (R Z7847 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4489,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5611,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R Z2457 u16 16),Z6676,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3092⟩,⟨⟨(R u84 Z1017 84),(R Z4706 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1853,Z5758,Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R Z7095 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3465⟩,⟨⟨Z1187,(R (R (R Z4884 u72 72) u106 106) u112 112),Z1187,Z1187⟩,⟨(R u103 Z2027 103),Z5861,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2784,(R Z7640 u24 24),Z2784,Z2784⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1197,(R (R Z4889 u72 72) u112 112),Z1197,Z1197⟩,⟨Z2043,(R Z5866 u112 112),Z2043,Z2043⟩,⟨Z2792,(R (R (R Z7651 u24 24) u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z232 65),(R Z4040 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1400,Z5508,Z1400,Z1400⟩,⟨(R u12 Z2251 12),Z6420,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R Z2993 u106 106)⟩,⟨⟨(R u12 Z574 12),Z4497,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5621,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z6696,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u84 Z1022 84),Z4720,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1858,(R Z5770 u106 106),Z1858,Z1858⟩,⟨Z2645,(R Z7115 u24 24),Z2645,Z2645⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1281 93),Z5419,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6008,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u15 Z302 15),(R Z4352 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u96 Z1440 96),Z5528,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6488 u24 24),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3018⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4576,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1751,(R Z5646 u112 112),Z1751,Z1751⟩,⟨(R u113 Z2518 113),Z6809,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z1039 84),(R Z4812 u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5797 u106 106) u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u84 Z2670 84),(R Z7227 u24 24),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1331,Z5445,Z1331,Z1331⟩,⟨Z2198,(R (R Z6168 u64 64) u128 128),Z2198,Z2198⟩,⟨Z2885,Z7733,Z2885,Z2885⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4400,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),(R (R Z5567 u106 106) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6548,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3045⟩,⟨⟨(R Z907 u20 20),(R Z4652 u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1811,Z5677,Z1811,Z1811⟩,⟨(R u113 Z2551 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z1117 u24 24),(R Z4835 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1964,Z5813,Z1964,Z1964⟩,⟨Z2744,(R Z7341 u24 24),Z2744,Z2744⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4000 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1362,(R Z5490 u106 106),Z1362,Z1362⟩,⟨Z2232,Z6256,Z2232,Z2232⟩,⟨Z2952,Z7800,Z2952,Z2952⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4451 u112 112),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5583,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 Z2385 45),Z6620,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3072⟩,⟨⟨Z962,Z4691,Z962,Z962⟩,⟨Z1834,(R Z5701 u112 112),Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z7011,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3393⟩,⟨⟨Z1148,(R Z4865 u72 72),Z1148,Z1148⟩,⟨(R u103 Z2012 103),(R Z5850 u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2773,(R Z7575 u24 24),Z2773,Z2773⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1228 84),(R Z4893 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2047,Z5870,Z2047,Z2047⟩,⟨(R Z2810 u39 39),(R Z7660 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z250,(R Z4044 u72 72),Z250,Z250⟩,⟨Z1406,(R Z5514 u106 106),Z1406,Z1406⟩,⟨(R u12 Z2255 12),Z6440,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z2997 u106 106)⟩,⟨⟨(R u12 Z581 12),Z4502,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5633 u106 106) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u84 Z1027 84),Z4732,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1862,(R Z5774 u112 112),Z1862,Z1862⟩,⟨(R Z2652 u20 20),Z7123,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3852,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1293 93),(R Z5426 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2147,Z6024,Z2147,Z2147⟩,⟨Z2852,(R (R Z7704 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u15 Z314 15),Z4368,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u96 Z1446 96),(R Z5544 u106 106),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u45 Z2302 45),Z6504,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3030⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4588,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u106 106),Z5650,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2523 49),(R Z6822 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u29 Z1044 29),(R (R Z4819 u72 72) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1930,(R Z5801 u106 106),Z1930,Z1930⟩,⟨(R u84 Z2674 84),Z7240,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1337,Z5450,Z1337,Z1337⟩,⟨Z2212,Z6192,Z2212,Z2212⟩,⟨(R Z2891 u128 128),Z7743,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4406,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1492 93),(R Z5571 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z6564,Z2329,Z2329⟩,Z3049⟩,⟨⟨(R u84 Z922 84),(R Z4660 u106 106),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1820,(R Z5689 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2555 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3328⟩,⟨⟨Z1125,(R (R Z4842 u72 72) u106 106),Z1125,Z1125⟩,⟨Z1972,(R (R Z5838 u106 106) u112 112),Z1972,Z1972⟩,⟨Z2752,Z7347,Z2752,Z2752⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4013 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1374,(R Z5494 u112 112),Z1374,Z1374⟩,⟨Z2237,Z6272,Z2237,Z2237⟩,⟨Z2962,(R (R Z7807 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u15 Z531 15),Z4460,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5589,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6640,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u84 Z970 84),(R Z4698 u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1840,Z5705,Z1840,Z1840⟩,⟨(R u113 Z2602 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3432⟩,⟨⟨(R Z1170 u24 24),(R Z4870 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2019 103),(R Z5854 u112 112),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2777,(R (R Z7611 u64 64) u128 128),Z2777,Z2777⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1234 84),(R (R Z4897 u72 72) u112 112),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2057 103),Z5968,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2821 103),(R Z7667 u24 24),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u78 Z282 78),Z4313,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1410,Z5518,Z1410,Z1410⟩,⟨(R u12 Z2260 12),(R Z6456 u24 24),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3002⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4507,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1724,(R Z5637 u106 106),Z1724,Z1724⟩,⟨(R u113 Z2510 113),(R Z6752 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u84 Z1031 84),(R Z4803 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1867,(R Z5779 u112 112),Z1867,Z1867⟩,⟨Z2660,Z7145,Z2660,Z2660⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1309,Z5430,Z1309,Z1309⟩,⟨Z2157,Z6068,Z2157,Z2157⟩,⟨(R (R Z2866 u24 24) u64 64),Z7709,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4374,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u84 Z1454 84),(R Z5552 u106 106),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6520,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3034⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4602 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),Z5666,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2527 49),Z6831,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u93 Z1082 93),(R Z4823 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,Z5805,Z1946,Z1946⟩,⟨(R u113 Z2708 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3884,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1349,Z5464,Z1349,Z1349⟩,⟨Z2220,Z6216,Z2220,Z2220⟩,⟨(R u113 Z2921 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4414,Z459,Z459⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),Z5575,(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u45 Z2334 45),Z6580,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3054⟩,⟨⟨Z927,(R Z4668 u106 106),Z927,Z927⟩,⟨Z1825,(R Z5693 u112 112),Z1825,Z1825⟩,⟨Z2574,(R (R Z6931 u64 64) u128 128),Z2574,Z2574⟩,Z3337⟩,⟨⟨Z1134,(R Z4846 u72 72),Z1134,Z1134⟩,⟨Z1976,(R Z5842 u106 106),Z1976,Z1976⟩,⟨Z2762,(R (R Z7382 u64 64) u128 128),Z2762,Z2762⟩,Z3670⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4027 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1381,Z5498,Z1381,Z1381⟩,⟨Z2241,Z6288,Z2241,Z2241⟩,⟨Z2970,Z7824,Z2970,Z2970⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4477,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1594 93),Z5595,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2440,Z6656,Z2440,Z2440⟩,Z3086⟩,⟨⟨Z980,(R Z4703 u112 112),Z980,Z980⟩,⟨Z1849,Z5755,Z1849,Z1849⟩,⟨(R u113 Z2612 113),(R Z7056 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3462⟩,⟨⟨Z1181,(R Z4874 u72 72),Z1181,Z1181⟩,⟨(R u103 Z2024 103),Z5858,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2781,(R Z7636 u24 24),Z2781,Z2781⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1242 96),(R Z4901 u72 72),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2082 u72 72) u112 112),Z5992,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R u103 Z2829 103),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z292,Z4332,Z292,Z292⟩,⟨(R u12 Z1416 12),Z5523,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6472 u24 24),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3006⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4556,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1733,Z5641,Z1733,Z1733⟩,⟨(R u113 Z2514 113),(R Z6767 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 Z1035 84),(R (R Z4808 u72 72) u112 112),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1894 u39 39),Z5783,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u84 Z2664 84),(R (R Z7166 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1323,(R Z5438 u112 112),Z1323,Z1323⟩,⟨Z2161,(R Z6124 u24 24),Z2161,Z2161⟩,⟨Z2872,(R (R Z7726 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z366,Z4388,Z366,Z366⟩,⟨(R u29 Z1470 29),Z5556,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z6535,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3041⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨(R u103 Z1797 103),Z5671,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2531 49),Z6842,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3254⟩,⟨⟨Z1095,(R (R Z4831 u72 72) u106 106),Z1095,Z1095⟩,⟨Z1950,(R Z5809 u112 112),Z1950,Z1950⟩,⟨(R u113 Z2720 113),(R Z7332 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3992 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1356 u94 94),(R Z5476 u112 112),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2225,(R (R Z6232 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u113 Z2934 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z502 78),Z4420,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1553,(R Z5579 u112 112),Z1553,Z1553⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6596,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3062⟩,⟨⟨Z953,Z4680,Z953,Z953⟩,⟨Z1830,Z5697,Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R Z6977 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3357⟩,⟨⟨(R Z1143 u94 94),(R (R Z4861 u72 72) u106 106),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u103 Z2008 103),(R (R Z5846 u106 106) u112 112),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2769,(R (R Z7521 u64 64) u128 128),Z2769,Z2769⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4032 u72 72) u112 112),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1385,(R Z5502 u112 112),Z1385,Z1385⟩,⟨(R u12 Z2246 12),(R Z6404 u24 24),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2983,(R (R Z7848 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u12 Z567 12),Z4492,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5612 u112 112),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6680,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3093⟩,⟨⟨(R u84 Z1018 84),(R Z4707 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1854,Z5759,Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z7096,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3467⟩,⟨⟨Z1190,(R (R Z4885 u72 72) u106 106),Z1190,Z1190⟩,⟨(R u103 Z2028 103),Z5862,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2785,(R Z7641 u24 24),Z2785,Z2785⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1198,(R Z4890 u72 72),Z1198,Z1198⟩,⟨Z2044,(R Z5867 u112 112),Z2044,Z2044⟩,⟨Z2796,(R Z7654 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z233 65),(R Z4041 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1401,Z5509,Z1401,Z1401⟩,⟨(R u12 Z2252 12),Z6424,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z2994⟩,⟨⟨(R u12 Z575 12),Z4498,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5622,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u84 Z1023 84),Z4724,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1859,(R Z5771 u106 106),Z1859,Z1859⟩,⟨Z2649,(R Z7116 u24 24),Z2649,Z2649⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1286 93),Z5422,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6012,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,(R (R (R Z7686 u24 24) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u15 Z305 15),Z4356,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u84 Z1441 84),Z5529,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2297 45),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3023⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4580,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R Z1759 u106 106),Z5647,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2519 113),(R Z6819 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 Z1040 84),(R Z4813 u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5798 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2671,(R Z7230 u24 24),Z2671,Z2671⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨Z1332,(R Z5447 u106 106),Z1332,Z1332⟩,⟨Z2199,Z6172,Z2199,Z2199⟩,⟨(R Z2887 u128 128),Z7735,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4402 u112 112),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5568 u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2323 109),Z6552,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3046⟩,⟨⟨Z908,(R (R Z4655 u106 106) u112 112),Z908,Z908⟩,⟨Z1815,Z5678,Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z6857,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3263⟩,⟨⟨(R Z1118 u24 24),(R Z4836 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1966,Z5814,Z1966,Z1966⟩,⟨Z2748,(R (R (R Z7342 u24 24) u64 64) u128 128),Z2748,Z2748⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4002 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,(R Z5491 u106 106),Z1368,Z1368⟩,⟨Z2234,Z6260,Z2234,Z2234⟩,⟨Z2953,(R (R Z7802 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4452 u112 112),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1568 29),Z5584,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z6628 u64 64) u128 128),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u84 Z967 84),Z4692,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1835,Z5702,Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z7016,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3395⟩,⟨⟨Z1160,(R Z4866 u72 72),Z1160,Z1160⟩,⟨(R u103 Z2013 103),(R Z5851 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2774,(R Z7576 u24 24),Z2774,Z2774⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1229 96),(R (R Z4894 u72 72) u112 112),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2048,Z5871,Z2048,Z2048⟩,⟨(R u103 Z2816 103),(R Z7662 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z259,(R Z4046 u72 72),Z259,Z259⟩,⟨Z1407,Z5515,Z1407,Z1407⟩,⟨(R u12 Z2257 12),Z6444,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R Z2998 u106 106)⟩,⟨⟨(R u12 Z585 12),Z4503,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5634 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6719 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u84 Z1028 84),(R Z4799 u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1864,Z5775,Z1864,Z1864⟩,⟨(R Z2653 u20 20),Z7124,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1299 93),Z5427,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,(R (R Z6028 u64 64) u128 128),Z2150,Z2150⟩,⟨(R (R Z2862 u24 24) u64 64),Z7705,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),Z4369,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u84 Z1448 84),(R Z5546 u112 112),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2303 45),Z6508,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3031⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4595 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u106 106),Z5651,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2524 49),(R Z6823 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u93 Z1070 93),(R Z4820 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,(R Z5802 u112 112),Z1936,Z1936⟩,⟨Z2675,(R (R Z7247 u64 64) u128 128),Z2675,Z2675⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1341,Z5451,Z1341,Z1341⟩,⟨Z2217,Z6196,Z2217,Z2217⟩,⟨(R Z2892 u128 128),(R (R Z7747 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4407,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),(R Z5572 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R (R Z6568 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3050⟩,⟨⟨(R u84 Z924 84),(R Z4663 u106 106),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1821,(R Z5690 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2556 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3331⟩,⟨⟨Z1128,(R Z4843 u72 72),Z1128,Z1128⟩,⟨Z1973,(R Z5839 u106 106),Z1973,Z1973⟩,⟨Z2754,(R (R Z7352 u64 64) u128 128),Z2754,Z2754⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4016 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1375,Z5495,Z1375,Z1375⟩,⟨Z2238,Z6276,Z2238,Z2238⟩,⟨Z2963,(R (R Z7811 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z554,Z4464,Z554,Z554⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5592,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6644,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3080⟩,⟨⟨(R u84 Z971 84),(R Z4699 u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1846,Z5706,Z1846,Z1846⟩,⟨(R u113 Z2603 113),Z7024,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3434⟩,⟨⟨(R Z1172 u24 24),(R (R Z4871 u72 72) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2021 103),(R Z5855 u112 112),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2778,(R (R Z7626 u64 64) u128 128),Z2778,Z2778⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1236 96),(R Z4898 u72 72),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u103 Z2059 103),Z5980,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2822,(R Z7669 u24 24),Z2822,Z2822⟩⟩,⟨⟨Z283,Z4314,Z283,Z283⟩,⟨Z1411,Z5519,Z1411,Z1411⟩,⟨(R u12 Z2261 12),(R Z6460 u24 24),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3003⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4508,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1725,(R Z5638 u112 112),Z1725,Z1725⟩,⟨(R u113 Z2511 113),Z6756,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u84 Z1032 84),(R Z4804 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1868,(R Z5780 u112 112),Z1868,Z1868⟩,⟨(R u84 Z2661 84),(R (R Z7151 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1316,Z5434,Z1316,Z1316⟩,⟨Z2158,Z6092,Z2158,Z2158⟩,⟨Z2867,(R (R Z7711 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z354,Z4376,Z354,Z354⟩,⟨(R u96 (R u84 Z1457 84) 96),Z5553,(R u96 (R u84 Z1457 84) 96),(R u96 (R u84 Z1457 84) 96)⟩,⟨(R u109 Z2313 109),Z6524,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3035⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4603 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R Z5667 u112 112),Z1789,Z1789⟩,⟨(R u49 Z2528 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u93 Z1083 93),(R Z4824 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1947,Z5806,Z1947,Z1947⟩,⟨(R u113 Z2713 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1353,(R Z5466 u106 106),Z1353,Z1353⟩,⟨Z2222,Z6220,Z2222,Z2222⟩,⟨(R u113 Z2927 113),Z7770,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z462 12),Z4415,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1505 29),Z5576,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z6584,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3056⟩,⟨⟨Z929,(R Z4671 u106 106),Z929,Z929⟩,⟨Z1826,Z5694,Z1826,Z1826⟩,⟨Z2575,(R Z6971 u24 24),Z2575,Z2575⟩,Z3341⟩,⟨⟨Z1137,(R Z4847 u72 72),Z1137,Z1137⟩,⟨(R u103 Z2004 103),(R (R Z5843 u106 106) u112 112),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2763,(R (R Z7396 u64 64) u128 128),Z2763,Z2763⟩,Z3671⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4028 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1382,(R Z5499 u112 112),Z1382,Z1382⟩,⟨Z2242,(R (R Z6292 u64 64) u128 128),Z2242,Z2242⟩,⟨Z2973,(R (R Z7826 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4486 u106 106),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5597,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2446,Z6668,Z2446,Z2446⟩,Z3087⟩,⟨⟨Z988,(R Z4704 u112 112),Z988,Z988⟩,⟨Z1851,(R Z5756 u112 112),Z1851,Z1851⟩,⟨(R u113 Z2613 113),Z7057,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3463⟩,⟨⟨Z1184,(R Z4875 u72 72),Z1184,Z1184⟩,⟨(R u103 Z2025 103),Z5859,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2782,(R Z7637 u24 24),Z2782,Z2782⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 (R u84 Z1245 84) 96),(R Z4902 u72 72),(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨(R u103 Z2830 103),(R Z7676 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u78 Z293 78),Z4336,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1417,(R Z5525 u106 106),Z1417,Z1417⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6476 u24 24),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3009⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4563 u106 106),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1735,(R Z5643 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6770,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3158⟩,⟨⟨(R u84 Z1036 84),(R Z4809 u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5785,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2665,(R (R Z7171 u64 64) u128 128),Z2665,Z2665⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,Z5439,Z1327,Z1327⟩,⟨Z2162,Z6127,Z2162,Z2162⟩,⟨Z2876,(R (R Z7729 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4393 u106 106),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),Z5557,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6536,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3042⟩,⟨⟨Z900,Z4616,Z900,Z900⟩,⟨Z1799,(R Z5673 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2532 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1101,(R Z4832 u72 72),Z1101,Z1101⟩,⟨Z1951,(R Z5810 u112 112),Z1951,Z1951⟩,⟨Z2731,(R Z7336 u24 24),Z2731,Z2731⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3994 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1358 u94 94),Z5478,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2229,Z6244,Z2229,Z2229⟩,⟨(R u113 Z2939 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4422,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1564 29),(R Z5580 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6600 u64 64) u128 128),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3066⟩,⟨⟨Z954,Z4684,Z954,Z954⟩,⟨Z1831,(R Z5698 u112 112),Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3359⟩,⟨⟨(R Z1145 u94 94),(R Z4862 u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u103 Z2009 103),(R Z5847 u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2770,(R (R Z7560 u64 64) u128 128),Z2770,Z2770⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4036 u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1386,Z5504,Z1386,Z1386⟩,⟨Z2247,Z6408,Z2247,Z2247⟩,Z2985⟩,⟨⟨(R u12 Z568 12),(R Z4494 u112 112),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1659,Z5614,Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6687 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3094⟩,⟨⟨(R u84 Z1019 84),(R Z4708 u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1855,Z5760,Z1855,Z1855⟩,⟨(R u113 Z2617 113),(R Z7107 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3488⟩,⟨⟨Z1193,(R (R Z4886 u72 72) u106 106),Z1193,Z1193⟩,⟨(R u103 Z2029 103),(R Z5863 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2786,(R (R (R Z7642 u24 24) u64 64) u128 128),Z2786,Z2786⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1199,(R Z4891 u72 72),Z1199,Z1199⟩,⟨Z2045,(R Z5868 u112 112),Z2045,Z2045⟩,⟨Z2802,(R Z7657 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R Z244 u77 77),(R Z4042 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1402,Z5511,Z1402,Z1402⟩,⟨Z2253,Z6432,Z2253,Z2253⟩,(R Z2995 u106 106)⟩,⟨⟨(R u12 Z579 12),Z4499,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5623,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2495 49),Z6704,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3102⟩,⟨⟨(R u84 Z1024 84),Z4728,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1860,(R Z5772 u106 106),Z1860,Z1860⟩,⟨(R Z2650 u20 20),(R (R (R Z7117 u24 24) u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),(R Z5424 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z6016,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2841,(R (R (R Z7687 u24 24) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z306,Z4360,Z306,Z306⟩,⟨Z1443,Z5530,Z1443,Z1443⟩,⟨(R u45 Z2298 45),Z6496,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3028⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4584,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R Z1760 u106 106),Z5648,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2521 113),(R Z6820 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3183⟩,⟨⟨(R u84 Z1041 84),(R Z4814 u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u109 Z1917 109),(R Z5799 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2672 84),(R Z7231 u24 24),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1333,Z5448,Z1333,Z1333⟩,⟨Z2209,Z6184,Z2209,Z2209⟩,⟨(R Z2888 u128 128),(R (R Z7740 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4403 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),(R Z5569 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6556,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3047⟩,⟨⟨(R u84 Z920 84),(R (R Z4656 u106 106) u112 112),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1818,Z5679,Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z6858,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3325⟩,⟨⟨(R Z1119 u24 24),(R Z4837 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1969,Z5815,Z1969,Z1969⟩,⟨Z2749,Z7344,Z2749,Z2749⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4004 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R Z5492 u106 106),Z1369,Z1369⟩,⟨Z2235,Z6264,Z2235,Z2235⟩,⟨Z2958,Z7803,Z2958,Z2958⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4456,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5585,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2394 45),Z6632,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u84 Z968 84),(R Z4694 u112 112),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1837,Z5703,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z7017,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3397⟩,⟨⟨Z1167,(R Z4867 u72 72),Z1167,Z1167⟩,⟨(R u103 Z2015 103),(R Z5852 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2775,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2775,Z2775⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1231,(R (R Z4895 u72 72) u112 112),Z1231,Z1231⟩,⟨Z2049,Z5872,Z2049,Z2049⟩,⟨(R u103 Z2819 103),(R Z7664 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z263,(R Z4047 u72 72),Z263,Z263⟩,⟨Z1408,(R Z5516 u112 112),Z1408,Z1408⟩,⟨(R u12 Z2258 12),(R (R Z6448 u64 64) u128 128),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z2999⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4504,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1712,(R Z5635 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6732,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u84 Z1029 84),(R Z4800 u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1865,Z5776,Z1865,Z1865⟩,⟨(R Z2654 u20 20),Z7126,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3857,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1304,Z5428,Z1304,Z1304⟩,⟨Z2151,Z6040,Z2151,Z2151⟩,⟨(R (R Z2864 u24 24) u64 64),Z7706,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z4370,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u96 (R u84 Z1450 84) 96),Z5549,(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,⟨(R u45 Z2304 45),Z6512,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3032⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4596 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,Z5652,Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R Z6826 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u93 Z1076 93),(R (R Z4821 u72 72) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,Z5803,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1343,Z5452,Z1343,Z1343⟩,⟨Z2218,Z6200,Z2218,Z2218⟩,⟨(R u49 Z2895 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4408,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),Z5573,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6572,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3051⟩,⟨⟨(R u84 Z925 84),(R Z4664 u106 106),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1822,(R Z5691 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3333⟩,⟨⟨Z1131,(R (R Z4844 u72 72) u112 112),Z1131,Z1131⟩,⟨Z1974,(R Z5840 u106 106),Z1974,Z1974⟩,⟨Z2755,(R (R Z7361 u64 64) u128 128),Z2755,Z2755⟩,Z3665⟩⟩,⟨⟨⟨Z139,(R (R Z4023 u72 72) u106 106),Z139,Z139⟩,⟨Z1376,Z5496,Z1376,Z1376⟩,⟨Z2239,Z6280,Z2239,Z2239⟩,⟨Z2964,(R (R Z7816 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨Z558,Z4468,Z558,Z558⟩,⟨(R u93 Z1590 93),(R Z5593 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z6648,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3081⟩,⟨⟨(R u84 Z972 84),(R Z4700 u112 112),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1847,Z5707,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7028,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3437⟩,⟨⟨(R Z1173 u24 24),(R Z4872 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2022 103),(R Z5856 u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2779,(R Z7633 u24 24),Z2779,Z2779⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u84 Z1238 84) 96),(R Z4899 u72 72),(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨(R u103 Z2062 103),(R Z5984 u24 24),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2823 103),(R Z7670 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u78 Z290 78),Z4316,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1412,Z5520,Z1412,Z1412⟩,⟨(R u12 Z2262 12),(R Z6464 u24 24),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3004⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4510,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1729,Z5639,Z1729,Z1729⟩,⟨(R u113 Z2512 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u84 Z1033 84),(R (R Z4806 u72 72) u106 106),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1869,(R Z5781 u112 112),Z1869,Z1869⟩,⟨Z2662,(R (R Z7157 u64 64) u128 128),Z2662,Z2662⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1321,(R Z5436 u106 106),Z1321,Z1321⟩,⟨Z2159,(R (R Z6100 u64 64) u128 128),Z2159,Z2159⟩,⟨Z2869,(R (R Z7717 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z357,Z4384,Z357,Z357⟩,⟨(R u29 Z1468 29),(R Z5554 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z6528,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3037⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4604 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1791 u39 39),Z5668,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2529 49),Z6839,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u93 Z1088 93),(R Z4825 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1948,(R Z5807 u112 112),Z1948,Z1948⟩,⟨(R u113 Z2714 113),(R Z7320 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1354 u94 94),(R Z5468 u112 112),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2223,Z6224,Z2223,Z2223⟩,⟨(R u113 Z2928 113),Z7771,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4416,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1507 29),(R Z5577 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6588,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3060⟩,⟨⟨Z934,(R Z4672 u106 106),Z934,Z934⟩,⟨Z1827,Z5695,Z1827,Z1827⟩,⟨(R u49 Z2576 49),(R Z6974 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3351⟩,⟨⟨Z1140,(R Z4848 u72 72),Z1140,Z1140⟩,⟨(R u103 Z2006 103),(R (R Z5844 u106 106) u112 112),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2764,(R (R Z7397 u64 64) u128 128),Z2764,Z2764⟩,Z3672⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4030 u72 72) u112 112),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1383,(R Z5500 u112 112),Z1383,Z1383⟩,⟨Z2243,(R Z6356 u24 24),Z2243,Z2243⟩,⟨Z2976,(R (R Z7831 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z562 u76 76),(R Z4487 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5608,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R Z2456 u64 64),(R (R Z6672 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3088⟩,⟨⟨(R u84 Z1016 84),(R Z4705 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1852,Z5757,Z1852,Z1852⟩,⟨(R u113 Z2614 113),(R (R Z7067 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3464⟩,⟨⟨Z1186,(R (R Z4883 u72 72) u106 106),Z1186,Z1186⟩,⟨(R u103 Z2026 103),Z5860,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2783,(R Z7639 u24 24),Z2783,Z2783⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,(R Z4903 u72 72),Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z6000,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2832 103),(R Z7678 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4344 u106 106),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u12 Z1423 12),Z5526,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6480 u24 24),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3011⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R Z4564 u106 106),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨Z1736,(R Z5644 u112 112),Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z6771,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1037 84),(R Z4810 u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u109 Z1905 109),Z5788,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2667 84),(R Z7176 u24 24),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1329,Z5441,Z1329,Z1329⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨Z2878,(R (R Z7731 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z375 u16 16),(R Z4395 u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1474 29),Z5558,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6540,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3043⟩,⟨⟨Z901,Z4620,Z901,Z901⟩,⟨(R u103 Z1808 103),(R Z5675 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),Z6848,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3259 u128 128)⟩,⟨⟨Z1114,(R (R Z4833 u72 72) u112 112),Z1114,Z1114⟩,⟨Z1962,Z5811,Z1962,Z1962⟩,⟨Z2734,(R Z7339 u24 24),Z2734,Z2734⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3996 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1359 u94 94),Z5480,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2230,(R Z6248 u24 24),Z2230,Z2230⟩,⟨Z2942,(R (R Z7790 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z512,(R Z4444 u106 106),Z512,Z512⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5581,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2382,Z6608,Z2382,Z2382⟩,Z3067⟩,⟨⟨(R Z959 u20 20),Z4687,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1832,(R Z5699 u112 112),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6987,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3390⟩,⟨⟨(R Z1146 u94 94),(R (R Z4863 u72 72) u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u103 Z2010 103),(R Z5848 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2771,(R Z7567 u24 24),Z2771,Z2771⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4038 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1395,Z5505,Z1395,Z1395⟩,⟨Z2248,Z6412,Z2248,Z2248⟩,Z2987⟩,⟨⟨(R u12 Z569 12),(R Z4495 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5618 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6688 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3098⟩,⟨⟨(R u84 Z1020 84),Z4712,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1856,(R Z5768 u106 106),Z1856,Z1856⟩,⟨Z2626,(R Z7110 u24 24),Z2626,Z2626⟩,Z3489⟩,⟨⟨Z1195,(R (R Z4887 u72 72) u106 106),Z1195,Z1195⟩,⟨Z2030,(R Z5864 u112 112),Z2030,Z2030⟩,⟨Z2787,(R Z7643 u24 24),Z2787,Z2787⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29157 ok29157)
