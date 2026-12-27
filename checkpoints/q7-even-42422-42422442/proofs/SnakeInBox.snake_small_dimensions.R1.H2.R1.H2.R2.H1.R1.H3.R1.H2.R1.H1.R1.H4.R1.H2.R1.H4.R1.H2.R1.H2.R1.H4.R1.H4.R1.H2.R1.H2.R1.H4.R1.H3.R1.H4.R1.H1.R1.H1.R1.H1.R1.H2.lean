import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s32050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 7231952413996934955016) (lf 57349)) (node (lf 90673421238059478307651620) (lf 1135006070465912884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430036103) (lf 1080950779504295966) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 891797947497889800) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140924423) (lf 3359063) (lf 7969885230639977381902) (lf 1140924423)) (node (lf 11216124826914795126800) (lf 1080981565829988419) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7584096329) (lf 17046683720) (lf 7584096329) (lf 7584096329)) (node (lf 9298240007368016167084) (lf 747682760227078164) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46731190509587) (lf 116559171977232) (lf 8560172056890246201400) (lf 46731190509587)) (node (lf 93696104703966975552176150) (lf 819754091852234768) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 1135002771931070510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 1130504673351368752) (lf 2007157) (lf 2007157))) (node (node (lf 12819095703) (lf 11543085091) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 963869282075574300) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 9371909865326282195008) (lf 1843423) (lf 1843423)) (node (lf 2056427) (lf 1130534364192292972) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335435) (lf 3227943) (lf 9002902895471056437256) (lf 1335435)) (node (lf 8707655931444491223180) (lf 918839882200670272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 112161729380396) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 698136016963354636) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888523) (lf 3211625) (lf 7969822183543728963604) (lf 24740957888523)) (node (lf 16308936883) (lf 1144046255204073539) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 138553498501216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114734831) (lf 738675561106538518) (lf 17114734831) (lf 17114734831))) (node (node (lf 5838725143) (lf 548892) (lf 9002983993249698086980) (lf 5838725143)) (node (lf 9076626847213796245654) (lf 1144019866924613648) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687700) (lf 8855301945472603127860) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980549813) (lf 1130538758212337712) (lf 16980549813) (lf 16980549813))) (node (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 954875276826345500) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 1135024762163740744) (lf 876645) (lf 876645)) (node (lf 1148555360443678942) (lf 7305541231908302716936) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 7969633027961332547596) (lf 9463472261)) (node (lf 91277957943850287122169870) (lf 112163272884296) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167947789) (lf 100067638165556) (lf 5167947789) (lf 5167947789)) (node (lf 16040960235) (lf 972862741059141644) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603766799) (lf 3277175) (lf 9002803823975835500566) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 10603446288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 7527136367765052981292) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211049) (lf 1130538756467507222) (lf 7584211049) (lf 7584211049))) (node (node (lf 7896026205551422750854) (lf 123156241842204) (lf 8781713156148537688168) (lf 7896026205551422750854)) (node (lf 516147) (lf 1144052852273938448) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 9371909858729212428340) (lf 1826971) (lf 1826971)) (node (lf 16577880279) (lf 1130531062973005892) (lf 16577880279) (lf 16577880279))) (node (node (lf 56628540203047) (lf 1008900885470511148) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559217) (lf 98966650126366) (lf 12953559217) (lf 12953559217)) (node (lf 1892547) (lf 9371954912317672259668) (lf 1892547) (lf 1892547)) (node (lf 1729451533659799616) (lf 5534689829625983565832) (lf 1729451533659799616) (lf 1729451533659799616)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 7969876222341210996748) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 963882476215304259) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845511) (lf 138550679928886) (lf 16040845511) (lf 16040845511)) (node (lf 132507057873101) (lf 792718756098211854) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 26939175854089) (lf 13086457872) (lf 9076861016248450646038) (lf 26939175854089)) (node (lf 9002857885867424759972) (lf 15033171984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 7527082325669036064814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 1130511269750145062) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 237595) (lf 864777994370547742) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 14362001436) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 8855401025763917086774) (lf 6241755165) (lf 6241755165)) (node (lf 16577667257) (lf 1130537660177088582) (lf 16577667257) (lf 16577667257))) (node (node (lf 7181033515) (lf 963865983540813870) (lf 7181033515) (lf 7181033515)) (node (lf 97926681079912863791333380) (lf 810734799177547806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 698139315229851656) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 8707538817509052563464) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3440927) (lf 8707691939896383438856) (lf 548871)) (node (lf 97318390292645) (lf 100066497462326) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964805) (lf 9298077834343338311710) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 1044909887320186888) (lf 7449927719) (lf 7449927719))) (node (node (lf 9195012228) (lf 3539287) (lf 6789077440436839301140) (lf 9195012228)) (node (lf 132503030849709) (lf 1144031961552699459) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513271053890715720) (lf 131955086458956) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 9298240007367613317292) (lf 828747553519894548) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46732801187861) (lf 123156241842192) (lf 8707755016679445807160) (lf 46732801187861)) (node (lf 105015777091751) (lf 954862082686615568) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401685) (lf 9371900848231422787630) (lf 5973401685) (lf 5973401685)) (node (lf 68727329169461) (lf 1130512369932877872) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15101075615) (lf 12886237248) (lf 15101075615) (lf 15101075615)) (node (lf 16980091053) (lf 1144013269854748700) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 9298239982621621616704) (lf 17114587351) (lf 17114587351)) (node (lf 8389566525) (lf 1108015261108060268) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 8781623031379431981064) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1008911880586788928) (lf 1433647) (lf 1433647)) (node (lf 5973286921) (lf 131952938975276) (lf 5973286921) (lf 5973286921)) (node (lf 13282160193960349040712) (lf 698140415009931276) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217707533) (lf 3342697) (lf 7969876226739257507860) (lf 42334217707533)) (node (lf 8929043885775664726162) (lf 1144052856904466556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 139654889193596) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 1130500273559961622) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832446984211) (lf 95662008287260) (lf 9076843027138708570180) (lf 47832446984211)) (node (lf 35737953558581) (lf 138546787188752) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007711) (lf 963869282075738164) (lf 1007711) (lf 1007711)) (node (lf 139104664461525) (lf 1044936279022436408) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10773348923200854310916) (lf 783720904101576748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292335) (lf 963886874261880860) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 1144037459110920264) (lf 942183) (lf 942183)) (node (lf 9408965512754617893054) (lf 5460875831733246869512) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 6789068428839538032652) (lf 10000375941)) (node (lf 131403519221931) (lf 117653516124227) (lf 131403519221931) (lf 131403519221931)) (node (lf 112713566560397) (lf 116560312827956) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 1062934733606715404) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879765196806) (lf 3219847) (lf 8560117995003019984918) (lf 9961448981879765196806)) (node (lf 134702591025331) (lf 918821190502694928) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406036) (lf 963864884029227052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584210993) (lf 828752501791981604) (lf 7584210993) (lf 7584210993))) (node (node (lf 3825393673) (lf 131954482479132) (lf 9076897092324469669996) (lf 3825393673)) (node (lf 1564861) (lf 864777994168942620) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 9372080995515052818484) (lf 2056395) (lf 2056395)) (node (lf 17114783927) (lf 1130534361507938372) (lf 17114783927) (lf 17114783927))) (node (node (lf 10847144912192639614982) (lf 1135001675037114412) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 581699) (lf 112160789856286) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 9372026971011221946454) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 7305577260705321746440) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9076861010750892507148) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 1135019264605519939) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130856783528134) (lf 116561118134336) (lf 130856783528134) (lf 130856783528134)) (node (lf 130307900154029) (lf 1130511268139532302) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140957193) (lf 94568939094032) (lf 9076861023945032040484) (lf 1140957193)) (node (lf 9002857885867424645268) (lf 810742494416699408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 9371756733043346669614) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587504) (lf 1130522264866586662) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269899) (lf 918821190502998046) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 17046683676) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 918839882200711232) (lf 16980386013) (lf 16980386013)) (node (lf 15638143161) (lf 1130531064315183192) (lf 15638143161) (lf 15638143161))) (node (node (lf 11745452171) (lf 1135002771931029550) (lf 11745452171) (lf 11745452171)) (node (lf 117111747289221) (lf 8855256897381701435422) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 738675560167014408) (lf 15638241477) (lf 15638241477)) (node (lf 3244303) (lf 8560027915313891016712) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 8560172030501967134728) (lf 1204357)) (node (lf 130304007577765) (lf 1008906383028650038) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028807) (lf 9298239963929923944478) (lf 7047028807) (lf 7047028807)) (node (lf 16040927463) (lf 1062934733338279944) (lf 16040927463) (lf 16040927463))) (node (node (lf 1122436) (lf 3490139) (lf 8707538824106122330132) (lf 1122436)) (node (lf 131953275027628) (lf 1135030262339436640) (lf 131953275027628) (lf 131953275027628)) (node (lf 1728595) (lf 131955623329876) (lf 1728595) (lf 1728595)) (node (lf 13503584177088541573166) (lf 1130512368053829652) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 116560313360530) (lf 138546787147792) (lf 9076861034940148318264) (lf 116560313360530)) (node (lf 135802102669463) (lf 918834384642424848) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 9298239972726016966702) (lf 53332287332425) (lf 53332287332425)) (node (lf 13724936101521842143284) (lf 1130531061630828592) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 15033958558) (lf 13691805772) (lf 15033958558) (lf 15033958558)) (node (lf 4362592287) (lf 918839882200645660) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 963882476215304264) (lf 17114587295) (lf 17114587295)) (node (lf 1139548161054703836) (lf 1108016360619688046) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 8781695088973470040072) (lf 2483101701)) (node (lf 61026184060943) (lf 1135012670153392192) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 105564793733166) (lf 15772262603) (lf 15772262603)) (node (lf 1621357445551800392) (lf 792718755963994124) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 112711552835717) (lf 3244399) (lf 8560181044298291658772) (lf 112711552835717)) (node (lf 29140480991253) (lf 100059182235664) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974708232082422267924) (lf 8264925065921484406828) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040911023) (lf 1130512368188047382) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488007) (lf 105557613084700) (lf 8781623065464292442182) (lf 100615985488007)) (node (lf 106115288719541) (lf 1080976068271767568) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 7822338320538517733428) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 1071957876786708536) (lf 2023543) (lf 2023543))) (node (node (lf 125906229502117) (lf 864785697394393132) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 1144030862041055260) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 7896161338824648720460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8523751521) (lf 6493893499862860808200) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 8781316788803793485836) (lf 13221666949)) (node (lf 131403519221903) (lf 131954482479176) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062970472097464516) (lf 138550545711156) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792478765) (lf 1098963530625744908) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911367) (lf 3506557) (lf 8707745990788493377558) (lf 96217938911367)) (node (lf 103916265447589) (lf 11677319184) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 7896125292435443646508) (lf 1761367) (lf 1761367)) (node (lf 7584194609) (lf 972867689868099620) (lf 7584194609) (lf 7584194609))) (node (node (lf 5972860937) (lf 139648916504604) (lf 5972860937) (lf 5972860937)) (node (lf 2056381) (lf 11543085084) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 9298023804341949300790) (lf 6510321749) (lf 6510321749)) (node (lf 135805995245751) (lf 1130538759554515012) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 819750800901554310) (lf 1144008871808360492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 131951999451166) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9372081019704308629600) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 9002677715489687502856) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 6789077437138304417806) (lf 10134610055)) (node (lf 62125695688749) (lf 1144026468625399884) (lf 62125695688749) (lf 62125695688749)) (node (lf 130856783495310) (lf 138551351017536) (lf 130856783495310) (lf 130856783495310)) (node (lf 139104396091597) (lf 1044920335231418382) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1543675923) (lf 105564055535632) (lf 9076861025044543668262) (lf 1543675923)) (node (lf 34638441930775) (lf 954857684640038928) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 9297978763947629002798) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913395) (lf 1130533259983028262) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164998020038606860) (lf 1008895937332641822) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 1008900880973791260) (lf 8389140541) (lf 8389140541)) (node (lf 1135030266232471756) (lf 1135012667535720512) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1108019664322756792) (lf 1130534362850115672) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 26941055131685) (lf 864790088998453300) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026932878448541828) (lf 7527136360068471586846) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 792718755695558664) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 7969741112153366380552) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 9076680864566774104072) (lf 1204359)) (node (lf 130303739076749) (lf 1135007169977540662) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 98967589650476) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1098963530357309448) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3162467) (lf 8781442893991406600212) (lf 13624254603)) (node (lf 1466419) (lf 1135039058432458864) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 131955757547606) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 1062934734143586324) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 139651063988240) (lf 9002902928456405270596) (lf 1237015)) (node (lf 135801968320663) (lf 1144014369366392848) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 7527091336166825705524) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664576213) (lf 1130534360165761072) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 319523) (lf 15033172035) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 116553870278684) (lf 8523341879) (lf 8523341879)) (node (lf 15101321433) (lf 1080980466318344264) (lf 15101321433) (lf 15101321433)) (node (lf 9335178535360133824700) (lf 5460866824533992112136) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 9003074032256896827400) (lf 4630618117)) (node (lf 61027123585063) (lf 1144021520621748288) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679437) (lf 123156980039726) (lf 1679437) (lf 1679437)) (node (lf 131957033582820) (lf 882790748511567884) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112161729912970) (lf 3277173) (lf 6494001593950499291158) (lf 112161729912970)) (node (lf 64325255864357) (lf 123151744991248) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 7822230229749414133804) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 1130533258909286422) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963857191810515078) (lf 112155286855708) (lf 9076861042636729712710) (lf 963857191810515078)) (node (lf 105565532897460) (lf 1144030862041055248) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 8265096207105371308084) (lf 1810587) (lf 1810587)) (node (lf 13798732086116386390102) (lf 1130512371275055172) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1026915284114751620) (lf 918841537910636588) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11806208975238779568176) (lf 1144037459110920220) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 9371909871923351961676) (lf 1876163) (lf 1876163)) (node (lf 8389533761) (lf 7969633025762309292040) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 6789140486433576091660) (lf 1006706695)) (node (lf 131404458746023) (lf 139651063988296) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 112162400469046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 698139315632504846) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 3506559) (lf 8707836062781040951318) (lf 783713206178758790)) (node (lf 134702591025301) (lf 589840) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003799) (lf 8855401020266358947884) (lf 65426781003799) (lf 65426781003799)) (node (lf 7584161841) (lf 792724804284579878) (lf 7584161841) (lf 7584161841))) (node (node (lf 1261056277933637652) (lf 783715955963707422) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 2056383) (lf 12885426204) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 9298077847537477845046) (lf 6241820749) (lf 6241820749)) (node (lf 16577896665) (lf 1062958374113345606) (lf 16577896665) (lf 16577896665))) (node (node (lf 8486322024707295297670) (lf 864786790463569966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 774706002158518302) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 698134917183275016) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 7231799291609604079624) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3375445) (lf 6789194530728616263694) (lf 13355901063)) (node (lf 35737416605713) (lf 1080980471888609364) (lf 35737416605713) (lf 35737416605713)) (node (lf 5167980561) (lf 14362001480) (lf 5167980561) (lf 5167980561)) (node (lf 139104127590573) (lf 1071941932995690510) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 13086818320) (lf 9002983982254581809200) (lf 12013723795)) (node (lf 65424633159703) (lf 1144008871808172048) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 9371810776238875213870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880275) (lf 1130537658029604902) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960965571011592206) (lf 1134996726899245086) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 1144009971319816220) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 9298077853035035983936) (lf 8523604055) (lf 8523604055)) (node (lf 1040507) (lf 1071984265065775208) (lf 1040507) (lf 1040507))) (node (node (lf 59926672416805) (lf 963869282075697204) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027664485213765386246) (lf 9371810767442782191646) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9003074085041038983332) (lf 882780298318929928) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375389) (lf 7231916385199915925512) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 7305739390291907379208) (lf 90117)) (node (lf 90673421184014633310388236) (lf 1144013272338382900) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15503777927) (lf 1134993975838048286) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 1130512367248523272) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140924421) (lf 3408215) (lf 8707908115977032499214) (lf 1140924421)) (node (lf 11216124835161333678096) (lf 1080981571400237142) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510157841) (lf 116561923440716) (lf 6510157841) (lf 6510157841)) (node (lf 8855504637150434525356) (lf 1130494775867523092) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3557007381) (lf 116553870237712) (lf 8707746009480191049784) (lf 3557007381)) (node (lf 93696104730989123407757334) (lf 864790088797028368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 1144009971320029230) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 882802294390292528) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14966579351) (lf 11544059948) (lf 14966579351) (lf 14966579351)) (node (lf 16980123837) (lf 1008905279020367900) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 8855446067257749012544) (lf 17114603743) (lf 17114603743)) (node (lf 2072701) (lf 1099008061853302892) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3260711) (lf 9076689871766028861448) (lf 1597579)) (node (lf 8707709976289488486540) (lf 918841539252813888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 116559775957036) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 698139315498287116) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932939) (lf 3228009) (lf 8560117993903508357140) (lf 42333143932939)) (node (lf 12282388627) (lf 1144046259834699888) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 139653010145376) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 747682760361295894) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3691175943) (lf 94568939094044) (lf 8707908145663846449220) (lf 3691175943)) (node (lf 9076653869361651826838) (lf 112155286896656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 9371810779537410097204) (lf 761939) (lf 761939)) (node (lf 16443547861) (lf 882806692436803640) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351717) (lf 17046986878) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 963882476215304220) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 1144031961552699464) (lf 942181) (lf 942181)) (node (lf 1148555360443678910) (lf 7969624018563054534664) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 5534689831825006821388) (lf 10000343173)) (node (lf 91277957943850287122137102) (lf 116559171977288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315496973) (lf 105565196386356) (lf 7315496973) (lf 7315496973)) (node (lf 15906726091) (lf 1130522263121756172) (lf 15906726091) (lf 15906726091))) (node (node (lf 81604190059559036492267526) (lf 3342711) (lf 7231952421693516349462) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337364) (lf 810734797835190288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 7896071249239915102252) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913457) (lf 747687708499165220) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675913) (lf 123158389325852) (lf 9003074085033454960744) (lf 1543675913)) (node (lf 516139) (lf 10603446300) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 8855446060660679245876) (lf 1728715) (lf 1728715)) (node (lf 16577880247) (lf 1062957274601717828) (lf 16577880247) (lf 16577880247))) (node (node (lf 10846928735012479320070) (lf 1008913530458210348) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953526449) (lf 100066161770526) (lf 12953526449) (lf 12953526449)) (node (lf 1892515) (lf 9298239993616737894484) (lf 1892515) (lf 1892515)) (node (lf 1729450434148171840) (lf 6493920521460625080328) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 7969885229540465754124) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 1080976068271767619) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966907023) (lf 139650191573046) (lf 14966907023) (lf 14966907023)) (node (lf 132507057873069) (lf 1130500273023090702) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140973577) (lf 86865915133968) (lf 8707836070477622345764) (lf 1140973577)) (node (lf 9002857885867424759956) (lf 16107044880) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 8264952088618760306734) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057856689) (lf 891803996086911014) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 253979) (lf 89620801454110) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 15033171996) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 9371909859828724056118) (lf 8389369885) (lf 8389369885)) (node (lf 16443580633) (lf 1107994370387132486) (lf 16443580633) (lf 16443580633))) (node (node (lf 11745468587) (lf 1008901984982138926) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 7084369466302363254814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1130484879457419272) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 9002686722688942260232) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 9002839845076273135624) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 918834390481076278) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 9371864810638310735902) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 1044920334828765192) (lf 7986798663) (lf 7986798663))) (node (node (lf 9195012228) (lf 3359067) (lf 7231799298206673846292) (lf 9195012228)) (node (lf 132504104607919) (lf 1144031966183538774) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271052548505616) (lf 138552156323916) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 1957999) (lf 882790749048438804) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 131948912074768) (lf 9002902921859335503928) (lf 117110136283269)) (node (lf 105015777091735) (lf 1080962874132037648) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348809) (lf 8855401021365870575662) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724936101522781798452) (lf 972874286937866288) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1573022) (lf 1335368) (lf 1573022) (lf 1573022)) (node (lf 1564735) (lf 864791188308672540) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 9372026958916594040896) (lf 14967038111) (lf 14967038111)) (node (lf 8389500989) (lf 1108015258960576620) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1089541) (lf 3391789) (lf 9002983960264349253640) (lf 1089541)) (node (lf 26941189349415) (lf 1080969474624847936) (lf 26941189349415) (lf 26941189349415)) (node (lf 7047028745) (lf 138550008840236) (lf 7047028745) (lf 7047028745)) (node (lf 1621357445551800420) (lf 738675560435449868) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 42334217805837) (lf 3195245) (lf 8560172037099036901396) (lf 42334217805837)) (node (lf 1482805) (lf 229392) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 6715398563727063498796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040943791) (lf 828747553654112278) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 98966985670684) (lf 9076861041537218084932) (lf 47832447049751)) (node (lf 3825655861) (lf 139646433034256) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 1080962874132201524) (lf 680011) (lf 680011)) (node (lf 139104664461493) (lf 1130531062167699512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10773348927598900822020) (lf 878297596391964716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292319) (lf 1008922871206674460) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 1135039055815114824) (lf 843843) (lf 843843)) (node (lf 8523849841) (lf 5534662808028219293704) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 7305577262904345001996) (lf 11074117765)) (node (lf 105015240155303) (lf 117660831105096) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629957) (lf 117659824472116) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1130533258238197772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 3416479) (lf 8707691947592964833302) (lf 96217938911371)) (node (lf 99517816152213) (lf 1134993975837704208) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 1080958476085690412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584194665) (lf 882795697320525860) (lf 7584194665) (lf 7584194665))) (node (node (lf 5972877321) (lf 138549404860444) (lf 5972877321) (lf 5972877321)) (node (lf 1548467) (lf 918821190502694940) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 864791188845625398) (lf 1663131) (lf 1663131)) (node (lf 16577781975) (lf 1098986071620747332) (lf 16577781975) (lf 16577781975))) (node (node (lf 88859811120685952352403462) (lf 1135001672419401772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 116558836432926) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 9372081014206750490710) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 7969660047360073564168) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 6493920524759159963662) (lf 10134560903)) (node (lf 1450033) (lf 1135019269370642508) (lf 1450033) (lf 1450033)) (node (lf 122059348295822) (lf 117660629778496) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104396091621) (lf 891797947900542990) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3288473613) (lf 107213926793232) (lf 8560172046994641551398) (lf 3288473613)) (node (lf 1499191) (lf 819749693805658128) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 7084369475098456277038) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507124990128) (lf 1044926383417786406) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10478020865789331144716) (lf 954852741804097566) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 94562832187420) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 954868679756546112) (lf 14832804045) (lf 14832804045)) (node (lf 135256306680024) (lf 1062968269717995608) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 15772016811) (lf 1144009973803499566) (lf 15772016811) (lf 15772016811)) (node (lf 125908377182341) (lf 9297978755151535980574) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241445) (lf 1130493675550572552) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 8707601867903835865096) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 8707745983091911983112) (lf 1335429)) (node (lf 103915728511117) (lf 1080963973643788342) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528713) (lf 9372026940224896368670) (lf 4899528713) (lf 4899528713)) (node (lf 16577798375) (lf 1130533257969762312) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3539291) (lf 9002686729286012026900) (lf 1138699)) (node (lf 1080969475564880044) (lf 1135030264486920288) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839167571) (lf 138552693194836) (lf 5839167571) (lf 5839167571)) (node (lf 13503584177088541540398) (lf 972862741596012564) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 954862087049461892) (lf 138551552344080) (lf 7969885260326791331908) (lf 954862087049461892)) (node (lf 100617327796375) (lf 954863182198259728) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 9372026949020989390894) (lf 6510288981) (lf 6510288981)) (node (lf 16980549875) (lf 1062946279485440048) (lf 16980549875) (lf 16980549875))) (node (node (lf 15033958558) (lf 14228414548) (lf 15033958558) (lf 15033958558)) (node (lf 8523358271) (lf 954868679756480540) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 1080976068271767624) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703804) (lf 1130538762373087342) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 9003056017858387312648) (lf 4630585349)) (node (lf 25841409253391) (lf 1135012667535679552) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 11677532206) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551784008) (lf 1130500272888872972) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 94567463469188) (lf 3285391) (lf 9076770943156391444500) (lf 94567463469188)) (node (lf 64324987412517) (lf 4832067600) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400518164) (lf 9371729710346070769708) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718383) (lf 1044920335768289302) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171532423) (lf 10939334684) (lf 8707908146763358076998) (lf 118208171532423)) (node (lf 12416639157) (lf 1135019264605519888) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 7896125296833490157620) (lf 1810643) (lf 1810643)) (node (lf 65428660084791) (lf 1130534360702631992) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 125905692565637) (lf 864785690951942188) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325151) (lf 1080981565829988380) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 8265096220299510841420) (lf 1892581) (lf 1892581)) (node (lf 8523751489) (lf 6789041405042750504968) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 9076464693983683182604) (lf 13221798021)) (node (lf 96218744414351) (lf 138546787188803) (lf 96218744414351) (lf 96218744414351)) (node (lf 990904631520952460) (lf 139650057355316) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930637) (lf 1130537656284774412) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480967) (lf 3539325) (lf 8781532967083465801750) (lf 10671480967)) (node (lf 103916265447573) (lf 12080021520) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 8265060173910305767468) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194609) (lf 1044925283906158628) (lf 7584194609) (lf 7584194609))) (node (node (lf 5973155861) (lf 139646432993308) (lf 5973155861) (lf 5973155861)) (node (lf 1564851) (lf 11677319196) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 9371810780636921724982) (lf 6510321741) (lf 6510321741)) (node (lf 140204310192311) (lf 1130522267014070342) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1035927981531652258) (lf 1144021519279570988) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 138549069316126) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9372081028500401651824) (lf 7315726437) (lf 7315726437)) (node (lf 3449251) (lf 6124994647185017716744) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 8781325797102559870990) (lf 11208351879)) (node (lf 35737416622097) (lf 963886874261880899) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071978770662473870) (lf 139650862661696) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104396091565) (lf 1130531059349127182) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 105557613084688) (lf 7969822198936891752496) (lf 10134659219)) (node (lf 31339772698647) (lf 1008900880973791248) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 9371765740242601426990) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896691) (lf 1071947981182058534) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663780156267462668) (lf 1080953531370700830) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 1080958476085461020) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1144019866924679232) (lf 6510338135) (lf 6510338135)) (node (lf 135255501242552) (lf 1098997064119549979) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 24741897609229) (lf 918833290969448500) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026937276495052932) (lf 7822284265248361283614) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 1130500272620437512) (lf 16443547845) (lf 16443547845)) (node (lf 3408153) (lf 8560036922513145774088) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 7969885227341442498568) (lf 1335431)) (node (lf 130304812884109) (lf 1144014371850010678) (lf 130304812884109) (lf 130304812884109)) (node (lf 5973286981) (lf 100067101294636) (lf 5973286981) (lf 5973286981)) (node (lf 16040911047) (lf 1130537656016338952) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3195235) (lf 9002803822876323872788) (lf 11476787339)) (node (lf 3691421747) (lf 1135039055815114819) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 138552827412566) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735783) (lf 1130533258775068692) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080563219) (lf 89620801110044) (lf 9076689904751377694788) (lf 2080563219)) (node (lf 7010591510958326464662) (lf 105557948629008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 7896026217641687826484) (lf 14564384981) (lf 14564384981)) (node (lf 139104664576181) (lf 1098975076504469552) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351843) (lf 15033983072) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 117653516124188) (lf 4228243487) (lf 4228243487)) (node (lf 15101305049) (lf 1135023662652096584) (lf 15101305049) (lf 15101305049)) (node (lf 8523800687) (lf 5534653800828964536328) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 9076861008551869251592) (lf 2483200005)) (node (lf 61026049777679) (lf 112155286896675) (lf 61026049777679) (lf 61026049777679)) (node (lf 5167996997) (lf 131953073193006) (lf 5167996997) (lf 5167996997)) (node (lf 1925227) (lf 1130511268005314572) (lf 1925227) (lf 1925227))) (node (node (lf 918828891447050372) (lf 3211639) (lf 7231871356900223533078) (lf 918828891447050372)) (node (lf 64325255864341) (lf 131948911755280) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 7896017206044386557996) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211053) (lf 1071941933532561430) (lf 7584211053) (lf 7584211053))) (node (node (lf 963870386419851410) (lf 112163272884252) (lf 8707908156658962727000) (lf 963870386419851410)) (node (lf 516157) (lf 1080987063388209168) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 9298113875234985246772) (lf 1827027) (lf 1827027)) (node (lf 13798732086116386390070) (lf 972885282054144068) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1026919682161262724) (lf 954857689941966892) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575609) (lf 1135039055815114780) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 8265105231896812109908) (lf 1876131) (lf 1876131)) (node (lf 8389402689) (lf 8559928836122088685576) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 6789194529629104635916) (lf 1543577607)) (node (lf 131403384938639) (lf 954875282128011340) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097415308) (lf 117659958689846) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110016824881924623630630988) (lf 698140415144149006) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9346855575561) (lf 3244417) (lf 8707908120375079010326) (lf 9346855575561)) (node (lf 103915996881045) (lf 13690830864) (lf 103915996881045) (lf 103915996881045)) (node (lf 65427317907479) (lf 9371909854331165917228) (lf 65427317907479) (lf 65427317907479)) (node (lf 925745) (lf 1130500274633703462) (lf 925745) (lf 925745))) (node (node (lf 1261056277933637640) (lf 810737553727979550) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1466539) (lf 589852) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 9371864823832450269238) (lf 8389369941) (lf 8389369941)) (node (lf 16577896633) (lf 1130533262130511942) (lf 16577896633) (lf 16577896633))) (node (node (lf 1400875) (lf 95668450951214) (lf 1400875) (lf 1400875)) (node (lf 46734143692805) (lf 7527046288075924013086) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693637) (lf 1130480481410842632) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 7305586267904576503816) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 7969786151448175050766) (lf 13356032135)) (node (lf 62126769446957) (lf 1135023662652096579) (lf 62126769446957) (lf 62126769446957)) (node (lf 7584096333) (lf 15033172040) (lf 7584096333) (lf 7584096333)) (node (lf 130307497500845) (lf 1130534357884059662) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 112155286593552) (lf 9076861030542101807152) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 810743593928343568) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 954858784151896110) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 1107976778201088038) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399830) (lf 1134993975838007326) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 864790088797028380) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 9371864829330008408128) (lf 6376054815) (lf 6376054815)) (node (lf 2072827) (lf 1130534363923857512) (lf 2072827) (lf 2072827))) (node (node (lf 59926672416781) (lf 1008905283517022260) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736542807803314182) (lf 918821190503039006) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 882790748243132424) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 7305703361494888349704) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3359007) (lf 7969822176946659196936) (lf 286725)) (node (lf 90673421238059478307651596) (lf 1144013269854871604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575395639430) (lf 1144001175227007006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 972862740790706184) (lf 7986864231) (lf 7986864231))) (node (node (lf 4899086345) (lf 3424599) (lf 9076861011850404134926) (lf 4899086345)) (node (lf 11216124835161333661712) (lf 1135024764781297750) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7583899665) (lf 117661435084876) (lf 7583899665) (lf 7583899665)) (node (lf 9298240007368015970476) (lf 792718756500865044) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5704491029) (lf 117653516083216) (lf 9002893914660080746552) (lf 5704491029)) (node (lf 93696104730988573316399126) (lf 98960878764048) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 7896125293534955274286) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 1130511270421233712) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 105014031999119) (lf 11678277678) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 1080962874132037660) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 9298167925027583557696) (lf 15101321375) (lf 15101321375)) (node (lf 8389566573) (lf 1130537662727225452) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1335443) (lf 3309863) (lf 8560262102494514708488) (lf 1335443)) (node (lf 8707709974640019669132) (lf 954868679756505152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 117659287601196) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 666609718919331852) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 3260777) (lf 8707691946493453205524) (lf 24740957921293)) (node (lf 16308953267) (lf 1144052854756982908) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 138554572243056) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194287) (lf 1130494776001740822) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838921751) (lf 107213926793244) (lf 8781695121958818873412) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 116553870278672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 918833285130944564) (lf 761931) (lf 761931)) (node (lf 16443547829) (lf 1130511270958104632) (lf 16443547829) (lf 16443547829))) (node (node (lf 10773132750418740527108) (lf 17046683715) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575583) (lf 1008918473160097820) (lf 12953575583) (lf 12953575583)) (node (lf 827427) (lf 1080987063388209224) (lf 827427) (lf 827427)) (node (lf 1148555360443547838) (lf 8559919828922833928200) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 6051198665889813790732) (lf 11074084997)) (node (lf 97318524510375) (lf 116553870278723) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551661581) (lf 12080185396) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 1044920335097200652) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 7305739397988488773654) (lf 9961448974183116652550)) (node (lf 93091568025196665124454420) (lf 819741997224149008) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406084) (lf 918828887084433452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 925807) (lf 792723704772952100) (lf 925807) (lf 925807))) (node (node (lf 3825393685) (lf 131952334995484) (lf 9076861061328427384936) (lf 3825393685)) (node (lf 417835) (lf 774706000279355420) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 9298239976024551850036) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 1130533261996294212) (lf 17114783975) (lf 17114783975))) (node (node (lf 10847144912193109418018) (lf 1080958479508570156) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 869299194305118384) (lf 105563719991326) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 9371954913417183887446) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 6789068426640514777096) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 8707836057283482812428) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 1080976073842098252) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040648847) (lf 12885491776) (lf 16040648847) (lf 16040648847)) (node (lf 139104127639757) (lf 828747553117241358) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3288473615) (lf 107212987154448) (lf 9002983975657512042532) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 16912449552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 8855247898978539700270) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124990184) (lf 1130512369261789222) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1302683) (lf 86866250981406) (lf 1302683) (lf 1302683)) (node (lf 2056347) (lf 16107044892) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 9371954895824997842998) (lf 15101305045) (lf 15101305045)) (node (lf 16443580601) (lf 1130538759688732742) (lf 16443580601) (lf 16443580601))) (node (node (lf 11611234443) (lf 1080959579020197934) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 819741998432305182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 698140414741495816) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 7305649318299359805448) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 7305793433487435923464) (lf 1106053)) (node (lf 103915728511141) (lf 918834384642531382) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 8855401012569777553438) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 1044909888595886088) (lf 7986798631) (lf 7986798631))) (node (node (lf 9195012228) (lf 3391835) (lf 7305586274501646270484) (lf 9195012228)) (node (lf 132504104607917) (lf 1080987066810892384) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513271053890715664) (lf 139651667968076) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 13503584177088541573222) (lf 1130511268542185492) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 98966046916740) (lf 131954482479120) (lf 8707836081472738623544) (lf 98966046916740)) (node (lf 101717107859607) (lf 1135006070465789968) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 9371909855430677545006) (lf 6510288983) (lf 6510288983)) (node (lf 13724936101522781667380) (lf 1130522265537675312) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1835166) (lf 1597512) (lf 1835166) (lf 1835166)) (node (lf 4362592311) (lf 1080963973643681820) (lf 4362592311) (lf 4362592311)) (node (lf 2089183) (lf 9372081002112122585152) (lf 2089183) (lf 2089183)) (node (lf 114852565098911132447113276) (lf 1130538762238869612) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 872488965) (lf 3457325) (lf 9076770936559321677832) (lf 872488965)) (node (lf 26941189316623) (lf 1080969471201927232) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745161) (lf 139649520484396) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 747682759690207244) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000834017446539126980612) (lf 3244397) (lf 8781532965983954173972) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 94560953008144) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 783720897994670124) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718439) (lf 882790749182656534) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615985488019) (lf 100066497314844) (lf 8560262136579375169606) (lf 100615985488019)) (node (lf 4362543159) (lf 954875276826345488) (lf 4362543159) (lf 4362543159)) (node (lf 679963) (lf 1135006070465953844) (lf 679963) (lf 679963)) (node (lf 139104664330421) (lf 1062950677531951160) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274414894044026257412) (lf 810742501865848876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 1080980466318344220) (lf 17114325175) (lf 17114325175)) (node (lf 843811) (lf 1144046255204073544) (lf 843811) (lf 843811)) (node (lf 8523849825) (lf 6051171642093026263048) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 7969660049559096819724) (lf 13221601413)) (node (lf 97318524477583) (lf 131952334995528) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 123157382692916) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1071941932861472780) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 3441021) (lf 7305793441184017317910) (lf 10671480971)) (node (lf 134702322573477) (lf 1144001175226662928) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 1144008871808401452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695729) (lf 891802896575283236) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5973155863) (lf 138546787147804) (lf 5973155863) (lf 5973155863)) (node (lf 1548459) (lf 1134993975837704220) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 7527136373262611120182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577781943) (lf 1130537660042870852) (lf 16577781943) (lf 16577781943))) (node (node (lf 100617059360903) (lf 1135014320024813612) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 117658348077086) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 9298240000213807661152) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 8559955857719852957704) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 6124994650483552600078) (lf 11208302727)) (node (lf 35737416622125) (lf 1144026466477916236) (lf 35737416622125) (lf 35737416622125)) (node (lf 130855441318030) (lf 123158187999296) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057823949) (lf 1130512367651176462) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3288473609) (lf 107214463729680) (lf 7969885243834116915238) (lf 3288473609)) (node (lf 31339772796967) (lf 94562832187408) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 819750794525327406) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507124957360) (lf 1130531060959739942) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10478164980977407000588) (lf 954849988058832926) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 918828887084204060) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 963875879145504832) (lf 16980353237) (lf 16980353237)) (node (lf 135256306679992) (lf 1130533263338471512) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 8633859947400709554314) (lf 1144009971319988270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026937276964839618) (lf 9371765731446508404766) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443613413) (lf 747682759421771784) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 7231871349203642138632) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 8781532959386884407304) (lf 1597573)) (node (lf 130304007577741) (lf 1080971125167358006) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745223) (lf 9372080983420424912926) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 1071941932593037320) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3318163) (lf 6789194534027151147028) (lf 1006739467)) (node (lf 131954281685166) (lf 1144037461594194016) (lf 131954281685166) (lf 131954281685166)) (node (lf 14430150867) (lf 139652204838996) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735787) (lf 1044920335634071572) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087049461892) (lf 139648916504592) (lf 8560181070686570725444) (lf 954862087049461892)) (node (lf 135801968418967) (lf 1080963973643681808) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973385289) (lf 9372080992216517935150) (lf 5973385289) (lf 5973385289)) (node (lf 16443662549) (lf 1130533260654116912) (lf 16443662549) (lf 16443662549))) (node (node (lf 1835200) (lf 15033172003) (lf 1835200) (lf 1835200)) (node (lf 4228309039) (lf 1144019866924613660) (lf 4228309039) (lf 4228309039)) (node (lf 6510338137) (lf 1135019264605519944) (lf 6510338137) (lf 6510338137)) (node (lf 1139548161054572732) (lf 1130538762775740532) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409392645) (lf 3506479) (lf 9076842994153359736840) (lf 1409392645)) (node (lf 61026049810471) (lf 1144019869408149568) (lf 61026049810471) (lf 61026049810471)) (node (lf 1925323) (lf 112161863598126) (lf 1925323) (lf 1925323)) (node (lf 16175145191) (lf 828747552983023628) (lf 16175145191) (lf 16175145191))) (node (node (lf 112159649513604) (lf 3482023) (lf 8707908119275567382548) (lf 112159649513604)) (node (lf 64324987412501) (lf 112155286536208) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530437) (lf 810742495758942252) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372026984762366017710) (lf 1130531059885998102) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782210711) (lf 4832387100) (lf 9003056051943247773766) (lf 118209782210711)) (node (lf 12953526455) (lf 1144026463994478608) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 8265060178308352278580) (lf 1810635) (lf 1810635)) (node (lf 69826975162423) (lf 1130537659237564472) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 810742502000967812) (lf 94568939323436) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1581121) (lf 1144031961552699420) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 9298113888429124780108) (lf 1925349) (lf 1925349)) (node (lf 8523620417) (lf 7231763262812585050120) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 6493929530858903093260) (lf 7231862348606289805445)) (node (lf 131403384971431) (lf 138551552344136) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062962225558880396) (lf 105565330604086) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727060930605) (lf 1107970729880502284) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222791) (lf 3359103) (lf 9076680872263355498518) (lf 11745222791)) (node (lf 101716973625493) (lf 12214255632) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 8855355984270085161004) (lf 48934106488855) (lf 48934106488855)) (node (lf 925801) (lf 1062939682415673380) (lf 925801) (lf 925801))) (node (node (lf 5973155849) (lf 10940039198) (lf 5973155849) (lf 5973155849)) (node (lf 1564843) (lf 12080021532) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 963870381587365942) (lf 8389402717) (lf 8389402717)) (node (lf 9372058511608756486326) (lf 1044943975603830854) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1035923583015338118) (lf 810743601377476654) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 139648580960286) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 96767426125872) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 6493929528659879837704) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3178833) (lf 9076473702282449567758) (lf 13355835527)) (node (lf 62126769446959) (lf 963886881576763476) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510190665) (lf 13690830920) (lf 6510190665) (lf 6510190665)) (node (lf 132507057627309) (lf 1062934733740933134) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 107215269134352) (lf 7969876242132420296752) (lf 12013707411)) (node (lf 65424767508519) (lf 1080958476085461008) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 7896071250339426730030) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 1130534359494672422) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302559) (lf 1080950779504255006) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 1144008871808172060) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 7822338327135587500096) (lf 8523620447) (lf 8523620447)) (node (lf 134155989614776) (lf 1062977065811017832) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 59926403964965) (lf 954862087988478004) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 8855301933377975222302) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 828747552714588168) (lf 16443547813) (lf 16443547813)) (node (lf 3424537) (lf 8707610875103090622472) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 8560181037701221892104) (lf 1597575)) (node (lf 6936768500368374268044) (lf 105557948653632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028805) (lf 105564659515436) (lf 7047028805) (lf 7047028805)) (node (lf 16040911015) (lf 1107970729612066824) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 9076590799171296296980) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 1135039060579942512) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 139652339056726) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 1071941933398343700) (lf 16175194343) (lf 16175194343))) (node (node (lf 3691175955) (lf 86865915133980) (lf 8560262135479863541828) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 918839882200645648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 864790089333997620) (lf 15101272279) (lf 15101272279)) (node (lf 16980549861) (lf 1130537658700693552) (lf 16980549861) (lf 16980549861))) (node (node (lf 1368227) (lf 16107462768) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 131948912115740) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095064) (lf 1144030862041055304) (lf 123709958095064) (lf 123709958095064)) (node (lf 8523800639) (lf 6493884492663606050824) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 5534662810227242549260) (lf 4630683653)) (node (lf 91276186993368266130636814) (lf 112161125400648) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 42336231399437) (lf 138550143057966) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 891797947766325260) (lf 7315742795) (lf 7315742795))) (node (node (lf 112161729912964) (lf 3228023) (lf 8560036930209727168534) (lf 112161729912964)) (node (lf 64324987297813) (lf 138546786828304) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 8855247897879028072492) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946225) (lf 1098963531296833558) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 963870385950048390) (lf 116559171977244) (lf 9003074076237361938520) (lf 963870385950048390)) (node (lf 499755) (lf 1135039055815114768) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 9371900851529957670964) (lf 1827019) (lf 1827019)) (node (lf 13798700558169410289718) (lf 1130522266879852612) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8412526040113556504708) (lf 954857684640227372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575601) (lf 94568603549726) (lf 12953575601) (lf 12953575601)) (node (lf 1925351) (lf 8855401042256591503444) (lf 1925351) (lf 1925351)) (node (lf 7584096321) (lf 8707502788712033533960) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 7969786150348663422988) (lf 2617319431)) (node (lf 131404458745999) (lf 954875276826345539) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040681671) (lf 123157516910646) (lf 16040681671) (lf 16040681671)) (node (lf 110016382146554406048989228) (lf 738675560569667598) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175854093) (lf 10939334723) (lf 8781695096670051434518) (lf 26939175854093)) (node (lf 134702322458773) (lf 14227767312) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 8855446056262632734764) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192107241) (lf 1130504672680280102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1261056277933621256) (lf 819744752982736926) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1466523) (lf 13690830876) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 8855392018564662329398) (lf 6241820701) (lf 6241820701)) (node (lf 16577798361) (lf 1071965573368102982) (lf 16577798361) (lf 16577798361))) (node (node (lf 3154485291) (lf 918829992434565166) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943860034904130) (lf 783713201413275678) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 698136016694919176) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 7969669054559328321544) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 9076590795872761413646) (lf 7305658333200028598407)) (node (lf 62125695672337) (lf 1144030864524427348) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510190609) (lf 16107044936) (lf 6510190609) (lf 6510190609)) (node (lf 139104127393965) (lf 1107970730014720014) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161436819) (lf 112155286855696) (lf 7305793459875714990136) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 95662343831568) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 963865983540854830) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16309182643) (lf 1130538757541249062) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960982613777399822) (lf 1144003926154002462) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 98960878764060) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 8855401031261475225664) (lf 8523603999) (lf 8523603999)) (node (lf 2089211) (lf 1099005862830047336) (lf 2089211) (lf 2089211))) (node (node (lf 59926403915789) (lf 1080962877555081268) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 954849988058873886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 882780302010253320) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 7969786148149640167432) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 8560117987306438590472) (lf 90119)) (node (lf 90673421238059478307602444) (lf 864791188510081078) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 4899528773) (lf 7896125284738862252062) (lf 4899528773) (lf 4899528773)) (node (lf 7449927751) (lf 1130522262853320712) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205138888510980100) (lf 3490135) (lf 6493929535256949604372) (lf 9740205138888510980100)) (node (lf 106114751783085) (lf 1135024762163740739) (lf 106114751783085) (lf 106114751783085)) (node (lf 7584096273) (lf 123158993305676) (lf 7584096273) (lf 7584096273)) (node (lf 9298226494919463764140) (lf 1130500273425743892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704687637) (lf 117660831105040) (lf 9076680890955053170744) (lf 5704687637)) (node (lf 101717107957927) (lf 918833285130780688) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 8265096203806836424750) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329300533) (lf 891809493645049904) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 8191210140077751713934) (lf 12080930868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 1135006070465789980) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 9371954901322555981888) (lf 1827031) (lf 1827031)) (node (lf 8389566557) (lf 1108015258624950299) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1597587) (lf 3326247) (lf 8707836055084459556872) (lf 1597587)) (node (lf 8707709976289488437388) (lf 963875879145463872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047159881) (lf 123156845821996) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 1130484879725854732) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3309929) (lf 7305793440084505690132) (lf 42333143965709)) (node (lf 16308920467) (lf 1144052852273938499) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 139654083887216) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718443) (lf 792718756635082774) (lf 17114718443) (lf 17114718443))) (node (node (lf 30238650327059) (lf 95668450738204) (lf 9003056050843736145988) (lf 30238650327059)) (node (lf 1515577) (lf 131948912115728) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 954862082686779444) (lf 1007709) (lf 1007709)) (node (lf 16443416757) (lf 1130512370469748792) (lf 16443416757) (lf 16443416757))) (node (node (lf 10773348927599370608674) (lf 17047249022) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114341567) (lf 1135019264605519900) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 1135030259721961544) (lf 876647) (lf 876647)) (node (lf 1148555359906676926) (lf 8707493781512778776584) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 6493920523659648335884) (lf 13221568645)) (node (lf 97318524510351) (lf 116561319460936) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 112162266251316) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 1130531059214909452) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961448981879765196810) (lf 3187075) (lf 7969822184643240591382) (lf 9961448981879765196810)) (node (lf 101716973740197) (lf 86866250678288) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 954857684640268332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584210993) (lf 1130500274499485732) (lf 7584210993) (lf 7584210993))) (node (node (lf 5972877333) (lf 131948912074780) (lf 9076870070726705397868) (lf 5972877333)) (node (lf 94905178124558540946620442) (lf 819741997224149020) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 9372026952319524274228) (lf 1728667) (lf 1728667)) (node (lf 17114783959) (lf 1071964473856475204) (lf 17114783959) (lf 17114783959))) (node (node (lf 10847144907794593103878) (lf 1080971124496269356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565315) (lf 10603790366) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 9298239994716249522262) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 7231790284410349322248) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 8707908114877520871436) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 1135019267223158860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845455) (lf 112163071557696) (lf 16040845455) (lf 16040845455)) (node (lf 139104127639725) (lf 882790748645785614) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175837705) (lf 1335312) (lf 8707908128071660404772) (lf 26939175837705)) (node (lf 9002857884217955877012) (lf 17046683664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 9297969756748374245422) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587504) (lf 972868789379727398) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269907) (lf 918823944785068062) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 16912449564) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 9298239977124063477814) (lf 15101305037) (lf 15101305037)) (node (lf 16443449529) (lf 1044953871208480856) (lf 16443449529) (lf 16443449529))) (node (node (lf 15772000427) (lf 1135002774548742190) (lf 15772000427) (lf 15772000427)) (node (lf 125908377247941) (lf 7527091324072197799966) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 1130485978969063432) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 7969732104954111623176) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 7969876220142187741192) (lf 1138821)) (node (lf 97318390243469) (lf 954863187500105782) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973286983) (lf 9371909846634584522782) (lf 5973286983) (lf 5973286983)) (node (lf 6912794663) (lf 1130531058946473992) (lf 6912794663) (lf 6912794663))) (node (node (lf 1122438) (lf 3440987) (lf 7969669061156398088212) (lf 1122438)) (node (lf 105564995961004) (lf 1080987068958376032) (lf 105564995961004) (lf 105564995961004)) (node (lf 1513271053890682896) (lf 123159530176596) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 13503521126143666995246) (lf 891797948303196180) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 116558232961156) (lf 138549404860432) (lf 9002983986652628320312) (lf 116558232961156)) (node (lf 135802102669479) (lf 1144013269854748688) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 8855446057362144362542) (lf 5973401673) (lf 5973401673)) (node (lf 13724904574675183108148) (lf 1044931880975925296) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15033958558) (lf 13690830883) (lf 15033958558) (lf 15033958558)) (node (lf 4362592303) (lf 105557948629020) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 954875276826345544) (lf 1826975) (lf 1826975)) (node (lf 139104664527069) (lf 1099009161364930670) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1409359877) (lf 3506477) (lf 8707908112678497615880) (lf 1409359877)) (node (lf 61026184060967) (lf 1080971125838446656) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679563) (lf 100067235512366) (lf 1679563) (lf 1679563)) (node (lf 1621353597059760200) (lf 1130494775330652172) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552835723) (lf 3162479) (lf 9076680871163843870740) (lf 112711552835723)) (node (lf 31339638579221) (lf 98959536390160) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 7895990184446622285868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773452463) (lf 1130511268676403222) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532435) (lf 105564055535644) (lf 8707836089169320017990) (lf 118208171532435)) (node (lf 4362543157) (lf 1008918473160097808) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 1144013269854912564) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298262528114529304756) (lf 1130533261190987832) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99517413499013) (lf 819749701120606252) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 1135023662652096540) (lf 12819226783) (lf 12819226783)) (node (lf 942187) (lf 1144052852273938504) (lf 942187) (lf 942187)) (node (lf 8523849793) (lf 6124958618387998687240) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 8559955859918876213260) (lf 11074183301)) (node (lf 131403519221927) (lf 131948912115779) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886822541) (lf 131953475846196) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 1130534357749841932) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745222795) (lf 3473789) (lf 8560172038198548529174) (lf 11745222795)) (node (lf 134702322573461) (lf 11543085072) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834291348) (lf 7822338316140471222316) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 925805) (lf 1130512369127571492) (lf 925805) (lf 925805))) (node (node (lf 3825377289) (lf 138551552344092) (lf 3825377289) (lf 3825377289)) (node (lf 1548443) (lf 1144001175226662940) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 7822284278442500816950) (lf 1810525) (lf 1810525)) (node (lf 16577650871) (lf 1107993270875504708) (lf 16577650871) (lf 16577650871))) (node (node (lf 127005875364007) (lf 1144008874291871788) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 123155906297886) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 9372026976508780085344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 8707529810309797806088) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 6493929531958414721038) (lf 13355786375)) (node (lf 26941189365777) (lf 1144026463994478659) (lf 26941189365777) (lf 26941189365777)) (node (lf 130856783528078) (lf 131954281152576) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057823917) (lf 972862741193359374) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035244958226898321416) (lf 100066497314832) (lf 8707908129171172032550) (lf 10035244958226898321416)) (node (lf 31339772796951) (lf 918828887084204048) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 7527091332868290822190) (lf 135804250415255) (lf 135804250415255)) (node (lf 132506990739632) (lf 1062940781927301158) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10478164998020038606868) (lf 963857187447791646) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 963864884028997660) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 1080969471201968192) (lf 16980353229) (lf 16980353229)) (node (lf 135256306548920) (lf 1071975468972752984) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1417261) (lf 819754099167117364) (lf 1417261) (lf 1417261)) (node (lf 954875284410613892) (lf 864777994706092062) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676933) (lf 1130494775062216712) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 7305658325498614562824) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 9002893888271801679880) (lf 1138823)) (node (lf 103915460010125) (lf 1135007172595253302) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964745) (lf 95669054717996) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 1130534357481406472) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3514795) (lf 7969786154746709934100) (lf 9597722763)) (node (lf 131954281685164) (lf 1144037463741677664) (lf 131954281685164) (lf 131954281685164)) (node (lf 16309199059) (lf 123159664394326) (lf 16309199059) (lf 16309199059)) (node (lf 16175194347) (lf 1130531059751780372) (lf 16175194347) (lf 16175194347))) (node (node (lf 116560313360516) (lf 139646432993296) (lf 8707755023276515573828) (lf 116560313360516)) (node (lf 105015642742935) (lf 1135007169977434128) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288969) (lf 819754093060210740) (lf 6510288969) (lf 6510288969)) (node (lf 16443662517) (lf 1071953478740197424) (lf 16443662517) (lf 16443662517))) (node (node (lf 303139) (lf 15033720928) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 112155286896668) (lf 4228309023) (lf 4228309023)) (node (lf 794713) (lf 1144026463994478664) (lf 794713) (lf 794713)) (node (lf 1139548160517701820) (lf 5239505895649074839560) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 8781713103371979554824) (lf 2483134469)) (node (lf 34637770711055) (lf 1144019866924638272) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663115) (lf 116559910174766) (lf 1663115) (lf 1663115)) (node (lf 16175145189) (lf 1130504670935449612) (lf 16175145189) (lf 16175145189))) (node (node (lf 918828891447050372) (lf 3195253) (lf 9076861015148939018260) (lf 918828891447050372)) (node (lf 31339638464533) (lf 116553869918224) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 7527082324569524437036) (lf 134704738771155) (lf 134704738771155)) (node (lf 1974385) (lf 1062934734277804054) (lf 1974385) (lf 1974385))) (node (node (lf 819742003734659206) (lf 13086818332) (lf 9076843028238220197958) (lf 819742003734659206)) (node (lf 12953526453) (lf 1135023662652096528) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 7896161325630509187124) (lf 2056413) (lf 2056413)) (node (lf 69826975031351) (lf 891820488761327684) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1026919682631049378) (lf 918828892922937388) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362543153) (lf 1080987063388209180) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 8855401037858544992332) (lf 1990885) (lf 1990885)) (node (lf 8389533793) (lf 7305550239107557474312) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1105927) (lf 3408193) (lf 7969669056758351577100) (lf 1105927)) (node (lf 131403384971407) (lf 139646433034307) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464460) (lf 12214403126) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722466349) (lf 1130538755796418572) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745353871) (lf 3383707) (lf 8560181045397803286550) (lf 11745353871)) (node (lf 134702591025317) (lf 12885426192) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 7896161321232462676012) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584161841) (lf 1071946881670430756) (lf 7584161841) (lf 7584161841))) (node (node (lf 1261056275651919880) (lf 774708756708950046) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564827) (lf 12214255644) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 7896125297933001785398) (lf 6510321693) (lf 6510321693)) (node (lf 16577896681) (lf 1130531063107223622) (lf 16577896681) (lf 16577896681))) (node (node (lf 1035927981061849222) (lf 819750800632234030) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 6420241643651337650206) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 129752774959212) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 6789077433839769534472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 6493992582353198022670) (lf 11208417415)) (node (lf 62125695688721) (lf 1080980466318344259) (lf 62125695688721) (lf 62125695688721)) (node (lf 7583932489) (lf 14227767368) (lf 7583932489) (lf 7583932489)) (node (lf 139104127590605) (lf 1130533258372415502) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161191059) (lf 4832387088) (lf 8560172052492199690288) (lf 14161191059)) (node (lf 65424767508503) (lf 1135001672419213328) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 9298023799943902789678) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662515) (lf 1098969578946330662) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551816850382935736334) (lf 1080971123556745246) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 1080959575597105180) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 7896125303430559924288) (lf 6510338079) (lf 6510338079)) (node (lf 1024123) (lf 1130533264412213352) (lf 1024123) (lf 1024123))) (node (node (lf 26941055082509) (lf 954862082686738484) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687899719) (lf 9298023791147809767454) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369543845) (lf 1130504670667014152) (lf 15369543845) (lf 15369543845)) (node (lf 3490073) (lf 6789194527430081380360) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 8707754990291166740488) (lf 1204363)) (node (lf 8707709976289488486564) (lf 107215269199936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4899512329) (lf 11543314476) (lf 4899512329) (lf 4899512329)) (node (lf 16577781959) (lf 1130538755527983112) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3178857) (lf 7231952420594004721684) (lf 1155085)) (node (lf 12148170899) (lf 1144046257687216240) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 131956428636256) (lf 16309182611) (lf 16309182611)) (node (lf 132507192058031) (lf 1130534358286712852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3691241495) (lf 1335324) (lf 8707836088069808390212) (lf 3691241495)) (node (lf 9076653869361651925142) (lf 1135012667535654928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272277) (lf 7822284277342989189172) (lf 15101272277) (lf 15101272277)) (node (lf 16980549845) (lf 1107982275759226928) (lf 16980549845) (lf 16980549845))) (node (node (lf 1400995) (lf 16912769148) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 138546787188764) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1080981565829988424) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 6789032397843495747592) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 6493893502061884063756) (lf 4630814725)) (node (lf 91277957943850287122169894) (lf 112155286896707) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7315497029) (lf 139649654702126) (lf 7315497029) (lf 7315497029)) (node (lf 7449960523) (lf 1130512367516958732) (lf 7449960523) (lf 7449960523))) (node (node (lf 1171471) (lf 3252619) (lf 6789194535126662774806) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 139646432673808) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771093) (lf 9297969755648862617644) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211049) (lf 1107970730551590934) (lf 7584211049) (lf 7584211049))) (node (node (lf 963870386419851398) (lf 117653516083228) (lf 9076861052532334362712) (lf 963870386419851398)) (node (lf 1007677) (lf 1144046255204073488) (lf 1007677) (lf 1007677)) (node (lf 2056415) (lf 8855401024664405458996) (lf 2056415) (lf 2056415)) (node (lf 17114783987) (lf 1044942876092203076) (lf 17114783987) (lf 17114783987))) (node (node (lf 1368103) (lf 963864884029186092) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 95668115193886) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 9371909876321398472788) (lf 1990887) (lf 1990887)) (node (lf 1729451534465237088) (lf 9002650693891923230728) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 8707691942095406694412) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 954875284275494988) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13624729743) (lf 131953610063926) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091627) (lf 747682759824424974) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973581) (lf 4496523280) (lf 9076843001849941131286) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 14362001424) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 7084360467899201519662) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107185) (lf 882796796832153638) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 864780749256523806) (lf 1269787) (lf 1269787)) (node (lf 2056371) (lf 14227767324) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 9371900852629469298742) (lf 8389369933) (lf 8389369933)) (node (lf 16577798329) (lf 1130534361642156102) (lf 16577798329) (lf 16577798329))) (node (node (lf 3154468875) (lf 954858789453594670) (lf 3154468875) (lf 3154468875)) (node (lf 97926090784102505085681668) (lf 7084360459103108497438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1130481580922486792) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 8559964864919107715080) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3539285) (lf 8560172033800502018062) (lf 1122313)) (node (lf 62126769446929) (lf 1144030862041055299) (lf 62126769446929) (lf 62126769446929)) (node (lf 7583932433) (lf 16912449608) (lf 7583932433) (lf 7583932433)) (node (lf 9298240007368016167116) (lf 698140415546802196) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 112163272884240) (lf 7969876246530466807864) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 918829986595848208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 1080959575597318190) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 828759098861748272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546511) (lf 1144001175226966046) (lf 10671546511) (lf 10671546511)) (node (lf 12953559221) (lf 918833285130780700) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 9298122889031309770816) (lf 15101321431) (lf 15101321431)) (node (lf 2056435) (lf 1071986464089030764) (lf 2056435) (lf 2056435))) (node (node (lf 90671650296583557193433100) (lf 1135006073083625524) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503909063) (lf 963857187447832606) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 1130511267736879112) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 8560081958509419560968) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p32050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x493630a83d124994ace33a86eaa56309348db52718b82170c014460b87920be4305928905a749c4438411785a6045a957c3d10bca4ab6026844f07e1113622684490a994aae2c3854ca3730f4430991b8a553181c90a52a7809202d227fc4ff104d4a9639f85cea5471bdc1b352a18b3e47da94fc8531185226e464889b0b614a764369216a537007c05d521b8c1a486a94cc30f03ad4a5e1e3803307c54a5626882eb027947ae1e791eaa527183c8fb52918fde201a947c1eb06cd480e9018862a51b00cc931528b8332183417c81c8a513066430781c8a50f185c8de5285833a075a368c6d125070edc1415281879e17a41f9527f845a071a93ec87124e2071a93dc0490f4d49e612791b6a4ef499c3145275801a00742f984bb07e5084e0068019097a043a105c21304160d9a939d17d10d949c644a8824a4d721c49358628a4df14f4228526d8b8a1ad2935c895114d49a63179267a42a47a444f5265845e071a931c3c70bbe12941f152618fc213fe429887324290fe61e483f889fb13f429d84fea4bf125427d525d8de617cc2e7525b894e0f8a8aac3cf22a949660249222a4af0be492352558786062a305c60b09ba0ff23efc8950fbd0c8e30f806f08090c861908353064547760cb91dca48f06649235253808a0236037808ca4a3066417a81c923f618c2927c8210fd322fc3f4524d89da1012925c011001a04da924c00d0271491e301806503910ba63a3874902750b96174834b05c945ee03d917a8e7316c439c889b119222ea922c58d0d421e828c3c3b1230d490e92187bb0f6a32a2921cca10f5e328a09fc5370a620eb43d2413b827e006409d51bb8e9246ea920c19b009606d291fc42f08d51a26079810c8d0b1a242da8684919f233c416c8b5105948f6300862ea477077412044b98972153291cc097016548de1d4831aa46b173401452338b6616d435a523181522e92917c853115148b62f7916ea457231c43592148353065c01b81fd035148a63208686a44f025c06c5225812e02da0ecc19d0c4207626e7c3a31b9d211e4628846a447025c05a522182d202d290fc4970dfd22de46488b6a43b067c0f28028a3ef017c8fb521b85ea072290cc01b0b9d485e307921587920fea909c3c900ce0ff2908c817117322cc45c520f853a0d9a906c34f06c20872905c051021d48260ce861d0b9d481e42e87d889cf03ec27384a0a40b16042354813810e204c901c8c90fb54806451883b917e20ea8ffc62d23fb071c8fdc85d113d47e6463883690eb47a443a51f787920fec043886b118e1f628fac42b0822380a8f9c1e304bd2336466887d918a21f28f8c0d908d547be1e7804707e547b62e7877f0df215328f5c05107e50f861e383e0a3d3231c43551e78a72152c22951e5832e06a28f1c06b0115477e3bf91dea3c30f1c2eb841d07c1477e37a854ca3bb0adc2ec803b0355476e2eb84210c5d47660f1809b01b1475e39687948f4f03cc08740bd8b220ecc3d340b98172003c05e51d58efa16243a987a4a3a7058c1cb811f02f547461d391cf8efa1cfc3d247298e521c642e747978efa0e9c2c187a50c320e0c2b487970c8204426e8c5831b99373e0f1828704c937363be83a70f4d361e2708d858fa620226c1cdcd1b0e360c3d58d849b9b37446e787af1b9937463d987b91ba147362b78796a39710d43c0858d0d4e1e9c1aa864a82231dec3ca87970de617b42e740918222004408b408f8122003404751c980d6023a3e5c05107dd1f2600587cb0f91471e3be873f0f4a14ec37f47f5918a1fd28e2c5e907d9470e36185fd0c6147063cd8c80a37f17640d451bd833a0c340eb51bb875a1e8a8dcc4eb080946de0ce861703a9094e04d825301b1467639e85a30c5d00260048001233946d61528366a36715ac22b51b1853a0c728d5c17f235603628d7c051235b130c08951ab803e04e28d4c8c7113d1ea63be87a8a34f0f3c0cd8053005146962f7844b07d9468e2b5854ca343227c457c8c7115d39ee73d8e790a99467e2fb805307e1219e44a8866903705fc09b801f01b11f46464881284971f4440d409d82d20272122c24b048a0d9a8cec5d70c5e45cc1f1519b8c36188c13051998ace465e2178452a32b1df43d351938c42075a8c8c6b32315463e07c8136a31b03cc09b518b885e11ba8c4c0d704c9461e3be858d0d661e9a8c2c19d0c4607628c1c38107891f9645f87e4915b22fc45651818ace114a46dc8bf11b545fe3bd8796a2fb2324431517b8c46075a440c8d7110120ae465882a910f225c44347d38fa622128bcc867112a20628bbc38122ad45d642088c50ff91e8e3be87a2a2e7218c46488a0a2e309fc13a8afca2df1904340516d83c60982468d14f11a145ae192835b04d145a60cf81a106cd455e0f182229997455c59382791995459e1a682608ff7215c3f7c8cb0ff51f563ea87ee907f232c41f516587a60f542a65163892613828b0c0b1035e08928afc6550409457614e915a973f0dc41b78b9ea2b7078c1c28366a2b305842b1816ea2af09ec13f8aec99db0e3c1c68ceca2ab17cc1f9489990222176463881c8faf1f5c42e47c78f8e22642d84833916a20ca418c8d71061454e24a84c8a2a32154402c8d71009203644b880c91ab235c46a514f8faa20023f5c7fb11961faa8a6c64b06c215328a5c43508d1) (ReplayFast.packedGroup 6 0xd9a9b3c6cf09154d962c9818ca6c715a43c853618ba61b2c314535f85b213129aec88b0ff14d6e44f9318a63f4b7c36c931ea6674b7c36c9332a4d74854360926aa6b3227c9abd1e9242d4d5636a9318a6a7159c228487590ea122a9a8c5d50c5d4bde01c92f6a69f1b64319534d8bbe0f8a6aacbe517fe047c6aa4be5824a04845f2533390ba4cca169d2e305a60ff29a5c4bd07e54d2636a862ca68f1b54319534598f204845e353438b1e0eac0c3534186920c9299fc5e907e14cf6116925ca677011c046530b85e64c2a99cc46f085e026604c80b4a66f167c1f0533590ee2192999c89f0c6718cc2cf8630a663130c8aa532f80de457a996c591030d4cae2c1859ca65310cc04e4ecf9d9a3b3c2a6516b875245aa3e6d2e30f9a2092993c44107c14c962f286dd0c714c8e3b184cca64311ec63e531fa3f64c6298ed3190bae00f4450917d07c54b7e03092dea637180c0e353198bae18b298bc61b0809493e030822d038e493c064530ba42e0b4c94452f788824782977c7750de61dca92dc06324b521ce4399216a5ab175431952c18dfe173a93ec53b0a8611aa92ec0c5249e071a92dd2170c1e08b4439c873104e071a928c24f23ff18740ea51d7812a08ec96081caa37f160491f51ab8c4610128afc615080945368b292ee91af180c92848cb80924c2a464c60323fd231e2e992d4918b180c97b48c18c0e49f240dc071103522fe03891aa916b1e048a648b386f6457a44ec05925bd225e30888c8912b017493f45a580ca1692449c3cf24b9182e033860a9123065c8df485f8ef6475a3cbc7971ba105be0b0816e82ef058c0bb417d82c605f23c6c7770f19069e0cb81a6835b065c0d641a5832e06920d5c197035505c60b0817082e705840b9416b82c205aa0b6c16102d90f761e383dc87bf0f1c1ef43e5878e0f920bdc16302f505e60b18178839706640e541c38332070a1fec3c907f9071e0cc81c6838b06640e2479f8ef21e7a429c42124b5203e42f880e9007217c4014851912e21423fbc8970fed1f3e42987ce8fc3214c3f047cd912a1f32438c89510e11fb645a87ec90832314420484f9196213a3e2c8cb0f89222e46b888a9087235c421488f9166230243bc8bf10ed002e463800a8b6322742d8452f912614ba446c88f0a5d222e445852e90a32244297484f911a14ba1a3c851068d213642783468f8b21341a3400b8f8a002a3e6c7cd00151f3e3e7800aa553018c954531580d64aea944c06725110c8e1e88322a43f1dfc90f41a98bba06a2273c3d509cd49163be9244a42f019c90b51cd8ef647323e5c3cf0f9546961e791a4a38b0f3c8e251bd80ee46f2129c07304a51bfe3bf86fe83db067c0f647a18efa1e823d2c77d0f4907560ce81d483a706740e941bd833606f20ddc19b037506de0cd81b68373066c0dc41d1833a07421f7c3cf07dd192e3c0864a8f2b1dec3ca47938ef61e4a3c8c77b0f210aa60d082a889430f5425041b5833606d20c3c165030d1e663bd879887e30f3c1f843ed879e0fb28c9c07723254a1e03b9286a56301cc95851d5875a475205ec77d0179461603d9184a33f0f3c8cf52f586b60d5418e51db8842476a113c5a10d1d0726301819925ea0722110c221069a089a989c53508dd4c463da8d46a61f0254062530d8d4a1bb292dc03d24b54c2e0869309803e02ca964c3d109d60c8a94ac6410cfd46a63009295235248f2956c5ef255921ae14a915b052d20760cc8601079248f444f88c7103a21ac96481c8a2bb0ea48ae480190020d1c44b8850a60f0aac089482790a6209a982c3af03254a560cc83c9103a21ac0e4929507f94c0e1838366a3fb06648e1822f23f94c062178456a5ff01a404551ff833208bc36191fea5fb47ec31652fb808e478a97cc6190c82173a8edc03d23b645cc92d52f7a4364bd68fd862ea327067418c9192a5e7163c978c42f08d1075e0ce81d703aa0c1c1225299833a4a6243dc8cb10f5496e1e385d724b51fee3fd83b8a5df477c2a680fb094112e626084b8915317fc45452ed833208ec0e352eb89520f8e1e383e2a5cb0f4403d92e4a5d31afc31652e780f210161e88404a5cb188c20252d18c3e4b42971c19903910fee1e482eb07f64a2293ec199255208ec93e52618c0249821fdc82710a60fea8cec0db010d0fee43983fa9187180490a48a99152230c8ce517b833a45ea970c0cf005149960cc9264910b14bc44288c5111d45ee186917aa5bf180c93f52dd8bae17f4361862ca5b7175491e52998c424a6296cd173247948be3f0922f0c594b5e91787e0a5ab1b3431652d380de4afa926c0792499118e231854ca5a30f4403c84f508092326370863891570ed40c54471919222aa236c46d0a7a11c23f3c8c70fcd22c645f88b0a3f347e4140428383320a0a967c5e923d54b360bf8138a3d712f48f5484b91ae212c1a352cb87860a5a93fc19924fd4b2609283fca58f16042ce52c58bca190436e8682a58706748bd52c1a49e031294fc73d253e209a267c74f0641132e2658533099d4afe021808aa57b1d3c27e43f3879e0fca94ec0c50fd221ba431c8631192019c94e4283838e0a0c8fcd1f9103913fe307806709fd4aee020808a8b4b16942cf82f303914ab61e792aca57301243d3818b032a15940c1859ca437066490d52b785b2024295ac79b0d19)) (q (ReplayFast.packedGroup 6 0x38c0769085276343ec1079238a74303cc93bc2d5021921d6047903b00be451c00191450bfa21d4026912b0bae49dc00193a1228949ae114931b21e121d643a926aa74f451c00191450bfa083c0dc85d10c5d49ae1fa846ca4cb12f43e54875812e023c81d805f228e000c8a285fd24ca00c487480b5247210e410790fb0d8203b443a5265811e40ec02f9147000645142fe809323ee17442ec80ed21d24ea487d40938bfa49aa001c08f2076000c87d80ed012548ae2f183e123ca10e40f79224818b48ac4084093818a44e42da9147018a44e400190fb01264e748784093a4ca44ac8a380c52272181c047903b01263e347c48073274e43a401891f6a74f014c9d8533d80a24cc2932d147018a44e4303808f207600cc8fb40c5811e40ec062805b00ba43849f990f0818b50140498075011e40ec7c68f890fc603140158031006600b4874912b20d217ac1f9919f22be130422492aa8fc7023c81d8429083e4e9c89f40c5800643ec8a386c9011e40ec04387db0fb21f748be885d107621dc3f180c520d11f8e3f1804f00a243a4993912a8fc7122c21c8441267e44aa062d147000643ec34990f1012601d430a80c503a9118e22f84628d27182493240c58092000c87d914701261b24114828103de48e2049c00321f6451c047903b210a016411880e10d2644443f1885d23d21f9ca0b90f10c2e0314049809520d2507c89c807b25860754184826503c64cf402480b2a67b42143499111011e40ec8a3800321f61f8c42e941721e24a1c9fc47e38d264444a11808f2076000c87d80e100b2451c3ec87e31022021ca139069012a4ff485b93f7028644e48708607250e4cf487853fda84e41a4047903b27fa508c2f4805128420fc4874843903ee02b2a13d423011e40ec2da913927ee42dc024942121d2509c89592cf085244faa13c5b522724fdc85b85e303564794155942583de232aa11c08f207600ac018802f21d242dca10c5eb27e30b540dd4693811e40ec3498033005e44ac85b92cf27e1507e2da92a8a82f182444a52838572505a349c00321f6451c118808f2076038402c940d0fba20ec36392828d231a442d38692a81b023c81d940d010d507621c941b8bc60f82a00c609005a036ca005419829e4442a0bc5e10355504e15b8c44a64f178c99353eb805a47da001d3eb000641a4047903b01d22b629f6c607005a03a48fb53eb811e40ec9f693eb222244fc9ab941322555056218864aa7eb185431c53e1853a0c7a9d2c5df09524e929abc08f083e40ea95cd3570fb1000e047903b2572444400190f12562421407193e127e2023c81d92b1210a01648a39415225600cc04387d923d24aa49fa5415811e40eca09d2cf2817053c85b53e1811e40ec20f8413085244ac89c913f009a17a41f9807b27c1000e8889147011e40ec02e860928164214071823b038e20843f480c50006500ca06c41f0852053c895913f259e42daa05d1470c12502ca06541182fe4382a07c22901b1503604b808f20760174888940d02fe503c03880d9227208a4439540f811e40ec92693f0a81b06fc88890e106420bcc62b540b811e40ec20f8413085244ac89c913f009a17a41f9807527c3146c8af52b987864f84281808f2076054485b814b25724382a04c08f207600ac01881b921d1501e2f4912aa80b4fdc85b54038c120174071940184764ffe0439207038d4ff689593fb8ed2108c89f53f9a7be43829f3c08f27ce40ea9fbc08f2076050c0a890e1249a44fa9fad139011e40ec9f990e10292052c9f09110a7e7023c81d9287249a44449f8c155227d4fbe0a190e0a5d74bac8a453eda7c24fae047842920754fa603b93b0a7cf05449f053e5811e40ec0a4814322220b5485b53e38c4607529f0c769227d16d604784132075085e2c9819483af085c10781b9248216cc2da82c703ae091400b81d303da0c241b353df828642da10bc2d1042d4f7636c84110c594f6e075844125ee1b6499a53d990ee122a9ebc44108aa30829eac44118e949ce21c921524e60f829e9d35721e14f4601b81f723c94f3e01e82b703554f3602291e2911b21f444653cb8bea06ea9e4c2812403480431953c78a6213ea9e2c727243d4f0e2f581b8a70b1f449c253c1914e18ca955c49525554efe01f85e327760adc9dec869049606aa9ddc4a707c54ee69ab8810a76f1b649dad3590c59085e10b81b4a767178c8f2917907c54ec630b85eb250a07540dd915d03714ebe2fb81baa75b0d5411153ab8bee06e29d4c20f03714e9e967912aa74b218c1f153a380d24afa9d0c6bf228d4e7e2208adaa60f00fc1f181ab09464c1a98fc603263d116e42282fe88ab115429a845aa73b183c033822f10e54dc601e9370a5b3175c96c92f6a3ff096c8ff539b87560c7a9ccc4a3272f0aac04853798bae4de497b53958e26173a9c9c6db09154e4621c867ea71f0e841e2538d905a21329c0c5a127014a7603192a904624a729c5c29d05bd4e2631081d4a70f07ac2e751738a76150c23740c9a2e618ca063c0c9000e031a9c2c8a10c5121d643a9214a6b747a49ad53838a82152c235538184621a3a9bfc6010bae49a29bec5bd0cfd4dee2c78186a6f345cc31453778c064cf29bac593031d4dce21f91e0a66b4cd42455371894e0f7a9b7c5850b394db62b3859ca6d710bc2285369875a) (ReplayFast.packedGroup 6 0x75c89580330982021c3ed87d122fa13a42d2814921c203cc3d39307094643a41f182dd0bbe45222d2c4b9011e40ec842805903ae44ac01984c1010e1f6442e87db22fa13a407a90f101221a2425190e10b4a0f8a260c7e3210912e60eb93572255118609387c883af13a407a90f1011e40ec84280591f0e3e2c2608461227e4b3c8a284b921d200c411b81d70fc7023c071903a846f1764018860300b21f6c3ec87d110ba22440d5889d26364b8c14d8373046608dc25fc84b1052081225cc4e900a2118489f84bd0bee0fca230c4e9210a023c81d84b9228a038c3f184608973023c81d9085085a038c230c46109d20144047903b210a0164043814b02aa00c48709111274243a2230c0f521e2023c81d908500b21f643ef885d114e11848a28603085a4cc497184bf235a4442230c7d923d2130483484e900a203d487880031f1a3e242f487e3242e44e41f883f30892118425c53318fbe229c07a90f1011e40ec301842d0c5d1306274805101ea43c4842808f207613048a28603266245242ea9397227e10b404092d70c5d4e5e260914509d2014499891490baa023c81d908501b600b402c84bd07e617dc87493970fb6075a9cbc08f207600b43e89397035546b607a90f10c0613a402882f321c218bc07985d90baa43a48a482dd235913062f484e900a20fc421784e90bd201441f984c107e2027c22b44e9811e40ec85b84e928314e0615b81a489d342dc047903b210a038c274534990c60f82274d3e7228a03d48788603011e40ec017908500b213a404387df114e4d548959349097f17442ec85d521d2452402993f287f317dc9c041d78856021a07ac08f207603d48a284bf22224a1c87093df01ea451425f9111250e4fe487481d707f244aa9fcc04f28410fe6870808f20764b3c1fc41d781ea451425f91112846023c81d908503ae43ec070805927f220643ef93fb010d4fe607a9145097e44443b291490bc2508c047903b210a075c87d80e100b24f440d590690556509c04387db012245f49f4c4a307c512fe047903b2822023c81d81d721f64fa4874803101ea4514842805901c250343ed87d1250645240aa814f227e42dc96784bf225649ec2f193d120d14c1e2f19306a7d3023c81d80f5228a3e347c493f927d2013ca0553f9811e504481d52eb8dee0aa28d7c58d0f490966024811484ab17442fb85f525d644aa07ac08f2076000c30e80f5216e09548de941884ab023c81d93f901eb13a4047903b03ae43ec84280e10006187402c8f8d1f1203d403b80f303aa4a1412c8255061a0c4c1b39111280e43a401885d92852021c3ed917d0fa24c1c94181ab2256452415591aea80f013c16d868881eb13a4047903b210a075c87d80e100b2438407a9407284a00ac018803321d24ebc8955425811e40ec842805903ae43ec07084e921c203d4a0380870fb61f44a1590e9282e2244a129068a85713a4047903b210a01640eb90fb01c2021c3ed917d21c203d4a0391490baa013c0dd85f722560f8c2518090a80f45242ea82ab285a1f6c3e8942b0356501aa15c08f285640eaa16c08f2076021ca15c031280f4f9487440f5a1c2023c81d80f505b2501a07ad08503ae43ec08b90e9285203d40865429811e40ec024805120d244aca0b842510321f7c0404117809e17d416e81ba81eb4384047903b000618747c68f890022006407a81d5250a096412a831f06ce045c25f83f8a83f01341f754178bb24f429e0c1f7159d4e9e3ef93c0a4f3180420c8031245f1764917519d8c9207b21fcc14b227d075e001861d210a46748a292790dc201ec03b913921c24e9c0eb87d923d244e4047903b210a01641fc84d5227e1da4a03c14922214e9e047903b081a501c31c519da10a023c81d919d0856075e047903b00b2020483481d721d200c49d341d78006093c30e808f20763e347c4804b03aa075c03b911128230524870519d811e40ec215919ca4d70eb43d2519d8fbe229c9a351478bb217f4361938527a1020601680592339000e001914721c2023c81d808100ae017402c805f21e2421489c93fd227e05fc93553fd89da46aa935c08f207605440aa90b722220c348c64081a4d6023c81d808120d200b43185147a4d6023c81d808120d200b402d80030c6303a40434003a4d6451c00191450bfa1f7c45386c10c614fce16b81baa703014c1f952e9805a17f407486c1245f48bc043526b80064514274c08f085640ea272c4e909ca1532040c003228a023c81d842b010121d621c83e08103000c8a2938121d217648a385fd010221d43ef88a725d10206047903b00ae016c02e8059010243848789085000645148a3817f244e09349fe4875a7e6023c81d8087000645149c090e90bb24fcc43a9139228e17f4047903b0d82038c31690851142227c03a87d110ba22440d581ef0556232c85b8143029e50248709111244e45ec93553b1809249ec34484a305564ef41f15381a7e6023c81d93b1210a01649c093a781c6021a9c0d3b1210a451c00191450bfa1f643ef93a7115e229c87d86c3270218b2a04c08f2076050ca0853b180964ec48a38003228a1b04047903b04d64fde07693f6a74f012c3ef88a7274d501611d931aa7e7023c81d802b006200cc874912b0bee4fcca02820f281150168a38003228a4ff636093f78dd22b8a9f9c08f2076))) (q (q (ReplayFast.packedGroup 6 0x152c0b3853902d251240fd9447135600a41e78459136e111476f822d1ccd51267168e211c5608b40fc89aaa88f50b40fd834f06c2088c4c1543782ce05a4a1b5443a85a0d3c1b082230a9614e422b816702d2510c0fd89b7287a0f3c01494458b760fc2a21c16702d2059436994451c5607e44db943d079e00a4a2189c4a88b059c0b481650336469c014943d14ca510e35280d8a883481c04354378372066c2dc8028936f059c0b489b7137200a2a16c34f06c2088c0b38169285a00a4724819b1daa07dc4919437136e029c47454378a9614e422b542d869e0d841118e490a9614e41e784591e8650b476a81f7088226e2a18c54b02ce14e40b4819d00520f3c2dc845928623924a1b81b91da950fe30091f6a86f07dca1b54318a72152c1e78459286214e42a583cf08b207e44dc943d888610fc71c543b8fa250e6450862aa86316e4a1881fb286f26e4a1ac92511d7029c47554338c4e1ba2a18c1b91c5526ae0b38169135626a4014542f83f238aaa16c5b9037150ae090817890bf15b41c3885ea8530b5c0db466d815605c2330c6610cda173aa13c58b0e9e04d427d54258f02191c2a654238aae218a085c10b0e4e132aa10c12f026600a2a0cc5750ef205842ab884e837b0b740de541183d20992a06c3cf07a61142395c66b0cbe173a38dc71b0e56173a19ec5572815081e2a1853d09f5080e103833d0405502e1bc80a502e15026203841f200523362ad87090f1a23349f7540789ca11aa9f7c4930a1212ba2e2c36d04da4fba295c5c50e5d06f62fa81bc887714ac21d84ac84cf1d1c2c487a484c7099c1aa8262a7f71d1c92253f380ea10129f7c1dd04094f9e326917ea7cb19c422853df8d464f423ebc7d70a5d4f4e2c193d1876246529dac56922fd4e961d1826083a718840e953998e120b0a9cbc38322fd4d5e03981d0a3574b0c2364437a5a246ac18e409d886e02729a6c5f1037145261bc88290e12200c4699148a4db16fc93653498df212828c6c30d00ee4632998c5f1036d4c1e3a487a4a3ff1de43bb8daea35b203441a482f905e453c0b951a990620902138c1dd04e208128a4c6590abe1e32160c34503e20b028a2c6a3237544fe39087948cc719bc33185cea1c30e2487051398e9e13ea895c29d05c5444638f90f0a1f717bc1f950f1871243a62b48794908f211c40450e18ad23e1a85bc61d03a54216401887ea0d3087481dc5f103753e361ff85ce9f1703fc1714f878ce645fa431c10302dd218624a84c4909b049417f483d8566212a414c3730ab202ac0848172903b184431c46498fde1fca2dac04f036916962f193d089ff01140dc44c18bd218e21fdc60f038d0c2e9e880e710250b4e2cf81c684ab176401887db0fb21f4442e889103564c6c1b981dd01e903ee01880e71026505a07ac60300ba4c6c12a92e2800703d4001846501f5095614d8395048220cc42641858c06176436c862c81f744e40c28003011e40ec12a914501f61b8487d80ed15b103ee12a91450006184407a84b921e2183c0c2808f207603ec87480310c7231f42e885e9225647dc168c47f26910b1e2c187a484ab03ec87485d9030a023c81d803101ea000c12a8c7d05a20b1c40891e503de09f487d825105210b460c28ad8858f06141fd425581f643a42ec800301ea12e4878860f030a1adc9da418581ea000c23285b5227103ee07a8003011e40ec07d8465082644e207dc00301ea03ec232913881f7130400180f5097243c4047903b1f1a3e2412a91450bd60b4c85b802f09fe03ec2d290e10c920b1c16b82d1229220740dc882909d244ac1e7921d06ce061418581369053023c81d860f00ba03d4430885d23d24a241fe82eb09a250240a0481d811e40ec0178053274a44aa324c4ff011e40ec16990b7005e09548a285eb000603d425c90f10376014c8958765274a45222d2c08f20760b4c9ef40fb89fe023c81d82d3216e09548a285eb0006184407a84c103363e347c4801103760b1c16b82d127de009c00f80fb0dfe173c324836704ba061406c44ff811e40ec1699419216d13a6254934c85a709548a28003098203d425c90f1009e508427480f30c1e023c81d805d01ea05fc966918d09a20bac16943fb800603d425c93d284ab000c07a84b921e2183c047903b00ba09549f290e107f64a240e382eb0452206a1fdc00301ea12e427f90f084ab03d42d290e1103a42dca0490e1000603d425c90f10c1e023c81d805d04aa06ec1fd924a84ab023c81d802f10c6095240ec4c1011e40ec00180f5097243c402e804f01e606ec2e891a88b4b023c81d800301ea12e4878805d028642dc02785a48983023c81d800301ea12e4878805d001a01d4038913921c213048a2841927ca16960dd85d1103913a600180f5097243c4870930b2221130607a807121c200342f593e5037512e603991fe83af212c41e82c281eb12e4047903b210a01640eb912b0066130404387df114e03d42749355228913a6047903b210a016425c81d7225600cc260808709d21f6c8be85a481eb13a425c808f2076421402c81d7225600cc26080870fb645f407a90f10c0645142d2c08f207600cc3b48765227e498c8a444e9a22212e4047903b210a01640eb912b0066130404387db0fa245f427485a5009e43a42f187e387c64e640d545a58972023c81d908500b2) (ReplayFast.packedGroup 6 0x11c78153d79d4e4f5c0219455828e3a129ebcea7029637c253ac04700863c0c4298e848c6302b47878a750c624f5c2158df0a7af011c20e8f02a46b059c0b284ed027118c60568f0f14ea515c0158e310a9614e43188047008a010c7818ec51d0a114c97b844110d2092c0d5810316b918c60568f0f14ea515c0158f0b1c6237c491a863127ae515477f54578bae176478180531d895156a2a87611e3d51563ef88a7285f17fc31753d78fb61f448be93d725ee3c0a9ebc05300a23b148ee8e84a46b017c02e805b1e0e3b649fe8ea694eb29d47854cb982ce05a42e5923494eb02b47878e31000e0d840b3834f02d229d4014819b033a16ec2e4821d1d8a3b6401b85d90c0632e49eb942f0c5a22843e881ab21f612f425d8e85057a3c6aa17c5bb136e10441f98f070a3610129ebc0ad0daa3c3a65cce310a9614e47818453083a4de435b868294eb02b47878e310a9614e41e78f0308a610742208a40815b38c42a581670a7205a40568cb900520f3c1e88f031e0e114c22084071481134e78583d11e0e0f3c78185410a72151c3b2875f1e36131478f84f7094a134c53a52718ec61e528f3c71f0f2932e6718819b069e0d8410e8983123e029447349b782ce05a49384445866a062a15dc79b1b2d02b615d8f0b015a3c0c71884451be226ac0748423005605940278ec5264e21a43f0808702aa052c02e8eff1d4e463476c49ab82a23a1240cc6170c7111160568f0305763c2c0218e85094e151c29c84c71c62479c2208c82857702b47818e310576185478391e70882101c63a42bb815a3c0c01580071c620d841a782bb0086013c6f8821d1d8a111478b80e9083e4fb49938f0710d249343f08ea700b6021a222c5e50a9614e436e864108a61a0a15dc007264a02b478b8e851e060d3c2a083570a720d742a387630eba1da478d84cd232a3c7c77f82e309521e6c15d8d3c815b011c0288df11d0a26dc3b49428800f26ac65c8f131c62111478189b700a63b140fe80471be200ac0d4881510321f943ef93d71e1e110c074842b015a001c04353d780a638c4028834f06c2088c7628f1303fa3a141a7853906ba1d8c3cc8f1b05ce0af43c28cbe936f01447428047285e37c2222ccb91c623c4c4d5834f06c2088c2a5853907ae111422c89b703fa3b14022804f1be23a149eb942f82a23c2a9ebc04f1d0a0f5c29c854727ae06dc2fa8f1b099a12a4698810317414f5e0228df1009e0d3c1ae8c75084a3c3c3b493d705c550a60a78efea7af108c3b18f0a936f14e42a583d708b232e47188f13069e0d8411189b696d72bb45b580a719894e062a0846a997332e44d594291c2201141a7836104464e047a18e49285e4f5aa14ccb9069e0d8411189ab27023d0c724802b01ce219c76a804f28523dd4212945528ae3d642328f7f0d8617f49bc5457884a50faa2accb9069e0d8411189ab27023d0c0158e4910ce3b5402794291eea109473a80810fb645f497b54299e86107c7a188671daa17ac74c94550fb645f42748f832852053c796545581ce05440a180871ed63adc02f924d1eb1219e2d2881910ce107c99353819c9200ac029804700a250bc76a8e111d32039c9c081511ed6050c75b94551eea2244408885d02ce05940a7924b02723cb417584ed061a3d649448eeea8ab00ac0a18eb7249a3d6402f8413010d4e0672487db0fa24794a0b93810bc23dd479687651f05333e667810516d9514604a80dd015932e61a78361044626aca288cb903f6152c29c8457088603ac5774cb98056152c29c8dd9008e011402184591c7250bc71594551c8a32e4a1e87631c4638e429c85471c82131c2538cce9973388c7158e39069e14e41ae85471ca20b9c2668cb8a8ab224440c886726e55146a2889ab0056059c0b486d301da51548d38e39287a176c20f933507c15156a2880ed0da626ac0158165285e38ac2ee9455102a20ec4558284a8ab50bc8f28e2aa8a710ac2328f5499ab1bbc66a54518886039c0fd834f06c2088c2a5853908ae2bbaa27d203010d32e625482bd19715136a268053008e37a2a26cdfb008a3b2aa25cead1e465126186924aa86f107c7a3543582ce05940a781431d923a84a19c30d026d50c641d83b7050950b696b808693a703646ee49cd82aa39024e3ce23028638a2118c23101ba0a024dbc445184126ae1a78361044650dca16834f06c2088c0b3854106ae14e40b49431289250bc4db89ab04c20674014944b286a393435e89c7286639148ca917f13a627343cd87851caa1d5c728544ba85e24944758e48935750bc4d594430a96059c2a08169288e067401483d108e550bea25942f1c915126a18942d069e0d84111854b02ce0d5c29c816908b20f3c014819d04c2510ca2389ab28965124724544b83ee07ec76a5447a88e08c41168ef2a88f152c2a085390a8e397c1178e7aa88705a40b280d8a86350b41a783610446152c0b383570a7205a40b28f131c623c5c762944703fa11641e78029033a098476c89ab04760364730542d869e0d84111854b02ce14e40b4942d1e2638c4a188ec503fa511ca218458a88f3b140fe816702d226dc2228f0328870f3c4c18028a86338c4789834f06c2088c2a581670a7205a40cd91a7005211647818445137224ec05288fea85b0d3c1b08223286e0d5c1a78361044650c4a21825f285a)) (q (ReplayFast.packedGroup 6 0xd742298dfb0836110470291b9249a38741928de505f233ba2d2c7e50c2a1692347c7e50c2a16940c78ded1bb202b41b08167069e0d5c0b482611c2a08bc34791a7043a37a40fb8cac8d1f37642a5853908a637ec2208c34850717941ae85470c82173c3b2875f0dfd07260a88ee6831f02b407687e50c2a063c716805d03920a0c71580870fb2217434985a51c990a0e0e4818f1c5a017405680ed02ce05a48d3828311d23934247c087240e1a4a0e4c18f0fca107c2148e391c824b3c92689c6831f1f9430a848f0d1e063c2148ee7259e493474081431d45063e24787e50c2a1a3c1418405000e17940c7842903910a0e3f28615104a001a0e4cf6f259e49340e4418f80ba05a40b391a7015a03b40b2822f0c121a4c410883b10ee10a4364828305020ed40fb818f1da2164c28c848d08720fb2347c0ad01da001c2a5853908a61694a1b889500ba1a4c41088b11076182411785e5069e150429c8165199a1adc141868f05020ed431d81ef031e1a1c938859c999b179431c4895883e3b7a2d2d325000d123e05680ed0fca185400385e507a2152c1b0834f0a72123c22985a50c821b74341867f043a066c2e7868d8e261e522d2c02d07a2059c0b485a5033600a4027868d00ba021c3ed87d922fa21743498f471d3a110427493711f1e1d8c7b7468d8b4a05a40b383d1033600a40278e8102860544751924d1dcd1696016868d1dbe3b0c2d29179264d1a36016805d010e1f6c3ec87d110ba1a4c76b85a51e8d123e05680ed0fca001c1b08167069e15041ab8169234e087444a848f00ba016c7798ec31d4607dc96887a91df61e6c666448f82d2059c8d3802d010e1f643ee88af107621dc75e8ef31d861b240fb830b091e0a142d0859f0f6a1a3275ec02d010e1f6442e816902ce469c3498ed703ee307a44ac615104b1b7426047e5807202b41b08167069e05a47228e0b1dd6039c3f28f3f234e08749e08ed28fcb20947bc805d01ce00b4220841f010e1f6c3ec917d10ba0f842cf88950fc9209602e80e7005a059c0b486c9045e1a4c410882510761f7c140808703ee107c76991a71e7d3a860a78f289d1f05447b34e6fa8923aca188ce2d1de63b8c1888e5e9c5700b40198e3894eb181c8fb49639132071a474c031005a38aa3f2c4651ce11c6602781bc8daf38042058dfa8073001c36b8641007202b41b08167069e0d742a3816911ba0f3c2f791a7043a258c6ec8de903ee00dca0b8411084e03ac40a8e011c0a1f9430d8465262e3774275945111d210e42e783ed0d0e1c6437f4963885600e236bc03902ce05a436b91a711bb10ac20e8dfa8daf00e4056842b1bb238546f486c30bfa1764a1d941683933a740a18eba8073072405680ed00721b5c57148a9828648d47564039815a072401c80ed115200b446e8963287e152c2a085390a8e3b3c07d914700ba01647ae8ee3097239aa4dacf3710a63b2a4b1c02d01da152c0b3853902d2469c22993d5126750fc79b48dd839202b401c88a90a96059c29c854702d20f4446e89331da2066c8d380291e76114c0278441098e3a4c5cb81051b1d24ce07d914700b23dbc2328e6e91bb02b401c81c91152189c37686b701da4e9c0168081010e016c91a84651cb522a607686b71c8222a44998e2b006223743ef88a70d6e18ca46ec08700b62372499c8a907a2059c0b4819b0052013c711814311bb48d471448a982ce05a471e88a90c02017c8d38e39006650b498c48a99c5638f4429c05f24f1209e2a5854108d11a2603388c88623025406e929c839337640e48dfb27b602b20e4cdd9015a059c0b48310807302b40b38169007207246ec8dfb0623469c1888de8839302b40e48e39269e039c01688a70fbe021c0aa814b00be01747918ead1e6e45ec76f41c9815a059c0b491a7039238ac2ec8031269e22843e881ab0556052c0a88e291c4618c6028868883930c44073816902ce469c0e4802d02ce05940438155029601747648ea128663b0a188d4170fa20c4201cc03901590b6602f83fc807300e40e4c7df114e4d3a01cc03903920b648be831085b300cc2eb885307c6498c25182d925ee38d216cc63101ce021c16c805d1dee4adc74042d985b218c671192b71ca10b660b280e7010e052c02f8631231a024416c8ebc8c633a3c8bd8e7e8c5f059c027810e807307246ec8df5007217fc3018e1d253237b201cc0390bae059c31791db114237848be87d107c6498c2d284a31c3237a416c804f022907262eb8167039218bc8ed88a122fa1f440aa8dd91bc200e42d283e324c637a42518e19009e0b7408a41c983920c46450934e8393180c300816702d245f43e8885302aa37647008ded1bc216940ce8de9009e0f44014411b8c824822056c0ad069e0d5c0b283c5031502b631880ad1e1e059c0b2811b027204dc175830d06223b6478f882728b2515c0e4942f00ba22846f8917d14e9209e2a385030a8213dc1e88f1f0c0613440b3816902ca109c014819b1d8a17640e488a900c2209c73081c5a81e071208dc63102ce05a475393d711ba0f3c08d8029033a3b6246ec50328aa1f360b385390a8e043c9af810c82373a9c0568f0f0c0618c49eb84271c620d840b3834f02d20f3c8d38029043a3b1401b80650332059446e8933136a258c050811b023e1f329ebd3d70c61516621684211be2) (q (ReplayFast.packedGroup 6 0x3ee07d808f1c22152c29c809f08ae107c8cf8f42824f0f0c77340a381f6023c70880e9001639d42a58539013e115c0b381690146469c9cf8f42814700b402e80870fb247a442e87db0332152c29c809f08ae059403a80711eb23adc1e4860f25120ff4095812917922d0c05187c881f7023c708802d01d2002c6eb815f1daa049c7ba842b0bb2225c777805d25d2021c07d8254912f002c73a809f000f05a40b28073000e093406c4867849a01cc9289276824f3b544338f43024e0d8404f834f044a225a093c5e9079e023c708854b0a72027c22b854106ba151c2098429024e0fc48e28f591ed622d400680130c2a46e425d92c0912f023c70880e90a9614e404f84571475219e0478e11005a03a40058e75083e219c9938f1310d24ac43f08eef0fcf01740434081883a4de2005c00b1c2202fc2a58539013e115c1b08167069e15040b4846b08de0f44037800701023d0c22087e7112e00a40228224912f152c29c809f08ae002c7088541017e11ac0408f43088201bc00383d108de037c0b3834f06ba151c0b487e70052010c0228e991daa28f47ba88970bce3e0c17384cd057a12a46984a3d883a28ea3f3c5bb147a225c20e8f74810301bc02394451959002e05f854b013e15040058081007216ae03d846a8103002c05f854b0a8211bc05f854b0a82093c8fc846a80173bbc02c80df012a027c0618f7f024e0204903800a824f152c29c8457082610ac20f84291eb23dd47a18f6b0bd20fc48e2800d0a364c5a005c09501be016477780c31efe049c75b802d0a9614e404f845706ae0d7404087db0fb245f48f4800b242e08b47ac8f130c3616ac97192470c1a3dd400186e10ebe0c6c2608c5908823d0a2d5c02d0a9614e404f845705e60be479680030ebe3dd497b8f43233e3b5436a922e824f3bbc02c81c301021f648f492171eb216ac42e92e305d6049a2d5c60d25a23e220e1c413085610a47ac8f75249a3daa093c7d923d2059c0b292171eb201e409b40c38476182492e400b83321f9c42e81c70386030c2d58127001548be2158603245d4d7e1168afea56f15f40be52a18826514a94ec61f080949e62e9862ca4ef152c2a091f908d149c62cb8ae0a4c7490c6364f6f9d76052c7b74ebf82561cdc75f51f980f64f8a8c6cae715ca1ebc56b5147a28e037c0718dd8a28f37740748e209dcf05940c54ebd80de11aa449c54b0a8211ba363c337078907de20993ec835300e40068df11d7a37740398893069e0d840fb82231c2237640fd80751c0237b40388de502ca2ef49e18de90352204442e811f251107de6f881f71dce1b1c70a41f7807237646f8800d03ee00e475e8ddd00e637b46f88ea100ae335470a8ee7938e224a66ac22f23f21a4a449c0391d7a377403a8e0100e637b430780711bca37646f88ea10036382c773822f1c2a1b64208860b26f238746fd861919aa19044498e190baa4eda66ace0b1be21b646ec854b06c20d3c29c82231c22115c0fd844319a93b9e6ee8df11dce382a7c7c4111c013b9e0398ded00ae01d4700860f038e208441d8ee71c2200340fb86d905013af66ec8df11d4200e402b80951d7a380403d8ded1f1e4ddc7054f8f9be200e475e8e0100f601e41ab80bf06c2097c6f6822d231a37946ec800d069e3e3c0fb8c17228e08728c6cde51bda0d5c1ae8df506360bcc61751478ed24fe470281471bc13e3e6f880391d7a380403d8ded045a0d5c05f836104be37641a782231c2207ec60b4ee783f61b3414041f783de07da764c16503193af61fa80bf270507de0fb934d1bd13a8675e8ea11d9203b46ec4ed182ce00bc47492771c453b260758ea09d7b3a8401c806901ca03ac7104ea1807238c475080df1cc13a8603480e91be13a7608f80a51c513a3e2dc85bb00513a262ec93849c730f442344039811e00e2466c107119933be738822d1dd53316761822d1cb932b60b38169079e011c0144a3b96462acc0558aec939b152c1fa9380831f0d841ab816902ca03642328260815b0fd441340a1a5263b7a01cc18f0a96150423480ad000e00e40c780a1138f179444ac6dd1039209604387db22fa4a841f043df8d92122a080ced71e624fe474e40a18a96059c29c81691c8a382c7aa802d01da104c1e4805f112a20940fb8ed30336469c2298f3f172e28ec52080a10052013c74a81010fb6021a080d17d0f9204041ef48259c8a382c7aa80ed112a104c2a581670a7205a44128ed30336469c2298b97198a2904014804f035e3a540818d24904b017c209802d1049225602f8413005a059c0b484411e7e469c7698825a5420c2a0c7c039031e2094705889502d2059c1e8819d0052014474a81431d664ff47474895815a00e44128e0b1c8a05a40b383d1031e0674014802b1e7e219c769804f1d2a2254457c1431d6522560b4816707a20674014802b1c8a219c769804f1d2a45ec75048398e261bfa412c18f0a82151c412917b0ed24a6427d915e906f10a420f8f3a904b15040b2818f069e0d5c29c92c3044e16741e281908fcb273471a47e39c52052471a468fa2fa1f443f145a59d260554744422786ae0d748dc924d063d063e056836102ce0d5c0b487e5031e37646f680eb0d1e16941308e15045e18243648825234e37a401b81f7050220e441b87d1115e089c8f248259bda37642a583570a72) (ReplayFast.packedGroup 6 0x113c5458933136a021c3ed87d922fa217471a91e11d963b7c0cd889d005201d451e49b582ce05a402b805d0052066c7614933891e06f43448a8b018a0f4444b89b512652a2e003816901da02cc71691791c6924ce4998086936b001c22784390fb61f7c8be88a71c6a47840c28ede9267059c0b4805711ce00a2344d221091d06f606283d1091e001c0b48001005600cc018886f112e03b436c81bd089e02ec0f782191d863354545933308ca28f20dec4d31d9503162478007104e03144998001005600cc018802f0d12180407686d91866113c4da8e8b043206f47a5926726a130ce0b480bb04324ab47654933986603b449987db010e394602b8e50926703b4003854b0a8214e42a3816922fa1f44747893323c210e405d81ef04322244a1f8ece9d1f4ab40034c33801a01340258e99017210e4747917d18663cdc76580ed0db2214a74cc04b001a152c2a085390a8e07bc74787d111223b3c076943e9d1f39443ed80ed010d39460b4816500be017402c8ee31cd6096c06c4e45820e06aa062c0c51e0d38d621c844f23c23c0a716c00703de08644488ec490df05a443740c580be001c0b4886f000e05a406280b5016610e422781ef04323c0c8f08ec510d2092c44840c58c02012c76280c5009a3c0ca2b860124e5031605c81ef018a2242714c1ef01751a262a585410a72151c0b48ecf0d123cda545c1691e8e1a2476b4a3d82d2399c3448e5c90df00ac01980311e063b14344c44f043202ea305c02b23ed135e301805d23f9123e01c84d7147a01cc4378a8b091e38b477193ed1de5123e01c8a3d00e621bc26b8a8b091e01c4305802d1c6238f47148e991c9a1a240a485d51c6a1d6c728460b8c0600e402b8ea1010e1f6442e931b0c1608bc8fb8f068c1700e40388f5d1d763dbc30581491f221d84798448f8072015c7508f0f1c8a3bac7bc802d091d21be01c8a3d00e6135c75092a110de3d547228eeb19df00b4949486f947a33bc95080070c8200e4038807300ae006c00e8ea1069e14e4747860123ee4854715802d10de17bc7188e9910ee1b6430c81112722122a747c4d70072015c7508f070db23a3a74cce451c5238b472a84190c1533be01c8a3d00e20034677802d1c5205247688e3499df3a8401c805709ae28f403986b71d1e33bc20992931dd53a3e7aa8e3d005a10ac73ad3a7010d39261a785391b7704442a083570f4933be30084191d4247da619c5d707c12a2e209842b1ea928f626b93828e73182434981c70476398231dceeb1de64b7476f44d79d42135c31d8f0e89af00e403a807b1d42135c677863b88562b6226bc357007201d41b0807b04be3a84568431186223b62269c04b1865065e1ab854109a6465478b92871d4e065c30b819d0bca0d742a38f1f09ae1d94302879b1e0e140478d86ff0792137437885e10c75134e30b819d05061da4269463b8e722a2c31d85ce89af15043b28f1f250e3a9c29c854707a201ec3b4889700723c2c27d804d009228f426b85970b3a13146dd4e118f2a1a026ebc05307f932b60b48cac8ea71d4c1924cad842a02ca619c5f1043206e251ece85094e3c0a4b1c6e30bca1a0a45ac6e30bca4fd2409c16702d23a3a2d5c16702d2171c2e480288983152c2a080691d790ff6108934c84ab0934a2141c38ed20b8a094c24b23c902361b0834f02d202d405c804b043d002ea0d84390171001e2a58541025211ac1fe80071c92013404680071c920ff402683cf025239d40058ed51bae057c708803101c601642d588971dde070c7968255010e1f6c3ec82370fa221747ba928324363e0c3ab8f88838738440e1842b08523dd43b48f6a83870ff41e780071c9201342d588971dde38440e181291cea0164071800b1daa00c46eb815f010e500c11b8f7f1eea186c37084c0838738440e18812912f059c0b4819d00f600a2409c00b1daa00c478981291cea038c02c80870fba21dc0b480071c920ff40268361069e087c05d8439272516ae094938287fb14e42a584511e8604a473a800b1daa001c72480a3244207bc0208e1101c6107c02c82138bc600fc40991e48253002c76a80071c92152c29c816902ca04a478980a303de0ff403a821301b23d0c228822904a2093401f85e324423dfc77780410c12384402e896323c90ff60948f1307fa01cc7778f5902523c4c1fe80691c22104c0388eb702ca4c2c92a8f2c87fb152c2a0816902ca036412884688427001c724804d079e04a478980a302ce05a40b2807501b200a44db825105123dfc2608f750d822672094c00b000e39241b0834f04d603ee10f80a38a9614e40b480b901660134228400b800e39242a581670a7205a402580a3000e3924025816900163adc2d580fa801704a42a5854108d6001c724804b02d2002c07dcf13041e02ca005c0691c22002c07d8eef02523d641fe80ed2572015c043802f02963a641098f6a8b5704a47ac83fd01f63bbc038925b1ce9002e0038e49009614e42a5800a825301d473a83fd01f63bbc0038e4906c20d5c094820f1e26097c1168c3287fb023c12ace11038710ac20f842903863dd47a18f6b1d6e4b3c12a40fb8a96150407d80730b5509560a18e988253012c2a5853902d202ec9d5845081f7001c7248169009614e42a581670147469c005c4512441001e04f800b1cea03ec05180071ddd))))) (q (q (q (ReplayFast.packedGroup 6 0x2c056c169043202ca050c0ad01e20fd4062800700b617942a086410dba0c4433f86810872113c0f7821907f648fc2cf80ed00be084c050459f82d2059412d807301b10fee02f8ecb01da2092188c00b01e2001c0b480b50cfa02ca185c01d2431057e30886dd0c82172c2e68cb90203057c3208e4881e3001c02d800b07ea03c401c801b0bca184400e86410b9e1b741ae854702021bfc38b871303764834340410180361794308801d0c82173c36e873f02bd03c602f8ea1010e1f6442e87db00720f24062805b0a96150429c85470f9a0c4403b91f70b3e16b43038e4d1cf63aec18580950f9203c40a4810086230fd4188944707f51f36750803900e64a4c8fb86071de51ce62a08357239d057e2a5854102be1ad2062c05b000e03144e38f16818b001c39c800b018a3c1c209805f02d2181c9f691f7242a38c4071886d255a02cc730917d0fa23c0c10c922b1d891ce6016886f1c61057e06a846a818b057c06280751cc20f4400588971db2017402d8007138e3c5c39c823b10421fa43e68ea1261e38c23e6d2af083e3c0a0afc0c500ea39841e8800b112e3b6402e805b000e271c78b94011c6221bca0140c587a2002c44b805b000e059c0b48039005221bc9578f03083e0314785815f02963a9a0cbc4391c51057e7858f0303363b142f1803902be3bfc9df93b11d09057e78587cd1355031676c835706ba46e49268f1f064a3a9c17c8a088017003401c804d00163c0c20f800d007201240058e8500963b1402d800702be0314a14415f8016065c783800d0056016c0038ed90b4a3c5ca01815e8b4b1854006803906c20d5c2d2846504bd065e00680390092002c742804b1d8a001c02d805f029e3bfc0628ed9032e18442d2822910e5065e76c8f1710ea230473040c5a532065a005c0c5104e016c0058617018a003401c80070a9615042d2825b08d5002e44e80c5001a00e4025804d00563b7c7618ee300be1034076808704261f6c0f7917d0015227602e80c5001a00e4015800700b6227449986110b4a08a44da88731ec6183407693fe90e7183c43949b5800e031402d889d12661b7430880130bca0054320800d007207241a78539022124ce0df802b001a21d44998e6b273a39e2499c05d01c2021c3ec885d23d21a4c90b8f5c913b003401c804d113922a643a8472913b107c2098f3690eb0d841ab82612885169600980150bca0d3c29c86410dba1ad46dd81c98cfe02c434040c581da001c02d800d0072027c024804b018a072431d85a48fc3178c9e74689820e0414557463b8a8e14e40068039009a0124263860b95ba041455545a580b6003401c80c5000e027c024804b0392150429c8e930b3a49c20e4c615001a152c1a7854106ae0d748dc93250ed21ea423782df017e03b40e4448f856e0bdc68b41c982ca2cac5598ac7160a15f41cf837502fa201c3f781bd820605aa062c41f001a00e4024804d1d1605444548f3a80b701fc003848f00b64ab446e805b091e001c956841f1e7d016e0628f0f00b63bac0e48f55037a03b4307860a837b031402d8eeb00ba123c7878007037a134c76941c9818a016c775805d091e3c3c7478f3f0066001c0b481c9001a01d407681bd1ce2021c76987db0fb208648be885d017649fc21c933683930f44062848f02ce05a40e48ed3046f066c02580288393123c02d80c51dd63c3c02e8e8f1e7e00cc07680870fb61f448be85e3037a0f8c0d58049020e3a5202dc0c5091e3c3c0b281c907a2225c0248e9501da053c11b8f2900b639ba11bc0c5091e3c3c7478f3f03920f4444b804b1da6178c0248e9500f600cc04387db22fa1f443f083e283933a3c79f8033000e05a47aa805f03923b4c10c804b017603b421c88248393017c7478f3f037a012474a80ed0bc6017c0198087029e1f6c794917d09d24eec7be87671ecd06f67478f3f0bc600cc0b480ed010e084c3ed81ef22fa21d405d4185889e488207ac05d11910316062848f037a1a240268049009603d40e481850db208dc232863b0bae18cc00681651142229c8be87d10fbe0f8c043805b0fc239fca2492350b491f8672294348c7705947658e8b0bb23d1c2fe862d11421f448ee8143289508de36c804d0392012c02483d1000e18ec7658e8b1cce176402c80870fb61f7c3e888a7035618b415e85ff0bfa3d2c7a782371e8d18ee36c804d0392012c024863b02ca21a48be87e11142021c98c805900b617fc72d8e7d0632492a31dc6d90c762284319463b8bae0f8c3e88633114e1f7c04380591cba391472c42378c821bcc2f69208830b123c06281bd0d1201340e4804b00923b1478194571d0a06147308059010e1f6c8be87d11c8a0f8a0c2c185000d072600380ed01c63c0c730818588ca3c5c2fe86c1263222848be87d11c6a38b405c40f58d12003406280f501da038c0afc18f1cc103d62478689009200340de80c501ea021c02e805b1d023a8c91a81c881eb123c344804b0092013400981bd018a027c3ef88a7113a057c02e80f482bf1f7c45387db22fa0f440038ed91dbe18ec74086d90c82186c27493191dee17fc2f68efb0de6173a07ac5d90fb61f440d5889106e61f7c45387d910ba057c0c2922f2636375436081dd046e03d244ececb1d8a3b0c2eb86d90c0618b2344c1bd018a0f44247800702ce05a444b86890872) (ReplayFast.packedGroup 6 0x4146f041d99c2a028470586c10a8214e4702859d0b2e3692062c02b009e03120d4c02b00a206ac0c7c2bd1bc103c601f80f10d1e3782062c4e91bc1016e0508e0b018a38742ff80070c82002c2a083570f4a1ad4114824f04a237b46ee8061038e208442e87e9113e063c02d8ddc831f02849a38e0a830b4bf40e341018142382c005800703de08541088dd91bd200dc448405b91ba4ab402d40c5800e19040508e0b069e14e406283d102021b542e885bb0bde17c40888dfb11ba37a46d58b9d0c6600fc450917d0fa20f841f18891229206aa080c0c5000e190423283d10142382c08088dd0142382c0058007069e14e436a8b27149a451c08881c91959040600392ad018a4b446f284650142382c1ab835d228e1b5459384271c0a13ac3b093171bea01ec6f6831b05e6317a062c0a11c163e3c36a8c7c81430284308800700161b8c66640a1904e001c45a800a80b7451c9878dd88017001c2a5836102ce15041ab81690016016c06281a91be238140808ddd030a063c70083d1255e37ec20d81d91bda097c116821313b6028401442138a9615042d2846e83b3016c00580c50352063c70083d11be204046ee80e5112e012431d8de0831f04044e64185818a002c0808ddd00b638146f881a9000e382c36c8427030a38040318601255a48549ad8dfa830b016c00580c51c0a382c2138df10db204046ee80e50352001c0b483d1030a225c6f6822d263e4b7c6fd8821089e20ec05d81ef050106167028e0b084e37c436c81a90a72151c006804d009237ec6f084c7263e0a0c2538ded1b324c742ff85fd1c3a3854352830f03b1040600580c5020201d4700805b1c0a01c46f284d50a82151c27c85390b3a165c64b410180b6002c0628e05035205949138229030a37b40c78e01081e04020c2c59f018a002c70a805b1c0a37c40d4854b0a8211a436483d1112e00ac0268049009637ec6f08de90836129c2f193b307c607bc43280b910ee10e42cb8488818b0614260808a80b7016c062806f0425089e8ee87671be9016e113800b0352001c95680c500b62374705405b8352179430a82d300b618e2169c1a9009237849268de50ed205146fa4227801606a406283d1000e0d3c1ae82d31c1649346f2831100ea46e40c78e1d112e1da426980491bea089c6f48de105be123a188c54b0a82271c23742d38016001c0d492ad1bf637c406286d905a6175c006831111424b743168e150bfe4c5c2758e1c85a7002c0d482d3000d0a0e6fa81a9069e0d74024804b1bc20b7ca098de8818b0a0c00580c5000e06a495686d71bf6175c70086011be2152c2a093dd113e47a4234846b242e167c6f643118fa245f42eb802b0092012c1f18de11c8a37a2169c05b18f90316062800b1c160a0e2a5854102be084e95d8038830b0034020803882bf01a4235410180ce21ca078c4e9057a4ef2062c0070bca03c440c80f1000e179440e800b0a9615040c2810102be002c00381a9255a03120cbc03f0bc64792080c00700724ab40058100830b152c2a08df11152152c2a0815f80d211ca080c87502023c1c78b8ed91e06398403384071181040601c92bb018903c600386dd104d03167008e151bf637b4203939c80b705a405980318cea02d2005c00700b6179444a88270016016c003854b06c215041ab83d1112e00c401c807504be0286188846e80630f440058897006201d40c740318062001c95683d10016225c02d861506c215041ab825f1126190436e83110d6a20dc8dc87a48063152c2a0810108d20404050800700b603c40c284d31d9a185c0ce80c50016179432086dd00623cdc1e7844f0b9e057c33f403181da3944018418581e2001c269810101423b8c02e80c501da03c400580071d9a00c40c28f36806300c404387db22fa05a410981972835040600583d1112e0f7c0c783d10016225c080805d00b2397a080c35707a2002c44b836104be0314076816902ce0f7c014819b01e2016c00392af02021b741418e671dbe08b436d89e48507066c02d8007255e0f440058897018a00cc04387db0fb245f442e828307f610e4a0d83e1198a0b4a1fdc00b07a2225c0cd835706c2097c0628169017607bc1098cc513090a0e0b48ec30506065c10943df81e2016c00392af07a2002c44b80c506c20d5c02b807504be0c4426981008623006c30a83d10bca0c42080c0ed020205a476b8f470062084c04381ef0fb602ec8be941c820305a4364810103de02ec21c82830d264f6441042839d863b7c018944f2835040666a8ec304263b7a078c283018a028401c8ea101e2015c00d801d000e016c2f28e3d005a021c3ec885d270601cc77186931eba190436e8611020219fa141c00b018a00e475080f100ae0074003805b0bca0d841ab8615112e01e403a83f104be38ac04387db05061f8c1ae8357063605941ef8edf1d46397c1e38441012a23ec564846116210f7e1fd81491d5a0f7c72d42838072006c00e80070506224a1fdcf231cca0f7e220935e81e310e401c801b003a3a84062800b000e016c2f2836106ae03c430a889700ea097c57e94470623190436e86b50e72173a078c03900ae3a8405080c500b6001c71e89c7005a021c3ee887707be3d72050c05b014200b401780f11c5623a471192cf27f21f92078c00700160284018803301e2061476540f1800e)) (q (ReplayFast.packedGroup 6 0x21d42e2c5c51b4b20b43ff4d878b1a1a848ca4d5d80ee075251ec1dd147a21d2078c11901e1345e8a88176819b03340144cc5813e0b4a65cc35b069a0d844e94cad86b60d341704c33819600a25cec2a10dfd216e17082e3009e06e23fbc7f710b52a365468a8f0b9d2e361508717238d2abe21a864a95171c943b64a4d870a456c8b482a10b9d28f68d487f89413215c3f7887493fb09e461349db8a8611a24e3c261138e09920f6c431086607b2051c5390a96028c22b49d3a2d24e1c1b349cd80964f0a4e3c073250927161508366936f03040be49b5825605da4d5cbab044e36ca4c2c87105cd24ce1e98e3891f7321c1138b6291d3007c09e48dd84e630e2466c58d0f4123063dc8c9e916b16441d987a88d5f1abc2e7486d8cb221b2454c57b02f922761d58366912f079c325489580964ea2449c12b0af605ea448c54308a121d62b1940a90e7173c43781cf063921c61ad82248e071c0c44d486f8e861d342e7486d81520812433c0ff05320b8a431c6970d3a173a41bc29d273520962c3846e8d3f1a6434f85ce85a31214168481f8b02100a1f1c3a307c5030e03080c28a4b180c93c443b8a4a10ea160c3730581207620892d88fcb107498f47e388164dfa1efc57307bd1f762ea942e807b178401e47d986ee23323e6c57b28551f261ba88628e7301c4966471980ba501236bc3790b551a4e2c0918a8d1f16049b64303870e0c0a169c37d05a50a0e2c682828cfb159c980466d88464a32247c58f091d18ee02993aa8c0f0e0c9da45ad874e373497c87a48b57158433645a58ac21fec336459f8ab604141be816e8b2f1d0c3a6866089d3160c93544d586da09e41dc44c18aba502a113c561044d123e1d780d7030d122635180bc88c3390c720854c889f04d49a1444b9b0e05ea201c46f0a6a16721fdc57b024205ea1f1c28b22ce0f121efc50522c50c462c883b30f490c0e390879286031a8405e42d38ac605c2141c6ad0e8a1e8212cc675044509563a387a08427084c237424f8cfa473211bc6a70b9d089e05381708427489c03a846883b30ec435187a2838b1d1495241a98766164405e87a50d364a920c7c27504e62c9a0a0c3b326590406223844b0a9903c6181834106010316024929b04b102b602e931a814315ac21792aa81273acc35c8eba80b7059c0b48236807b0af40d5403582ce05a40508e0b007a23742138e05006a17642ea8de91c3249d48d340358142382c0058007006a00f446e84271c0a4ab46ec85ef0dbe38542fe86b70c5622843e8805b1c3202b40d4803703564d2c0c7405b806a1adc0508e0b000e002c36f8e150bfa00f446e84271c0a18ac45087d102ce05a499e92751bc2469c1138de8807b02847058007001603140508e0b006a1adc319889f10ba002c00386df1c2a0d5c2a091950a72016c70e879b012637b492b803d1bca380403c92351c0a16742cb8ca28127001c00580350dbe028470586b70c66227c8f485410a96024c0788e008127002c00380350dbe385405080931c15016e0508e0b006a1adc319889f23d2002c00386df1c2a016c6f681011c02024e04992a900ae09546ee41018016001c01a86df0a961504078c07b04aa11ba02dc0a11c1600d435b8633113e2174003800b0dbe385401e8e0107a2076410980a11c16001c00580350dbe38542fe816702d2059403280611bca377427a814105d6071201ec067012500d60508e0b006a17ec01e8e0100b6015c7c792690142382c003800b018b175c2ec8dfb015b375c6f4405b801600f470080ad006a26dc2fd80a11c16104402d40ad80ce018c6f688671bb9016e90a937f10e2513445385d9247900f601a8403006a016c91a8e050c3638542fd80a11c161b04213824f006a186c0508e0b00b648d47028427007a16f42d98007069e14e4708405b806a26dc015861b1c2a0d5c30f8e1d0c4637b42de85b30142382c003835d1bca0c9417c9257103e45f43e881010d0610e436091e1171a37eca26805107d217640d58de10212357201ac0ad0142382c46e80ad0142382c0b38169006a17642ea8de91c32469c93a84271c0900d605680a11c16016c70a85fd0a96150401a8e190822109c3608e011c0a49d420284eb09da11bc70e8de50c560284705800b113e217492b88671bd900d61eb805b1c2a02847058035289a06a43e888a10bfa1b043154035815a001c9568dd9079e0284705805b1c2a17f40058f8f21f6109c3608e05097a378401a8dd71bc2225c6f6870102ce0d3c1ae81691bd20b9c15e89fd035600a4408805700ea217407840ad8142382c02d8e150bfa001c0b381690d82093c01e8e190baa18b445088a30fa221dc0568dfb079e17bc0628de903b206a401485ab128a27143418439089e3764052848a8427028470585fd02d205940e382290476274a0ecc6c10bfa18b444f885d001a015c0498e01112e01d46f680f1a5da3772062c00b1bae001a056c0a11c161b042fe85d50c5a22848be800701e24de46f48dd9018a02b201ec0a11c1638542fe86c1049e07646fd85d726f24c646ec88a122fa1f4401e8de9007e4fa4109403d82d21c640258de1017600f421c91e08427028470585d702ce00fc1f181ab055609640838de083b307640508e0b1c2a1b04109424f8142382c0058007042204047448de8842712ec99e8b9d1b32) (ReplayFast.packedGroup 6 0x1df48b488750ffe02f4188882d11662a3c30c86f30d4e1c942e749c3874a059401b872513860dfc3be91691d993b8e0c683a51b0e1b560c683a50daa3b7e01b837f1db30a441e246d596c630e476886d5194202941378ed79c861f5236ac7270da93b4e2c7918a8dab328461c80bf031a1c04769839d1aca113c36a4ed3831a30e47688379014a09bc0ee88750ffe20b40ff81a310da1fe43bb8161074a0dfc425829905be1c9438b8ed29dab162c09a81869da702fc73c858f26f61e9c00988632316321a768c037184d35961ca839d1ac926ae1bc84c113553b3e3928ecd8e2e08da765c27704de3372762cda503fd37564018dd49d870e9c1e24ebd874e361a75bc5ed0bce1b92759c16110013ab6237869d0b9e19842f9845085df0bbc4254ea78a8a14dc2634ea38ffe20b41014e99987209bc613444b8b22459201bc03703290b2e2bd844a84830b2c12046498c920572744c55d1d113a4e913800d24453a3e96184729d1715741b78e89820a05ba166c35b059a087a714c77b062202f42c886191c51237646e8c6c9d0b0e8c1e24037866e00da740c10527dd39f61d18287078939e600a8027021d00de01b8385049e321c73c828d1cf711fc64f4e79870a38161e28df5874a06326e2c6730dcd010e053816c806f00dc02183a326092f3e1be8226808700dc02183a70766064a2f1c37d22b1010e2f1804318d9236631a8772808700dc1dd80370742010c85b81d326ae074403b83a1074a31747028bcf1946047c83a879b20e5010e01b83a10086317211ac49b0e821c5c5ce41af8cc62abc2e74043806e0e946e28e7107420e2c1aa8353194230e47028bcf194626dc2be8807101a236408f81af046a41b40218e431f5d08d611a822f0f3e0bd4838804305db03b47d94235a0f241bc17a813b008641f47d884ef02aa41ea0d7cbcf023e15f40b18c39103606bc11a90b901da3f4a11ac235217e03b47eb42358eee0e1417682f50f3e08bc11a8fd50f8a053c3c4908721820b746fa425996c60df416988fb013e0962738c5ad194137161de8037806e461c6e281931ce200dc0f18e351b8a360a738c037230e371401b82891b0539be06b82689cd718844e34dc5866e00dc1438dc4835f01a40d74e67853a0c6a01bc5e318da0cdc01b4e2b900a39226fac21f1bea08726eac8d30f1900c6018821c806f178c63680371b8b0e141e24dc19f6203a481f4dbb8a622ee629a8472906b3ec406f8f9c84870b3c17f41af870a4afc95d8089035e0b7c1ad821c806f00dc2f183c318d900de6508e6f006e090c41a4b8d85be1c9c08746d59b8a2ee46e085630b3e041436a4a978c4201cc0ea4243853a06fc146826b070a30e464f8a971c0a2f3c1cd87ab19461df48ea8dbb101620cc121823d0d16076c7338dcc952f0a3464f87ab19460c4405e91930972050241ac0371cde0a3465090b703a61e8c2d64037806e06323f5c4a10a991f5616987eb01dd08de2c68283046e46522d6ce79193d00de737828d194205942d680368dab42149f745ad853a0c741c28df11cd637b43a68743151a16b4182886e8b5b1eac54a43058f562a5a165c7d5106900de61c803718b901ae1658366806f39bc035803719410b3e42187f8806f0e540b2828d04d61ddc4cd8997193e2d8c0b0837d059e04640bf81830f56328c5c68311017a1d1c36a80ff01e6456409e87f90ffe01e441887ed006e0c142d6867b034b11fc64340378d161df464f838503de0aac121824103b60d9c1658e431f5a3edc0778037034a12149dc46d5993e1eac6518b8d0da921c67df87851f791b564cb899b1bb216b436a430590860e5418886d50e6237b414c884b04660c1236acdd506210b3e5b1837d193e0e543d58ca3062202f43a381410d16325c05f81251c5603fc8ac87f910620b3c0ed8240859f327c3d58ca3171a16443be8997133605941c28367059e390c43886d50b5a17947ef4e2b993e1eac65189971336376471548719fc61e147f0406b9cde32841468c9f1336265c0358e711cf101ae4cb899b008601ac8f18183262a0a8495f81af10e237642d68e798f56328a738cb8d0b220504034808925764afc0d78dd90b5a21c2021c38500d602240d780429cdf178c6364e6b853a1d2418e4e678a820d9a720c0110279036e82e8ffd01b641ea2f1c3b51c823282168c5e3007e0b42732c8430fe139863a483109c8339044604e5f8a2a057272dc28903c638d61d78e349c833904650423f8a12458a078ce5b068a08f411f80bf0f3603c40c34e5b85f60bf408c879b030e02fc1214e598e9e04d418f4e51823e0bfa720c7af1c8139262be91d29c8b074c8c281d100ee13f2721c08518f539060c983011945010e02182de9c7b0cb462e4e39853e0b8271ac6a5231138c633983029c5b1fec0b54871870a21c416f4e2b8d4e07120d4c0bd0d2a06a26ddcdbb187138a68b281109c471fec1134e1d8b1a462a26ac3b909aa0dbc5b84e118ce24732705c36f044d381661c80c1179d38062c786a501ae462a6fdc28903c60ec435181d9138e18848b64df58cea49626f8c78103ce0d9a6f6c38503621c9417049b78afa26da6f4c749235d37660d8872505c9033606980cc9a2f345c1dc4dd5a39607126ddcbcf1152325a6d9c39b02f930ce06a92e081a3034461948a981820e6c4544dab814a))) (q (q (ReplayFast.packedGroup 6 0x6540c883ab19422d8c2b18c2728161ffc41687f9014a1ddc01b8c4d06ea05841e28103069a230471a85ac9183309c6268c391d3207740ff88c1055a212c730839d194507660c681d9051a16b26eac7ab1cc2328a504c21f0e37012c321c5eb037507661d09182832306545b18ca1006e31340c8834d06d20d241c083c1184e1c3405281d9193e3c0c32a86431baa0af415c909520b6012477f41d9984e21d43fc80a502c21ddc62e8037189a0a6c0ec8ca30732212c19581030e3607c4460d05b11964252449c109273121362f3872e8e471a9437543e38ac61f220ecc1d90d4639ac1f144d58e461dd222cc3750aba04240b74259872e224a0c8c037189a328462e8b63032209646368329071a116479484d51412309a22ccca1032209646368ca1118237ec931425997723cea0c8cb6302c200dc6268c5d053632843bb837703221c3461c8395109a237463683290772215442b884b0fde076c47d915905a603fc084809f191e096414a867508b208941f483e70375096612c88c0909b317461c83950e1a32845b18563006e313414d8e41031a0e941e2828d0f921fe44218e6719460c441338731109a325a733c7ab193d390601b8c4d065631726fac3af1e251c6e1bb871b10e937560528ea310e9211e02993ae8e37040c3fe8841057d075e095857b05fe211c0bd41918e02075c38d8c2719422d8c05286430caa327c5dc8f3f03212ee61458e848e37075c386c037189a309c61c8ca118ba2d8c14d81dd06f621d41ca87771d65075e0ca8e7d0e0200dc6fa83c5051a063438681db189a30e46508c5d16c60ddc14d832b072a1ddc0b0810303ad1c468ba82c28e1b059413580371ce21df405e831122d20d9c30c86f325d603e4013801102824f2c05f86a70b9e17b4112809f19423b5c5b146af8e46173a321c56306fa375416944f18446087c02593ca84c7008400980b48493012c02482de848f392494886d6848b1c442d1870c84071aa435740b79efa390405b41b981ae163c8b286ab09e21a0c321846e806f065419b8203230e00da0c1c00d021d00de7478263006e080c7b183a31d920e1c3bd829d06ce3c7c8b4818d1eea0914124824710be399c18e8ed5030604b40dc871b0b7e16cc30f84a117721dec9cb854d085e1a0a0dcc7a703713dd61c38e848e370e1c00a871b1d9b0b8c02782e09d1f3d8c10183a304c60e1c01b8f7906b60a847ba87950f2614c429a856f031a035c7478641258a1ac476686829efb005c00680b69ef3098c1c380371eea1b543c94f758e42098a278c48f0b1e10bc239854d09e245327b7c023002a02ca7b5c57d073e05ea396c3870e5a15b43cc4f67873e4ada7b1c2030746098c1c3828b0d8d3d7606b8f378d4a3cda22cc56b08b2150c2664f59900622227aac1b9008a0b7a7a7c7271f1538f671e8c6c9d1f3a3c1344f4b8d4a462a2d6ce610b593d1e70d87851c253d0e2c880d723213cb61c683b884c7080c7968193006e098c14b8f3f8912498a796cf2d19413cee8c385ac9e5b080c1319187051616b2787c5eb0bce0b92700c0d71e75098e10191871e1e3cb40c980370406360c7008e3501ae123c35281eb04c64a1c8de86e70b661a1a79dc6a504c53cde8d582629e5b0cdc7874f2993fa31b2766ca8b1d9a1dd2514ca290f5e2a5204ec1e901393c8e0cf819d04c126ae21a92aa83730b7c4d581b89e1f3c3c0ca479f8e6e1e7a78fc781251d1aae35586b10b9d3c6e2de86809e2f04c409680289e27035c2478efb00ee097a787c2031e170dfc74249c58efe2712783c04900960b92781cc2704fa327a77dcefb04c93bfe91c80b3002e07a4a088efb84be18749424ef7870e44fa5b8ced116e2029c6694ef3813646726e0d2bb0082005c0594835906a038c6e04eef8ade47343328e289da302949184ead86020a4a72cc301193d080e1018337032906fe0df831a9a1f1fd40ac4d0788de11b421a8f8c99bb0eac72c4bb7875a4c1a4d5c2df0bea0b8a4a1c42f08de1a5c75648cf86f60814467878c913b0a7444e4941901a26da418c55f0ca61e32406c80d068d1b5617085f110b5080e0ca820310621b541c387950ade2e944a0847f176d250641886d5070e1e4c335803704061e544a1894113561b7c371885b05421cac3b685350a62187c23449ab90620e1c7024203832a00dc768820310620e1c36a885f0f261e54326856f135632c666e847f19a5080e01b8cb11da2343c13e80a510620e1c36a885f0f26341c32684c10ffe20b410181a305c20d4c76c4ed190620e1c36a885f0f2638443268c391da226ae1bc80a504de07744d58eeb9b4a08126b2c1bf063920c66b28b6281e30e74418884301e13b8e1da81949dbf0cb41dc4d659aca0652762c071026d35966b2818d074a3b7a6c3c51b22a5359661c837f0daa06341d283c504d6359414e82e105c6068c07f8ed106f202940ee8ec502d535961bf8c39031a0e941e2826b0daa32840b0877706fa3b4405281dd10ea1fe43ff882d03fe068c17082991096361c6b24ecf809a48e2766c75509de162c0c346d58daa0652765d227001a48e24e1c28f0dd51b56390818d0daa270c4a1816506fe0e943be91691d9d270e36a818d13860e940b2837f0efa45a45498ece951f1ff43fa81569387063461c86d51dc6270c05281dd006e3b2c0b2837f074a) (ReplayFast.packedGroup 6 0x155c2a98ba685bb131c16e84c4801f003c00680d89c4750f40034de98bde0fb26eac35306920b9a5a5c0a9014a2d2a6e0c77d053a4da26d2c48308ea2b6a4c2c385009a01444c24d65880a16fc2504c2784de33d2460c8c1184d31768cf82d70995309e6188c5d1839230661388c09a8714d42344bc595822f141398bbe9a6b10142344ce388fa31d262ec26f15ad31361968ad498732eac7fe814f212d23064608ad0984f09e41398c16975743cc7fb8151212923a600b88e8918309b456747158a661bfa119c39b02c608ca357c7150d5d16ae2b685aa8ccb02ac32b8ea30dad0a5e141858d052e19948e5429791820a5c1a487a484e302ac32b827096e30e6c1fd499582ca26540c34b6380562b8217dc80523a508ce4028843109605dc11982fa952317948b7430b874e46ba0dfc1bf0616173a4cac367062b0c544ca4a298e1204247e8401f803e006406c430b8616008c06c49b78cf21c743c9499581f20d0a37dd18705210d0e37d82a8855f0a6c0ebc39703ad05ce0b08343055e05ca115c399045523ee1ce89b6823b0a64380811c83bf040c0ef48938b16497a415c74f02711f561c181a587420692091c38302451f3e09a848e80fb04cc200807c8f3f1d043a586628e6b187c8f64729820e4fba388c1dd06e61f12383c29b06563942159c32b0585080641587c505660802041d16f0c82020a11ec80710161f1441982991aca08f2346c3890d191bf61c48366868b17c433f411d86ea047422c4243a52222a20dfc021003603620dcc3b30efa05948b4824322fd06461a28299037e08f2015c1950056461c0c68191005606e401b86fd0ada323c5b18c4d187211643fc88431cc231741ca829b06221cc41d38267192e049417fc32b05fd1bf61c083a70efa05948b493970487199c7144191831a2d8c6508563006e313461c802b03720e0437e8c5d072a064414d83a704ce0c441e28c970e620c9c3e4812504851c163f787c883230f0c0c846fd805632846ea8e588def45d43e4467786ea11648ba8892893b1bf424e82a88057328c0158677031a06540dc8287075e0e240f181a51e2519de0c69263194200ac0dc828703c61eac71a8c9e8b630a9418e449f8a624c4a17ec49f0dfd0b1600f80110169093e00f80b4845715e43cf402b805606320f0c2731c45077e0838baa83b70e2412741d9858a068c10f402b805606520e0c74f0ee504a65148a90805704a462e802b194200dc626829b16c60dd40dc8381049e321c47d810306561ff442082c30e021e4c3398e7a82530e940dc83810252069619a83c4825300ac65081b9051a327c1c0824f0349048e2b691e68057328c61c83a503720e040918c5d025200dc626829b16c6158c3bc839d06ea05844ca8999037207bc08187c906561fe43fe8843109621040ed81df03c20b0c15f87070e0a068c3d5821f043a327c33a809f0b1e00aa094cca303720a347334123866a07640dc411d82121c42078c0410169020e2d986b48057020c11582fb05fa0464091811d0e6a4dec2d8922300561f3a041c1e101e208cc0e087d50b62020c09442ad8ce21e420dcc1b9184d0a5e0e281bd8ade2dc20dcc19516c6063414b82ad03720e0c5dc828b091e38041868f5c83730a5c15681b9034a327a0dccf03006e31340528379037a0e0c2b78795239a19dc332864d07461dec0b29169014a0de401b87ff105a08140ed83670dee05943bd858f091e035c0dc916501f21ca435592eb039e09a2658c3830f292dc633b88cb8e3a1e42460c56f239a1e54332867727290ab6156818c8e1b18542e745ad8ade19c498045ab8e3e1e42156c2ad03290abe15b82af271a07fa1a1c37306850ab615683010b560a5c1c182ad02ca1dec1d291691dde32c22d5c2ad060230e414b8383055a05943bd83a522d23bbc3868b6303ba09bc01b838316e216ac05c83c31b8116ae5c18d4319c616b469a837904e309c46d285aa8e1b0e9414b83831db10ab66138b63052e0e0c3868e1101720ab461c83791da20e0c01b826f03ba232c6f48d35020a16ac69c88c10ffd37a601b83831da209bc0ee8dc18206232a687c29b100216aa465c37902d6411c3ff8091118320b42b693e704090ab61e1837902c20a5c1c1870d1c223b441d28037078a09ac6268c39194623ec0ee8779073a0ab2386cb63052e0e0c01b8379014a313461c8e99193e0774081816b0ffe20b4102864d0cae473464346a3900205aa2d6c64d0cae473469a42ad87061fe43ff884b105a0ab410281ff0c9a0ac48e69397017215b40489048875b0eb46f444899a1e1ff212bc2571de507c60f8884a86871fe43ff884b105a0ab61a282ad03fd0a5e0c68297064e32845b18563184e502c3f78857006e31341ba83431e5231b41dc92430f720e3c05e8c9f0d4630e21a1c297064e32845b18563184e502c3ff882d0ff2210c0528037189a0e941e1833518ba1c3414d85ad19460c4424482670e62327c7818c97116604941a182fe8b5b313462e829b16c61ddc1ba81610732212c0ed8f12852f06340c88ca116c6158c613940b0ffa21f43ff882d229e02943bb8037189a0dd40b088c104d60a5c08185ad051630e40ee886d03fe0814643864d0602328c1ce834705320acc1568cdd192e4fbc647856b2602232c6e08e431f890a5e1478c6d052e1ebc2448ca29183)) (q (ReplayFast.packedGroup 6 0x4142448e888c1f0e1c2b4913e8aab0e9c3d24511885e468a285c6c919a912961ae83570635092e107863a848b083c4e641bd910a138a0cbc60f24250316047803f818a17a42f2875d007e065c367911e832f1d743af85e5018a06f401f81970d9e409c206912f25a2052486c41978d9e443201fc7570ebe17442f585e9032e03140de875d0bca092c367803f08460554881403fa01240e47f59013094a0ae401f8245242206aa125c24b0a16402480987ab0f721024639901f0e924b4462a92c31fc20bcc7fa450b8846055437d424b8ca61edc3dc8c670d1e31b20dec19718ca06f406285e50eae31fc3c885690f7a31ea0dec0c5032e1ee463240c58eba1d5c31b85e50bd2065c0628555037a31bc19687d918bd06f60de87570ebe17942f4875d0c6e065c06285551ade1e2c6cc87af0a16142412541bd837a1d5c3af85eb05ca17a43ae87e10a211e2e3ae87570ebe179431b85e9018a155412584a318fa41ec28b8c9e837b18dc627863718fa1e2c0de47e18eba1d5c3af85e50c6e17a4062855504961e1488184090846442496990088f171d743ab85e909461d7c31b85e5032e03142aa8c6f0f16317c194824b0f7641ec64f478b8c6e065c637875d0eae17942f480c50fb215520dec75d0eae1d7c31b85e50bd2065c0628555037a31bc64887090fb2317c19491050eba1d5c3af85e50c6e17a4062855504961024211878a8fb31d243d78ca68f171d743ab875f0c6e17942f48197018a1554885900b0f764cbc3a3868f1b051bee37d9104837b1d743ab875f0c6e17942f48197018a15540de8c908df71e14881424b84964432288d10f083644120dec70918de32241ec907d220a141c1948c990e9e317a062c3030b5626d40de87910ad231f45b28c4f192230a46448c9f0a22042405583d921520314830463d86920d2c96892e50635155631b8ca48a1736b43a38d9e8997150c29a84c487cb14ec2ce43db87b62c9c23a8b3087b7120c23e8d9285e30dfc77f83c485df12042438b2285d31d3c961424b8f0a443a0cbc5e90bca18dc2f5875f0eae1d7482082e90d1e065a0c1c019030507d68388c7c832f41043ec875d0eae1d7c2f586370bca17a482082e90ba2327c1258c910eba1d5c2f285e9208218dc3af85eb05d231f4265907d07b610e439887ad194e1d243a38c5f1932065c3c28125011e436482e92d1081a44ba0cbc4930ae615543bb85e50bd6174489e8f7321ca443c3c58197102a22b417884af10f2222c177863d03ea1972178c0ff056e3c3c62742ef91020f7c17882ee832f124c3f081ab032e12bc14d81f510f2220442582f107bd092e63e8c9f099641f421c84a30f5a329c285913d21ca00fc1f288690496065c0f781f90df643e2285c78521c6443401f928322f20f92265c5110a1632447f18c9885d30ba43ec84cb18fa11d464f47d98f6e2d8a265cc890f6e321a174c86118fa31d432984cb18ee0ba463c87470f563202174c5090fb231143d5837f05c2320414e8c570312049417490d8899731f42658565098a03fc0c48495178e2d6c63c93450af61eac7e98c81072e0e6c3a49187185d2186047907315b6021482e85150a1e320c4308c84a0e741cc1ec851520f941ce839907520fb44843c2911ea0eb023c83d8653220605548095073a0e6108c20490750ca641ee648850f0aca131424a8c98a0eb023c80f900925a205347f05073811e417423b9071810a2b8a82ed0270f0a40aa820c7570bca18dc820905c90c31594430506d8f6232a282ecfd5191631fc23b8ca4a0831d5c2f28fd518fe18dc652904109023282820c75d0d1d40fe2b3926f0b393f8e2b588609fab0e0c3c94fd38bc64a440bd4fd18f924a441fd4fbf8ce216aa7d9c3831c211e8e1d887a29f630dd40b74f1f80e646da54bcf1f08d9074e54b81d29b8b06d40db800d0b664a124dbc28d1b89010e2b08042936b0e244db42fd872e26d201ec03b0079033e1ba9422813b033c04e42a7854e0bf27cec361001619341a782229f2f161ca0345a586f2169221bc079086d33ae1cc8cea9f2313b49734f8f87260e3c1c68cf29f1b145c2898c769f17403c20e90249f130b8499e82de9f070de40b84f7f86920c7a747c5e91d1d3df61c883fa9ef34b942364db3818236ca7bac0e510693d8e29f854908dd3d762c384f89e7f03b40758f969e77005c00680b29e53188c2e740dd809a0fc206dc0db01ba3ee407390409e3f20942024f13a32613da783c0e501da3ee2781d1a10c5517e639285f8930b26141f745f9836217e20d7c5cf03ce06ba205c419201e102c81240e18b66101206ec0dd01c23e8a0e9d1932686074a77fc35306920b82779d0b703aa0eac098937a9ddf017446b4ed781ee043a73dc19b1cf53b5678392229da314fc2a484688493092491c4ea385424f1244ec16511393a6647f847511f13a3e02683f29d0b0dbc0b8441988324474206912c9cf7067c10f440b8816406a20cc419084a444a6d2c5f10d0d338e59a84751655276e4ed850095b336946718ad89ce3467c1f687cb0be60b92735c5e70bd60b82733c0eb1f4539662ab85530aa22e824c2c053130939467cf80eb1fed0b361c282cc9a8714c46a14e438ade11423f5c29f06be0a843f54b45814e2d12720c5bb0b921a1a714c5f109fd0b768cf82dc98bb0b5462e44c78aaa) (q (ReplayFast.packedGroup 6 0x230a027c009032e3a3408b8f4d009e070c3bd81b51e0a0ff47a284431d5d06d604f84610012065c7468117009e030c13580eb036a0b5425381ef03f64d347a244a79e4a3d347a086010db24d440d8d4311145065e00481c301861e043bd819b032e3d1426985f10d0e19fc71d81ef04223c147528f4101d61adc3bd84a703622b92253c0eb0efa2b9a0d8c7af24020a120cbc0ff0012070c06187810efe1dec3be819b0c9a11847a086010ba61b2c316889f131a31fc63a8c7d0cb2110c60f8e3b041e1ba40d8862124123d440cb8ee08363030c29b877b0a8a17d40d884cd1c0e3d320cbd1e910ba0f240cc9289032e1ccc39b87c71952193c64644618186066c2f583f50f021dfc4c685cf0377184476840098386030c53a800901fe070c061819b17ca3a9c25485f508c206ec2538c7683771e043bf877b1eda3da40dd867e88c3152429f85370a8a18048ed881d1eda134c23044a9801203fc5f28ea70386030c2544be58012070c0618e271ca612a67318be5095231da731c441190604145ae4e5381860d441ac85f50ece1d8c729881d1cc63cbc72588951d523c52731c0c30f020d441ac877b09a61a1c71b82111d5238ca729c0c30f020d441ac877b1eee3cac34382111d523c42713c00901fe070c06185370a8a133463a853f0a920fd4234819b0efe030c2fa851f131a31ec43193208fc7482476840098386030c9ea8e27022e151429b87e3098a070c061800914eb10fc63a400994ea128c0618e5309a6391c30080091d3d394e7318f7697cb3e142698e5294eb128c08b804f07ea4fe47438be514ea3ae426985df1f092f969fc80c30a7e0d643be835f0a8a4f3464092bf0eba1404034831f18f2061c62b8be50e6e3b0275cc5eb018629d426988951c263c5402f8033252e03b4a274e878ef610fc64587851d0d3abe3c28c8a9d530f141db8c649d4b1e043bf81ba8fc7389c0e183f50f021dec741843f08821f8c2f58ea50cfe1b747684ea58bd6030c3c0877f0336392c44a8f15131a173c30b86111de23a5e9ce8f8094eb17ac06187810ef6376c725803307fa19fc71986dd01da29d472747e3888210fc74b808f1d4a391c6ed805f0fc53a962698f2f1c26052493d8eb89d3f1f8c7234e97822e030c3bd8b3105aa17c47038f849d0f3cd44c887810efe0d641af819b0bd6173c30b8613063a3be47ca82f518b13a0e0e180c318e9389e0e180c318ea10fc2208e9b09a6389a731c60100121f8a6c9d2431b2518868f487810efe26342e78621242e3b82703cc7f18ee1c246224d9398e6360e63687ad18e12cc602793f08377263431a85ce8187023c061919f0376114620984071bfd06ee04780c3233e06ec701841f1e71030e06183f90387152429b81c28187152429b80c30387114c26984508187030c59893f9022e218496786130edd030e598808f037614dc2a281c3108e4c8c06141c386a214dc1af85450e4e070c2644b319662023c0dd8e0f08263d5a598c1bb011e47d2125c24b233d06ee59892531b0506d61b18351036a06ec2f8822296632cc4591842b1e82467c12586bd9646066c2fb86331dda1af431d424b8a9214dc6eb824b08ad360e5988b231c1e37fc42383f91b0617543938e1a9b07066c5988dff0bee218430d8e170a7e0f4429b87810a920d9439a8e1f1646383c1fc84a310c217ec42382ab084e1b0470384bb1c361bc438788b72871231e70b8def06c60d6413088c71be52cc620e8b30993f0c6c4344b319646107c9298e0e9647066c2f5870c918f08bc61748698efe1df430f88c68e071b2c31688a122fa1b0c74681431d5d1b0e01993728c671e043bf83d11e5113be79780031f0a18cc450917d0cda05247b684ef1d71196e7928f411e7217fc7a881491d5e13d4361447188e21c0c32d44ef89de1b0a38cc6d90d823c62361c77f0efa188418c87548873218430d8ef50d8614fc1e7819b0bee14dc3c0854906ca1cd477e842b01da1c6477487671df2467c3ee843927b2228a38cc0530296054475293a11d05130e43082d90baa3c74215934e85b310ac31686d910d102b60568f0925b63c742fb877f0ef60b5c39784c309763a1c0a88f0c815b218402e889f23d202b478c861b11863c22056c7191cc6227c8f485f7079e180c02e92e305d602b411487810a920d9429f85370336206c7549257024a3c8416c87351e11295631692d70fcd29460a18e968d7b07bc430805d1e22186c7bd8a511c8e08647bb86bd01da3352528c8610c363dec0f7805d1e22039c28549cd94a229543d58a588e1b1e043bf83d10e192316025820f24492216016802f1c4d1ae643085f7079e1e042a483650a7e14dc0cd87350c3622147c986b900052216430861b07ae2c8c7c08ef50ba60174462842d139a22140a78e9e96471ae40aa8f6d110a053c74d49cd9ea63cf47b8861b10c1231e27587548187030c7038f53081a3cf2061c0c31bfe105c79c40c38812108c7014095812a030a442c5f723d521a63608f090c363c62430c7810efe066c1e785f70b9d1b361e887810efe066c36685cf0bf6186c9aa91c31e911b362f885f510c2180c7788ef90d9a4b52430c8c726a23e123f0c5d70baa3d320c2c061045a06123ecc33717711e2e3c58b3d0cb22cc23c5c6570caa2cca0c2c603030908ce1c8836b05360ee411988548df7) (ReplayFast.packedGroup 6 0x3d7c38c81b1238500b6022807b0066001431d81ef10c200b435e8f571e123b94308805d0a163d7a016c04500f600cc004800510c217ec061805f09a6013c71f8f091e4e3b9401686d901ce017446b822f1eca18647af404f8c4e01ec00288610bf618ec0f785f7079e030c3c0854906ca14fc1ac853706be066c39a861b063a1c64027805900c63c04799815f1db9018e0318edb269e228c41d8c4d0509018e02e88d71e4233547c9405f800a18ec0f788611eb63c547978ef10c361ae402e8cd51f0100ce002824b07ea1e0400283cf0efe17dc3f1800510c200cc02f8df30db21b2470786111c2d017e0198009018601ec02f86d90d92018c7c08ef509a633bc0334063800a218406186111eee3bb42698cef1c8d017e03d8009000a21842fd80c31e2a134c9f58e328067002400288610066017c0318f151e22134c3088e3303ee3c62031c0c3000a2184019805f00f600242fd80630c2218647bb84d300b247da031c0630012001431d80c3273a3e048cf867518f9017e1fa81bb1c1d00ce061803300be37cc6f7939d1c2d017e00480c300be018c9d3807b010e00b403384d31d2e3c5203dc00901da03a478a84d31c65019e719939d1c9d018e0048ef11dea134c0fb8e2e8067189c004800510c2030c30c803300be018c7788edb09a603b402c8e7480c7001402f88610c320fd400480c30006018c78a8f2109a6235c7198f0101d25104056406380be030c07680630fcd000e31380050bee030c017805909a6000c74d88d716623cba031c0c324c1016600285f7018600b44428b31009d00ce00288610c32211c0618def1c3e019c46b8df705ae386c9ac87dc801319340028009049600ca027ce471c5e395c7778e368067001443080331646186c3744033800a21840dd80050bee0f3c3bf819b10c61ba2004c00510c200cc02280090da61aec78886111e310116125800480671b2c004c0c318f90016022806323f201ec0fd819b008a018c31985d1009e2c8c00280c300123d047888033087e0f8407686d326690026027800501861b2c02c804f0d96066c02280630c6617448fc82291646001400480c31e0a03b40c28f250cb618b4451883b0da106160028f0501da013c365819b008a018c31985d123f208a496180c322f60c3c7a885ff27921c0c0f782d480c7013c0228b23000a030c03181970d96174c0da8f051dc2061402e8e69119211947a441b5809e030c00280451646018c0cb86cb0d8645f445085250d9a3b6a0cbcf411e223bb401985db087e03b41a283e080c7013c0228b23000a030c0318f410066176c21f83e110ca21dc9b38045164600140e180e301d239cc4628e4680c7013c00281c30ef6018c74184431c76225446285f51cd23d3407180c98f0a2b92031c0c3000a013c365805981921b0a027c04516460f4400281c301861e043bf819b1d06013c7a28f77006611042eb8e4b00c63e0430d85cf0bea3e1402c8ef10c06017407a8f15118a39dc07180870fbe229c9a840f58c0603b436c8a5480b3013c0cd877f0f0201141e880631f02186c2e785f51f0a00147a2803316463ddc061807b24a212e478a8e7701da1b6402c80870fb61f7c8be88a70cda1f747b680030ec213ba031c04f008a2c8c7bb80050d161b0403193f71e29018e027804500c63bc48fc868b0369018e0278e831e8a1104725804516463ddc2eb80050066070c061805d2806232473b88c51e29013e741804516460f4400281c301861dfc0cd84d30be2013c03182110cc618cc30d81970882391c7278e331c5e175c07a4197833601142f886330386013c591800501863d041308f0509ae3b820afc22f01cd01160e1800901863ce40228f5b09a64f5471f404580123ce40e180c314e900160e180090186066c00285eb16463ce40228f5b087e3b443c0877f0c2229042e7404580122c8c79c85eb0386030c3c0877f0efa066c26981971c7e3d7c2208a410b9e184c15d8f64800b00240028e03008a020604485490a7e057a002c1c3000a083c9298e131bfe134c03183dd1bb61adc2fe808087bb0f440e187810efe066c26985f100c6173c35b85fb0c360204727426187a21e043bf819b1e8a3d242f8861b0b9d083e00283d103861e041b1877f06b2066c7bb8f4109a617c40278e470c66173c78884411dda186c7bd8261045e30d2002d253000907ee92881b5849a3d8a002c4a70c9a0f440e180c30f021dfc0cd8e0f1c2e37fc2e986cb0c360f1c21f85cf0bea386c0fd8ddb09524d84450889f114645f445b887726e60f7400284710b5e122c6f784cd1be6083c92082ab036a1c2a266c7e508ca377a245c07b24a212e46f98ddf01ca122a254ce0f0c0637bc03d92510dde32220fdc43f0d96174c97b886522fa22b445086290b4e180c32e8def03f601ec9288df2894f030c9298e0f1bfe17f42548df3099a376c25392f6899b1a2c0e188c51ec512a69298dff087e1aec345864d038609ac3748c88894f45f4450936085ab0b542da4461845208bc8fc8dee868b480c3f340e781ce01749ff42118f021dec6d241b5836a30844c0864f0f8d06d63288659131e1f1a0cbc7810ef61b7433f40638f021dec1a2404f8f021dec2f882110d0d00260e180c30012065c746811708c23d0430087e1009e38ec2698f450d9618b444f91e900c64964734406380c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc017405b802a016c01c420f80224922031c6f30b61007600e8443087e418200ed0650882447a00ac01d032a00740c68063003a266c00a83d125e6084207ac3a101e907ee19891b083ef0e8c143916c8387040c14041b586f23a2207ac33127c101ee1cf83fa80cf058c3bc839f1281018e00e899b060a018c7d981fa80c70074168899a804f0d8c0da4023882210ac806401d80ce00560e1899b002a159c013807b0cea0f3c1e983d4802b264410781f701ea070c4cd8063004e171c2dc8015079e008c2cd8599016a00743438e2322ca0f8405588ea87c30f3c725843f1c75083e0fb80f50386266c0318027002a008c2cd8599016a2384107801d851a0072107c94f0b8e16e41e78687124a388c32c80a91c96459207ac0f5041e24ec2b181f714d5083e07a855f0ac207dc4a740f581ea288c47a8479143d007600e803922ca0d441b18003043907de0e1899b00c616642cd8027003a0054011877b21c2459405d834f00721b7c8bf40f581ea07dc013820f14e20c1e180818a841f009c23c86a114b107de01386a1123103d60e1899b00c60e4c0fb88e10f5e244c07a851d0c1e23944838fd111d907de0e1830707c2008c00a80b50386266c031801d0a3e022c5208e79041e02143d781f71f310f861b781610ef2266c031850308f2089c3fc87fd10fa147428f8a4b07c2291a1b2c493020a0d921f0c1050af2124c1b2c43b11150c1e49d8479126d07de0e1899b004e07dc49d8a6b014a43844dc41f78386266c01380a7015207da16ac381066e38120e1c1c305a33a6423e84831481096e82184412115092e1bf824a83f7269c3d689a08387009c0e189a1004e0c143d689a6815b047c040c0c104de41ba013c08113360d940134081804e018c0fd859b05a9009e01383e10101009e2e085c70d6a0fd40138977154602041e7894904b602fc7b380ad100e076c8cc87ef198a2a7212dc3d107a611ac2c080ac804f02042e085c70d6a0f441e98027060e16042b3807b08d6193412d82510016459436d800307a20f3c7848ec71e0a0b4476d430793361ec44d3402780c6171c2e086b50102246401387b11335009e1fa88e507a2009c00e801507a60f3c2c0856700f61474235864d11f2022c483813904a20484005916508a23ac2040c081060e273423c848514c90c1e47c890d08ee23fa0dac003043d02062e385c1036a16044cd84670a8214c435a80810ef6171c2e085b9003a0e8c1c193970d06078c1438367078a097c1839284836b17042e386b507a60f44235877b04a206d48b2856907ea0632138c37904e10fd61e883d30b1e035c235415f850e057a1f0c5c70b720f4c1e78f6f08a611542b78680815b0f4c1e780ad0ade076c1eacf6f08a50d9618281fb05aa0f542b7821184220d921eac1fb0766164410b85550e62099c7308165060a1df41ea83e107ea28545418a9d024a0d942888a7907be3d642cf43f58f6e26821f0c9490f6e253a1eec14f211d084623d821087b70dfc363436594ca11f448642ef87b611ec17743458eba0c42187ce89020a192216ac16505a90c261d98266860b0f4400e83d30046163435084730602461c06c42d987363f4216bc1250df50b563be844a85770e24339879285730e247c341c38ade070a142c459210a12ba140d049208e411415c81f90f1909861d3826684970cc49c7422f86fe08ba118c56f1ded08be14e833105c508a614e833107420c6a108c48711fd083e0828a5e83f70f4400e83d3004616348c391f083ef253c870892483870f4c1e793e4837715a496340f58ad21dec1e983d501e906d600e8015244200e20d8c5692655065e143917680c7018c4c640f582ca03d20c2c72f0ee9057e1d191f281eb16142a64063802a007404580628103020451787b5154502063de808081cf106420b842d08464452061c409082a4042056c5c70b8216e42e580ad151a0c1454940ad815a1ec43d68a9c815b2a8c3db8aa881031ec451c406380c60202043c421203902061e883cf0102403c203901a81030f441e78413083e444a03dc5672819019e2c0893280c710a41e883cf0836103c806405f832a01761bf87d880b303fc2f140538ffa21f4256404f86124c0a022c5b30b7a1a0a019c10702062d7a017cc49020a2d52016c569196100263a584f6800b329c3d68ca480070014001925300a60202001c009000a17dc019802d16620114001802f16461af46eb8f76805f001443085fb01863d6c7ab8e9109a6375c3088617005e38fc7848f5f02be3b92001c045000a17dc0168b31108e0b5c019800910c217ec31d81ef079e030c3c0877f00063d6c7b08e9109a6375c2ea802f1c7e01ec78486d901ea0b6477288a3241220ec7af82810462050c1148e6d1d620c349ab4003800a092c0cd80050bee18cc022802d000610e476d4003800a218430d8719108e01140cd85f70c6601ec29f83cf0a6e1e042a483650e6a00b416b8033001217ec061805d0006021c3ef88a7098501160028033001218ec0f788610186384c70184d31bae2c8c30d8ddb1be6383c38c8e1701d611849e4402d8066001443085f7079e1e042a483650a7e0d6429b835f033601140168e031bee18cc39a861b1bde0c7470f82f5118d00b60228033000a18ec0f788610bee0f3c06187810efe01ec01686170c4648247ab8f091e4e) (ReplayFast.packedGroup 6 0xe9c1b342c18ef61bf2158c3b106cd075e0eb868284c7150c22e84f683f3098c0ca826303f20632156c1032091098e307808883f305943bd86488177040c2e740258582147401282c10afe0ac4009819b004202243008349070a098c15689c926da299c05d8e4101560e4450b832d20be16940fc9058872306740d0874f0639098e04480250c020d2416087af04ce268a012c2630582267c04483330bee006c0128309026e172a156c39107260e344bc8aa5055a285a131c2c10e8e098a121c24310e90b061da82c1031519b6173876705bd0b06131830105821ee44ce42c185820222142c49305090b061da826305820e14040818a8583098c54282b100360094266813d142e0b0409289c90562004c010890f016609e405290548583133450b832d071a0dbc1da826b077221544028f7d12f202f40a082511d590ac64a5866d12960ed40c587af06022542136c26d077102060b28080855b0eac0ce81a1026a1d4a0f8c56f0559070e2bf85190b3904563b0831082271eb4518410d8f761ed455240ad814a05aa040c77d076645a2033c10d00ce0d2419b860080cf070c08683a512aa019c08683a70746273c1d08a1b074a006c0128137023e27ac00d802101b2020448a4067822a04341d181f1004a04341d0801b074a04dc1d1802101b2019c4c180ad11cd019e08683a3003600841d280d90742004c012819b135e285c4f788ef03ba09bc09183730182019c83b8113056241aa0f8c9a907420e8c4eb89d50ef2058c1d2801b004a04dc08f81f1100e3daa0f8c3a10746275c195829b06e60e2c41f87c505820eec85f4115821a0e8c1d083a7074a0e2c08a81c313922a944ff8979142e1aac4f341c3838604341d183a1074e0e2c3bb81f102c615dc3538a03139e286c4f5837703ba0a6c3e2880723a51a9e3d681c283e3070c08683a7074a1eb44be41c3811204341d183a1074e0e941c589c1152a25c450889e30d5627ea08ac7010026008408683490f2a15bc05d854f004a048c08a83a307420e9c1d2838b0d4e070c5018a1b12fa27ac536895114fa0dcc14d816303ba20a405581090ff2389442541c3804a004c08a81f112b627bc4f9892b0156070c7c141f18ef20dcc0f8896712d625744ac891b10520a6c0ee8eb283e30dcc3bc816303e224f44ef8a0f14b6077468741f182c60dcc3bc819b03e2275c505892d03ba20a405581090ff220f482241f182c60dcc3bc819b05361aac49389dd08b2042405587f9208a07c482346ab8536058c3bc8711100e3922353c10d07420e9c1d289cf135a255c4d789bb124611640e1ce2b0ff1043608681c301121dec3be899f0d3f268c3d68996838704341a886c6821b004c0cf801b03420084086838306ce002c01c864d239a02ea086c69f077e260c1bf83690026008448f899f0ac602cc473940b0bea200c469891f0ac6261c0098025033604340e1469f833e06841b380130036008405980388c930e941c1916880630e04009819f0336008414680311cf5075e32481d715491a0e5188a2b0f5628d2336c7b91289075e3d98a9881171cdc0eb4089930e198c2dd85cd01161cbc0128013021a247c4cf80130036022447389931316021451446638a3e19862b292c68b6b147c2b285b48cbb1cdc17f465b8a3e1a3a328d36f03150b5e28482d68c9f0a6c33b46498f5e1ee454f46338aca147c2ce42638bee267a045c1bb0026098c28f80250226261c28e851f0b76004c1f9801b0b8610140458107131618b63168413083e429a316cfc9080e3f1a131c1bb0a3e00940098113003627d4521808b1202021449e8263020618b47cc4631810a397a316c0a5014e26ec0ed8a5a8923124425642638026008405981db04c518a608c8f6a8c4f1c7c6c34621823e3aaa300c013004a06840cd8b8d05c117f62c193de8bef1ebc4d145f59306029448f42ff85360bfa2f8c8351eea3cfa2edc0a9014e2dd2132c78b15de2bd43298af684bf099408d825e8baf030c80645d184ca3c8c0684017802e003405a45cf8912178a088c1110f49172e2c084fb0b8f14cc2ce45c1814a3bac19e45898e8e1c4c2cb85888993160c2aa44c5899218c426245898b121e822dcc5690b6b15fc2ce45a78b0615a43d2811123290a162ae81090509165e35686a707a9163e2c787ab0f6631c22c7cca90f7231ca292cc6f194e1ebc652450b80562422277c58d23a110b62de8333053a16fc2d9842c89d318ec714845489af0e2434689b522fe199c1ea41118c3245fc3208110899b1d2427444c38c82186c1ea41af86be1dec1a8800305be1cba00ac015035d0a5e00a8296895f005435744a9802a3c5a253c0150f3d122e00a86aa840700541014471802a250a233c0151a0d118600a8862846f005411b4453802a30ca066c0150199034600a80d088a30054526444b802a274a220c015197106a600a81a8838b00540e2443b802a165a08dc015023510e600a8662885b00544394423802a1a7a210c01510dd106600a9420882b00543954409802a19821fac01524390f8600a87968223005408843d5802a173a014c015005109562c4825487a70ccc8d843d18bfe175431543cf809248e2182c04707dd0b469c4831f03a10a063c0877b0bca19fa036c06d0b660752108c0ed10a505b6082816c807f0d6c1a682de8067184c01f8638805f)) (q (ReplayFast.packedGroup 6 0x1c6433085030d9622ac28f85ad0d8e0c042dd87af14fd16ee35985ba89971a84265828327e6122a2d6c42f0ace19c42d68e430f221c0e02691548cc322ac2c2865126da1984530830914de19443d785b914d11986328858526da28fc49c850f0d66198452e46cd8d1e25a2365c6cb0d9a1c0c38347198a3e297435989388e0f19442428a3e8e071b2c34787b30f72147c28186c7052e1c1c4a946d98b02123c06b8693247e1ac47c8868e8d9b1b2c36c86cc8dd31a4c36dd317247d1b6632888fd0ace1ba499546cb949e1b2c28f86d88d9719443478a628ca31b2c32887028db329dc28a86da8ca319449fd86510db2100a369c50914911abe28a850f14e5100e2c186a1248a100c2ce8d430c3e4fca328c6d90cc2194438c86af08f21b4a328c6d9076a1c6428a8a570ca215a43d78a528e33240c23c8a448e1b11e446f47078d6629fa381ca4f08f2242a36dc6db128d03861f783ed001a038237ec88d09591b6636c86e98a3e140c357c6af11bd1b6e3598a768db3147c2818479148a1b4e35989348da305d445546cd8f66245a365c47f08ee23da364c36f065e1fec3e446c7929a1acc53d46b98ad21672359c3c7079a1ab2357c3c7079a240c356c55d020a014c745469f853a337226ac4d51106137a32ac0530b3d18063f78bce8beb062448e45c58afa0e7c1fd85090b8917361fd8a608b93058c1e683cb0a5e203c0bd45c590121f4c2c445c391be36cc494817d8d664f4a0b8c163079a0f2c297880f100605f406f81708abf158c2af89388b771ebc4a945a7879a0f2409584df1112203c12c4597820a12b22c7c57b0b122224407807a8b130f341e4812109bd1496380802c8a47198c51244b386fe483a258c4b10a4612ca068c0d1030d142e0f1834b0546087c35c804b0051135e0f1828909e10b3e3e482cf05fd13561e583cd109d050629d80cd08de49f40a086ad25cd130e2b487670ec21e541a482c6895f01d48af40498092093c08744a98ce61baa088c3a7070615bc08844a7894e36a43db8dae894f1ec43d58da689171604978447188e2040c0838b9888e32df40828d2688cf163c29244618bb218aa009c01309a90446009811088a7004c357443b8026130a21cc0130b2d10b600984d68847004c2c444218026169a20cc01308591056009870c802b004c00a429780260a5a204c013095d0f8600984a887ab004c25343c18026122a101c01304050a560098470846f004c23341f9802611820e2c013046d06fe0098452819b004c06640d1802603420d4c0130351068600981c4833f004c21d419d802610e20cdc013084504a60098420821b004c20c408980261052040c0130811019e00983e080cb004c1ea4029802600a2018c065251500969518794802707e4009810d1311004e009819f0336019c1c0821f0c9a002c0d08031025100861b787fb1d15006e05585c50dad004e01080130d4a06fc14581f90b86006c044802508da0a5440f40258026008414581bf0102009451a8289136223c4352819d12be02fc7b388070fde21d449742958a3a1012012c021002606fc14581f9004a02220cec19d033e0ebc73741d78afe14749b6408183f2267a010c02103f206fc0404021804206fe8c380128043142c0fc802103ad04a64cf89a30f562672009c013004204a2009c013052904a600981f90a16267c3db899c8027004c0fc810d933e1eec01289968167047c1968d168027004c146898881130434094408181022a943d88a9881031edc3d68a9e8027004c0fc899f0d3e0a3c010c3c307820222009c28f078218040fc85c90b8616ec00985cd0042068404080b30a8206fc6e686c70bea26a4350868113ca195400345f5851e0f040d085411b9a17342dd85c90b8602040df8013004202cc30081f904d61b244ab80c10bea3882364c6c70b9216ec0cd86c91236030472e8e2103fa1a8434080068d93077443a80a50ffe388441680c111661a844b946c793ce27244a58979014a0304710460183f2243c30088f10f760094484460183f2243c1e183bd0782180448a81a10a82465435082908c031eb448480898c020222265c6a11c390fae1c28dc085d3139c2a641eb892a146427d4113875e0b02086c10d022628d20f4c4950a36497c17484f88267125428d858707fe0022085c51b0cc20634247812f02661f3c06b83af0d4a125428d85870d8e3804134828b06b6067c0f481eb0052042c96887410e9611cc1ea84af07d6132a085c4950a36161c27b83ff095e1bfc1ea863707d61dc408583388d8f4b0c78943178dda19043774313862e0c4c1b346c38e860a9418f44d58ada1c7c2d5866b0cbe1e543b5834b0c6a487c1ea4497892e1442062c0c509a91af69b686bb8b0a062a35cc28922ad04f6008800d02790886110884708a91abe254848e8c9342840a19004882f0ea41ad82a504bd098e29e8262835f1dfc0d7416d8aba05b2061c417018512e625c86488d571b7454846278ada189a353c3811cf907ee1d081fa86c70d541b1402786a2009a1a0c0031bd508061b9820082e70de40b941918682064205bc8e9016d119e2c384668d0737a44c246498c3a3bca00ac461002917de1ae87ea88830dec43640d3872e1c1a03ec0d300f906e61c481b886c70d8c22045cf99221ec464a4391854a1bfa088c1111b9906860cf81a10efa) (ReplayFast.packedGroup 6 0x1ef46e345239afe1ed41808dca8a171edc3dd8d7c84ab0a1c12a44e3890e11f46db44d5851a0f6a255c3cb032510e613c8c2688471eb43dd8d8087970f2c1e6c02b15bd0f2e1e58c9b0f6e32621e5c3cb1d7a32721e5cc970f5a326a1e3c19d0a150d1e1c48420867f26d40e2c58d038909c600884a0838b1e9439f81c484cf147c9b64255866e3c2a0dec283085905ee92286a10e7e0a0c0ce80150c6e1b920b8c28d034904262f983ec819f042406789a482571c9c11740cf82f6157c08481bd095604ac3d687b11536099c401892102c20f2c1e6855f0aae1de42ba8851019e28041bf83370e4e01744f4839d02e2272c1bc81dd02de219c1a3417184ce200c2af8921019e28041bf8171051a38120dec9210abe155c0b083cd079609543bc8575111621e428981bc84ab05ec0848921154e095443f88030b3d0956084817b154e1ddc4908255020a171212ac55f124216540de417b825604240bd87fd100621f4133812314fe157c2c7825484cf24842af855702c20f341e587790aea14ba0bdc12b02460424490855f0aae05ec53f87b114ee3ecc52e86d7137a38c43e489f682f70424490855f08b205ec50283031dee15bc53786d713a219cc23d8aa084ab24842af81bd820a0f1a0bdc55f0a2624842af857502c21de40de412b82121354490855f0aae05841e683cb146e1de42ba87ad0b12222c51987f902560954512855102f50956490856d1f7e0ae451086d7136505ee490855f02c206f2095c9210abe155c1e583cd02c2222c3fc817b144a04ac0dec1050a4505ee490855f0aae217c31389f101fe3ec2095c5970abd042626a855f124204ac3db810909a2098413382550e8e14941a983b113b20a0c14b8a2104e226cc4da842d08461c5421c41098abe04ac3db84d502f606f4292812309c6042477b856f067d138e26a812b0abe1edc0bd81bd09c614920dec4d50256157c3db850d0379138e09185ac87930e9c2c684ef038a03143d241bd879206f42af847b09c625ec2d383ad1431138e1d6829712d2169c506417b879206f4513896102f6138c51343c9879228cc2af847b052e28821e4c55f0792121c48844e38a1a157a1e4c55f0596121c23d88fc867f11ec53041bd8abe24842b985770a4a06f44b78a2707660b2c2779187038a29844f089b504e226fa0dec2610a9d04ae0de853b09aa0c049fd8ebd248a289c4b08731025506f629d84d51242157c2ab8161079a0f241e58a2d04c22a042b985cd0e6204940de84e31536220c09187ef109e29dc19f8e888257157c2b983cd079204aa2e6c4d5061628b229dc3ad0a750e463b686370722019229dc4d5140e3af4509413f8e922edc29d85c9027e46ec34d86950112232c03245c9854a20e2084ca7313f2157c490845902121ff443e83c68b8f1d2c3a080648b8b24840b083cd079619822e1c49b173916ee33c879886770f9c1f484390676462a0dec9210ac61ddc0b083cd07920f2c0de410d8b1604340c3412b825609646c284e28b5b144c2868a728b131ed42c445978a2628922c7c5130a1a29fc1308a728aa3289c2828a24878f0f1c1e68551095916263d88a2c8abf05c44cc4525950e09845194523878e0f341e585510df913560b88ee286770cec28844ab94f61eb453f433b89320332165c591022105e63b3879482e305c40bc833b0596135425585f5127e17144a944d582f2128c0b886af0da512ae165833b03121354255897e89ab05e42ae816109aa0f1c1e683cb0ef2222c43c85968957135416581711512048425544d5859605c426a857d0af62a2226ac2cb067606240b8896f0af225fa165c2cb067512ae0bc855d02c20cec1e383cd0792137c26a88830eee21ec553852509550cee0bc81710b5a289c50e8507078e0f3449881610aba0414256887910fe20144018523146e167c0da816f146626cc19d856903720fec4b04523879a0f2c3bc8579111505e62d681790a4505ee2c48889101e0fec1cd918713b105e60bd8171079a0f241658a8914ae06244bf89170af6048428784df1112203c0bc88a908f2121405f89ed14de2a842c08f4a85970624165896511c63af4242897485971324398806702e20f342af8a870ca20484165839b230e27a22afc1710abe29244828ebd090a2a022afc4c90e6215ec3bb8163079a0f241e5812109c6220c444884f101e158c2e1417b8abe16b4498855f0bea0e7c2e3855f0b1e05c4090817b10121f4c2dd85888b8f157c0b8893e8b1f05c42bc893e8abf17240b8855f14e62914357858f031225b22afc1230a3e06242e3868f0abd171e0b085c70d9a1de40b883cd079615f41cf884f100e1a3c2e645c782c21de41e683cb0b8e15e4427852f100e200c03d897b179e238a2e4c5ad0a45171e0b88a4908f224120b8c51d02e1153e184896082e316b40b88a1d0d1e288423c88f282e3171c2bf83cd079609842ce85b50a9e15a40c485c902c205c44718917120624442be877926ba167a0b8c47912ca294c52b91ff0afa0e7c1be81708b931c3449a45c78afe171c347818912d2172408f8a0d023215fc89c45c98d1e06244b4857f0b92098453745c98ef215f41cf85c90a9e1672218c43100c919862f1856326b9157e2af894d0ac229a226ac3cd079213520f5c57f03d51946543850f14a516ee49f850f126916b632886610a06))) (q (q (ReplayFast.packedGroup 6 0x1dcc2f3872f0b7e018c6ae86c28d9b477c42645458786085a24ec545093a0d9a365c49b093a37c403246c7893a13dc27d8401231d094e15c85391c621dec0e8825285670a6c08182b28d6735e43d68d7a8d5f164c6c9469f9c161fbc42b8ede8d3b1a743de87b50f76374a34ec69d0f5a1ec46c4469d9b161edc6c6469b9a9e35341ec8d4a8d2b1bb4375863503391a0e1c291608cf714cc448466987da17cc341466184fe09cc61d465182660052058c3e901621152312cd6b171e116468e411383c6044a189c5bf0b661d2c397876a8097012c91142538b0e135c15c8389136a0aec299871303f200543a5863507fe18946dd850100ee094c00f8313026d074672d8587057226d415d85330e2600540fc874b0c6a0ffc312850100ee04d40e84221816208822ddcab3164a116458243f587121c742dd40af87ea02bc01446318d122adc0818b08844b0fe487d822485631df40f182b0836f06dc569462786661a7a2fac533278d169e33d866900c90fd61fa80288b4b023c02a406b800601aa2cac393073a33aa2c4c48308fa365a248d26d09221ad22bbc3ff0e9613f2068c3af01a1157e24d84fa89c709342674491855237c21fac3f52651114e24d86fe8873067400a86370bf1108e1fa8366848309045a087b7167d09063d687b1167906de1948ad482fb02cc0be801b0b26063415d8713136a38c4146867307060e941e284f10eca079c4db869d00c905f60598adf03b6138a051c17d1931006e05981950ad20904870801b0ce21e44051858126020a540a0cecf26d5006e0c58195016609048708adf003609ac21c8e0101ae1a947bc401b832a09042af8adf0b1202cc2c085690b3a43843078663003602769b1871d0e261d8c0fc86e480372b7c04e80b9016619343358de9003502766998db11b7236441c9842280372b7c2488091003602740db808f00aa114c5b081410aee169200dc4791736006c67e449199b60e4c24845899aee11e46b6455f860e0902248ccd71976108c66443cb865e040c7164241832a0f2c2c4824101662b7c14b8dc90726076c248860f0d1e34fc6cf851f084636f21e5c18b0166065412082970b122b7c13f860f0d1e1b6428f83cb0abd162656f8d7d090a35b22bbc32d065e346a120cadf048236dc23c8d9e848331ac1208adf230e1ecc2428da28abf1ecc6a08dbf1b46108e1b5832f020e0ee43fb8630848331ac0ca80b315be108c1208db71a162ecc2b0838f0c1e1b2469f42418b1202cc0ca8adf18d6108c682838f0c1e34cc5d1836f0d92040c197855d077236c442b871f0fde43c4120816a8aa3006420244d7871219cc26b82ba852b10bc8ef82948a47022446541a1936a068224cc71303f1080e4da842d0d1a080c3a287a282b3041c0ac44978cf2199c0324491892e124221cc439093112ae2578d42893332bc1398cc2892f09e413e8d7c8923330c13f8cd88847108c67a827f1a15108e13982771af90f2e1c9842286771df42c8849706750836104820d06cd090612080a9014e2dba120ccd1014a2e8a109c7b7005505f63d88c9c8167326c0598551079605f43d78c9c82830e4c1c68d6281fb1dfc8da40b38aa20f2c2bb80fd016605043d784cb1a1905062ca814115be09cc1c78581085e1ebc6078cdb0cc603040ee85a71b4616b4042809f042603bc34582408283159c56f87af0d1e336c2fa850310ea36ac33187fd0c9a1e146df887d26d6041425540b38aa20f2c0598551028203f42a883b5052615dc56f83cb0b9a10bc139858502ca159c3be854d0f721a3c1888cd90abe147c39f87591b5636f42508785020a03dc84d40fd8aee15441e580fd076a062c18081650cea159c98080b1013e4dac2c08adf0f5e1a3c2fa85030a3e158c7428dbf22aa368c3fe8105010a21f4248808f1e8d09c613883f281fb154407e81418f72342a07ec0fd07961544059c0b315bd03f656f855104e60e3c2bb83cb0932158c36487af0f7237240b2842f0b02159c3be932b076605042a683110ec2071439f84a101fa37b462544998abe15420a0c165085e16042b3877d0a4615340588499028116561da8306819f033c44d45778aa216541da818b15be0c042bb41e583ca0f822bbc57708f21ebc6d145f586022ed22cac55115be0f2c2ca855e8b9b1ee43d78dc88b2b1ee41b88db71a16382c1c782730fde1ebc42b8dc9077213341968d6081671ee41b88c0d1a160e6c06087af04e6372426680b318bd15de3d78db88abf1ee45d9455198d616541e585510516157c2bb45c5a61204e22afc5810abd165e25786ec8aa30f2c2bb85510b29144625a85108aa306242c0842f0cc615442d385ad0b2e084a2d6c67d21f646622d3c581001a003c37445979d963cec36d459595be32642428c788b1f0a2c1d181e302e21a94376858d8c6a271a0b8c38102e1162623f8ade8aef321456f847918f115d608181051a6d157e3528f4b0dda12bc24543cd8cfa0f348cc45518b02099c2b3828d0cea19f4377936b016218dc1f9454f851a3b0a220c26f03ba110229dc7170e4a07e2248c42f26d615341eb84908a5f0e5c08f8525820a3f4a291c58502ca1df42888499085e46641f4814089570f5c25843cd801e43ea1e5c3cb0799108e1c78d0c8797148c1e584230955142e1ca82fe8847108c180850a8a4712ac1e58d7f0a46) (ReplayFast.packedGroup 6 0x49428544cf86624e2a263cab70dae2bc2262c12502422b1225cc12502b108262ba8b81020e2ea201fc209007d10f61ad834d05c507960f2883688131fbc2a986d7087a102442f8af0887b21ec3f7850d0aa6124c082816d283210f425644b39b9e07dc00a81cf092d004e2d580130cd6197c09444398ee60c7c18e86351ab900260048216875f1ec464442ef8f9206d4698410d88722db2004c00905dd042e22781350faa0cd427140db89ea13b43b54009a6ca036c24786a50f9e035c00483af051638d47009411069a04341e292870dce02e4085805d1bd202446e285a482b30cac0ac4409955a1f24574413382661022254c5ef0be63f52253cc290f6230b224ecb190f5a2c5a235d2bf1ea9018e0018062878f047c1cb81e681b7036c61a80db08ea11f457e437386e634543db8d1286e71eb43d88d1081b7036c211821681b7085c13080db05b5063636b80ab1dd5036e177821708d612741e380db031a0e743bc8adb188e07741b98c59053612645ae418d8012308206dc21708d605d406d8bc882eb164c0ba818c893b11ac24dc7ad191512660b08801281511ae23582ee892b03d4048446b88d6124623a847d156511ae004821708d60f1c1ce87790b2605840c680db092a077436b83790ff2212c23a847d09222c1224ac47508fa2bb206dc135066a133c25c80da89230a6c62b4473857626d424c84a8878f1c8411a8303066e0f1c04486e30e961db2235c7ad08a711d423e8b288847108c26344398f9232da211c1231cb110660548b44878f0e0c39083031c620f6c19b83530da90dc638980648687176c55f80ab15f10cee3da8c8c85b71624671415fa4da057a159c375056501ae16d806a862b059419d41ab8bb206aa189c3a10965094e1cc825285e738c426b417d801205f216ac7430b91098e1d4841884670ca41194253824a1972127c3af0ba108de1bc85c08417181495a41e986e20dbc5d341e782063f4a0e9c47508fa2c6a0e8c2350cd210e20e6cd230f6234820c2c1051a3d057e919843a8013085c004828707020694004859302be035c0c6415f8012161c10b85931d920a1c1c083a3078a078c6e7815f0d620e8c19b849d237a4b0c280876109f1018e0f18062811b002c0468f9c80fb07a457340098b26063410b81cd051a0e041d283c5066e085c0e680090b260a341c083a5078a146c0c2808f00fa074438683d50ebe1bba0e8c28d07020e941e281330a36162c24a818703a218dc3b28651098a14d40e9875f243e0d6c11141d38dba2a5a0e8c1330a360a3411b40098012085c0e6828d0b260b52004c593031a085c1c081cd051a06941d283c5064e074c00481d103ce07a63d68ae483cf2d0458c8b39161e193c55f41d3842e3af40e641858b0e04cc0c241cd842e0984004819795c61ec457341859aba07a209bc781135504be3a885b081b7161c0e991f913b5031632086110dba1ad2031c1cd00c6016c1b34015850e078c1c080148143002c750808d8c9a0232031c2a5039e0f1a025d24b002e04da004c2170702164c00481e3050e06946fa818c802b065c025821e801300540ed82170b260e040048e05051a0bba004c009002a076c3b382bb05dd005600482170b260e0400a8769018a381200ac21701420a34377867515b1002610b80630702079c2c9818d002a094c10b8381025e018c0d2833704c20e940b28009085a036c0bf85f4825f1d040c240db8b0e061c24f812f092100262c3857707fe05fc93e8008802b085c1c0806303ce085c047833701420e0403181a50b0e082c31b86350ebe1d9400a849b08a613ec1ad86c702fe036c12784c484472824111424f8be2127c38d86dd043d036e105875f0b0e085c1c08063034a0cdc3b280a10c6a18dc00a84530d8e126c27d817f06b63914130808f0be21c6c10f867501b5082e03180a1041604cc11bc6ef062e0f54204876a8417085c03180a10b26063419b8381034a164c0b283a50626161c37686ef0cea19bc1ea819d0ae21b2c131877f0a99079e2c98e0483670d9c24e834309f504de12781368143028410b41858e961d6c0c2406380c64d920c2c4970f25031614680a184c20016374800480c7085c1d283810a8a0a340478063136a02840198639046e05fc2bb40a1936a1dec2c581650ee61dd4977874f0e96171c390849703ce37c43658995155e0c542328f5c80c7085c2a28165051a018c24a84f7018a171c3c080a105dd018e2a28217074a06143138062830b085c2a2828d04c239140c2817f011e164c28984a7200a3fc47ee82f318be1edc6304185811e0a340c28033046d06161d2858b030e391403e8165051a09843b9874b09ea13cc0c285370a921b6c2394185874a162c0c3877309ea1dd40c287250b8e10d42354185a5de1dd43b983a50b16061c0978165012206141a18423036617cc10580548e3f0a1c0f1838120d2065a38ccc39175605540a98fc28e2b16cc9be442387020e949bd812f0552108a386c18d02fe224a383cc3f0f5a30f2289c5130a2e36743d68d9a830b4bbc0c240db9f1a036ca0f86fd010a3ff47dc8ff1201e08b461b83d918691bf664087ad18fd1ba63db906c894f021425381f48db7509435a44f78ede1dcc2f384f6846f1dbc3b985e70c7218442df82368da72f543d88bd089ef161c3b984f707fe18e2031c74f0ede)) (q (ReplayFast.packedGroup 6 0x3dfa0c2c18508f7040c0838b928577049415d4473987e1ec461d443198a61ec462741cd8862073222dc59519f20e546a944238ce608020f9c56b03e50b361ad82cc88331574740420d8006083215cc55b0571102e9fd84ca8227059408943dd9f6612a41f643a581562baa0afd17302be49f21a1c34316690dce1b1864a85df09e45a8423188322d2c5ed40c38976030a073c4c71659017e07382ab0066164c02f805d0325039e21182ab0066461c002405f95b20aac019859300be0aac0198f4304620012061c63b097a0b92043c40b05de039c0618086862b104c89642d18ec60b92167c27918510a46735885a848316dc2d98754846f1c5c29d81d284530f747ee4213a82a01920e9c6eb0dda18d404041c186660702019c03326c9071671882ce82230b441144033838a00cc08881d319c104460e28033046e339408887b119d104460e2803315f608dc67282170b261644088821319cd00ce11b81c500660024118837280672b6411b82170066116a11bc301038a08dc0048fb30e0d08de0e2847319be33e400482310f5a33da0e2c1c515a608dc0e28241017a0c4430c8591042e2b640ed817d0a1a164c8e885a70522313c1098c5085230e040ed854f0eb61d84047829120ba3142148c085188908de1208591038a11cc11b8b0315b2044458687b706022c2a11bc1c5048216442c98ad90522122410b8111062a08dc65f8213197908de11b84810d9e34aa18acb870f6e2e12148c301048307142c9847b052209040ed80088523071423d84910912085c18a8383001215bc1d2847d0a2e021414883c5011e05e47fe4491961e1ec45854241848212443d882131a9112466a387ad1a89122613b826f197912062408483161511f669787b11a5511ee10b831508df3ecc0044315838a07fe62987ad18a1071610b846f03fe0c0456c80338b220ecc19b84ef0aaa1d140e2808f0066169c6f68dd90bf20a7c18a920a88df07fc10b830108b70dfc1d983371db110c634e856f086107fe0ff800904622da43d68b6683ff11cc004823103fd0f3e137823683ff116c3d68ae508b600143d6839d0ef2155c23781ef06f2077419e80a504de08dc24c87ff0c9a0a6441681ff03460f3c2418d70879f0dfc19b82e105be14ec99e8ed3079e1152237c7ad0b2630ac2298d8288b708c457384830df901ae393806a88a70e9426a44338f7a4c42218cef70d3908de0ee823688473bdc2b78ad8882f0a6c1ca871108b50f9e22a91b307ce10c21f4d007083a40021c6c3031f150db61a593408607106c213842920210b0e03c8138857f17b4295868681e703cc90542538c320192100c56d060506361bc818c82b3094c092850902b105ae1c6836d0772215c0b08103053605aa0f9c45508ae0fa4219802882d720fc3f7816f02d60afc161852703fa07cc10043dfa35a48ea1b8c5090df50bee42a852905f5080e27e85f5087645fa0d0c3b1040614c49e887a50d52068219fc37d0e1211644688830837b26d41c48283067e06f41a983df23960dc43c943df8a66199c24b878f03421bfa1e0ce4d0f3639521c3c38708410ebe31b819a867712bc23742c98c6e19bc37742c18e860a7416042c583f21a52160c717173a44ac7668ed6855337a48e286ee81170a6c0454025805a181c2f683830ad21dec1d1828703c61a9c04682c1004a0b241e084b305520044162871e86070e243cc872d09e10b3616684f085df102c07385d685b7035c20b42bb86560f7c3e441b5824a04845f3417382e62dfc0838ba082e7040c0828d3080130b6c00481d3075d043607f812a801300240e9833a8013074c21182ef0ae64d940e9810d00121acc6bd8b911c62217c1678cc11aea35340da81250e6e114c3fc400983a600242c9830308f504361778593032a074c23d8b5d03a6323428681d30b2605cc08687f91086311c1298c58821b048c04883830f9204346988d19051a0aec08287371c0a1d6c3b390b282e71de409180910706074c0b883350faa02e45dc826b186a0e74623810315b6308405281dd02e511ee24d8c8c85df074c0048c84821b0bbc08644238aae108c5c84475865e0dac1dc41d383a611ce1da821684db0db41c7826c88a7220411f4409874a0cfa179c7f905e61ff20e9c47b03a611f457143df820612220e9c1d30602164c0c98ebd03a50e66443852d09c10d96092812117c50bce43e836483a7074c9b282f3042d0d960b0836485e70bcc2c98009060602e41cc83df08fa2b9a181c3a502461c8419b830307b61b8c290877487bf048c229849108fa1024422888315aa1cdc092825307be2c22229c1230faa0cd4135828b092202443bc855308fa18c45698ad1159e0e740ee80ab02e705cc8244399801211f456f42f388fa01f2167c3870e420c0c199829d0da90566732815883cb0d341e241d383ca11cc0e942b98e121ca20f2c00905720b3c357406b870a05941d58333053a44ac76682e11be237b4035812903c90b3e0b883a5016613541678b690a1a11f45a0849d161e02ee09280ba859f154c3d6847d157a2c3424e83990e6e049416742b988a605f428682bb05e638c438082b90ada154c23984f508ea2e5469182d919f113d65ef8b49050a2fca23ac07b08ea201c3f7862488e70a3423944f3820a34f2229c4530f5a0b6a05dc32b0175138e1c2889c89af) (q (ReplayFast.packedGroup 6 0x411c82790450422412a295c4650c363e442c081870315141628f852903e24d8c6f485048a531c4c38e81f883df07bc5b542279faa4d8c0ca418f899a315c1c78b5b03622e7c347818f1dbe215c3f78c75044e2ca43dc8ae28027147c0094525a6d6148e1fc8f888a2f1c749b144cf9a3a1ecc62744bd88e2178c6964111853a0e840884499a0d20b2a243c37f099d016602c812a85f7029417d448380c2217428941ff83fe05ea054c0a70152120a239c161014a077435143cb8dee0aca015c02b15c50c561e58315097a406a0dac487036a355a225c2ff089510ce2b182508177159c21780ba815302a424c80ab086502a605480a508e507be0f78517147602945cb41518a4605440a38f9a8a47410c0a58f988a431dec23d45138c124bb223dcae30a261ee43d98b40830b061423d8b7a8a371ebc59a42df989e040c16f4517814e28ea289cb1f0f562c82286c5652555142e06286e104451416047802287d302141f445018c861bba27ec81b0be113e699885a48913041424440a7814e02a45a844f782e2065227ac49d08110b1616482c489e31ecc60a44ef8276355406a44578c8e115a25ec3cb082240921e5c315084e103c80e4315885610a418a40f3897a03ca011c3cb083a008a275c4eb253913867e3841d1f99126e2728d64890f06d408f8c0688d7319c1968c5887bf028c60843cb8796107c203901c879740442099114879314742dc43c18a120a1217dc36f07950b7e6278107175909965938cff04e635ba128c39f1fa102f6188873f017a186429181a88467047c10b82fb046508161bc882f040900de01b84088283159c0a0867c8493147c1e442299e764c5c8df41bf8b663c6a0b4c56726d5059e1cd80c107be22a207dc0fb2122432c0a78fe081f703ec8528143201103ee0a481451f9d035606a822902aa054c7e040d59fae431c0a89088810f09943038499090e195c24d402982ce00a404381be812704840928be8810f003402d4029850e0a2c96580fb050e0d3c1ae80d508d60934143828b01f60e8c12882df0492059c1a7835d02d2059401481391d9a48dc76487570de6374412087550c1e1c9c3ac85bd0c3e1a0434780071ce2021c63e8d55012509262a091b10f5205940b38ec507820d3c1ae82488783059427083c109de13c40528ac115aa3afc56f44f182ca2d0c5ab8ebf16c113be0b28bbd18363afc61244e182ca2f546168ae716d23a7463142df81f609340b385410a8e05941d182df23623b1427d851d1d910b7e16f84eb04a2209a16fc5410a72167476440fb85160a1c126816706ba05941d180fb25960c6c18e8071105503ee145828725960944145816502ce3b1404780fb1d7638540a48f3081f705940b38ec50d8a05946278c5f17a20cac310405b8072016c1b0834f0016193407d400386be000c16f44cb8bd217bc37744c78e2a3332259c4650dd9082e3cd860509661cec2d785a31e06082a259c605117a223c45888a50416168431541df8af604842924005800a077a254c00516c5129e0028e3c893b001446e449b800a2cea24cc005165d125e00287be892300143e1448d800a1f02244c0051a71121e0028af2890700146694481800a3282239c005174911be0028b828867001455c4431800a328a216c005191d105e0028c868813001457043cf800a1232056c37901590ec60998d86858f1cc416343a98d0a001a1ccce6108cd0e3606583e08707035c0c540f1812e03c202fc64d0cde002c02f436b8f9601442d6433d8bca4a52194cbf70f562fd2181cd7f0f5635f217fc77f0f02019217ec2fd16a202a45ae42fd814a029c61042ed8ad210b2163c3b1058d0b2e1a493ac857701bc202428988be1392141c507050904de4028628826704dc09941ff800a27f20e6c38d060610ac20f911c832f3fdc074905a82fb038c83c417b800a31b20bac00518f5042e07282ec81fb225c03240bb8b02153201bc005006d00261da800881471ee43d78c128103058c1bb87770536203417e402b800a00aa03ec6f50941018e573827f194d017e0f183a901fa066c14481e3075203f424881cf00c6067410f4033820e040c5d8400982f6461c03e4005800a00240198433000a002402f803303990026019800902fa00cc02f86ae80fb1a84922828313861cfc040405f80be01f400284310067461c002803280fb3af4237805f1d7a07fc002c0bb000a01f43de87b118e501f603e80bb000a31bc3da8ca6800b001403e80bb014600240ed84a6814700141c180bb001215bc3ca8701239a19340918175032e01f424482bb0da60cf41e784810ffa11cc051884102160acc2438c5e832f01f405d8196800b01f405d8004857701f405d85ce842f0ca41b5407d842e02ec004807d1f66120c05d86fc80fb02ec004807d02fb164c7d9819480fb01f405dc21726ca398424b80bb02fa102424d8487092e4d9473080bb02fa2d9415d8c5e8177461c9b282cb26ca0c443988e6104c2125c059849b090e15cc24c87770a1a317c05d83950576049419582ff16e6105c1cc88488937126c3db8abd05762c5a24dcabb05762c5224ccbbb0576359a165c2cb15b1125e75e830126e91246144916c86d70dac796448996ca1ec45b4443380be10ca0e6c1cd00110aee2ab82ba817734445bb850d01750aee28682ba89031414142447d8696) (ReplayFast.packedGroup 6 0x5d415c807b02b10556155809102ea11c40698171066a075c28e81ef01724134824808f02aa3e620c7c0d302ea0aac3fc8805031e00140d08da1031247546018daf1ed604640d8c57f066a14743a784fb040e17d42a381b88343034c00287f9100a05d42668daf00f606c20c7c00502ea1fe44028189031e3af46d7418f980605d42b2807b0341034e3fc8843100a05d462b818f000a06240698c031c9236ba0d8c189180506860e18da0831f2d6c62b829b065619dc0c740d3831213242fe82610e6202cc06984d717b9063e75e81750ff2201407c8d9d1c9205660c48bfc81f3198c0ba40b798ca00260d08175099a315c07c860f016e2c140d88009042245c410b88590fea05d41da85030a3e147459284b9003503e60ba8009099a315c3dc80f9071e08448b881590a3e366c196802116b5056600480f90d6e063c0ba40b782ea06c40ba8009099a315c10891710d6e0ed428e84c300360cb40928159037a0a4c85f813d23c602dc27e415982ea00242668c570c1e130c196851f042245c435b83b503b60a4c0488471212903e610886d117ba0ecc0048175076a1ee41888d010e8e1d2421081590036315c5ad836901f233ea004c21102ea0ed40d084cd18ae33b45ad836f00120cb4109851f0a3a006c07c8b2519f607846c7421382ea068410993fb0805084e0048b5b06de08440ba81a1099a33b462b83b504ca2c9c34f8c8880132d6c1b781750342133462b83b500121a3c28f851d1b3203e400d41a183423202108c1a1230e32020f8c1d70035071633a86ee83431ebc0d08c7e8283050498082290d2506e63b786cd0ee506863d9800518f904fe0dc8b5b0c1e11c4048813f1ad6349c5fe8d8f005a019c1ba85610e0236740b783cb073e1fe462b8fd1100a1f540f88287038904fe5ad81a1027e062c22c87fd10fa1fe4402855d000a00b403387010e52073c0f882039b5a11fc6cb41f1839e00140f88c0108fe2fea0f8c8fb079233f20e7c3c915bd04fe30780050f06313c692847f027d06863078c4516b615742b484590ff21ff4402887d038a43c41fa838905da1a3401281a10e022fbc6b983cb0e523d9c7b58c571ada02fc08c874d039e1474101916a838b00146328607005a011438e871303de02e431c8065209e190482886bf18f906e60028189037235bc6b4847f163506e6307809108e200140e28d99000a2d6c64485590c1e313c1978189037236b41c986c91996099408ed0f1023a044a0e2c60f012211c43d98c81037315a426681b10372045462b81ef01720cb482441bb9a4a11646c741598c1e001428f81b11902056426741b78d1e34920accc650a3e06c46408b5b222200141c9815918522b8c66582fa82b3147c0d887b3190104fe594860f160904e62848105151e3a22094c48f01ae1a94973846c81f304941968370817b14cc1f24089a58e12ac40f401387da37a428b4005895215a40448005002600b2002c089000a12a430783388153138420f842b215502760a8904c811304fc00284a921c2183c094851f011e03e40c481390112027405481b715ad0276048835b0c620fa42384089895203e4870813f017204a409c860f0a3e024404e84f90ad202f40c4808f042218d43b1875d0dc602243ca82a7069a093c460824d0152065a04ec09d095104fe108867103e104e6254851f042204e207cc4a90252147c07c83dd031504e61f68de91d6e4d8a07cc18b000a12a4094851f0792438430780671f6604ec05c809101f232346238c83190a056462c4129837612a207cc02f04b601545e1812517990156090811f18b5004e3b392c6800b001400981c50122084c335865f000a0b54338867300aa004c09481c5027e0844134844501721dcc28e8de9011e0a0c3ea83bd01f2008c0f7847120a2470482940f9a3f20c8418e807901f204e2134c05504d20a2c0c5426980aa09a216ac0550426197c339867112c609a63ea818a80ab00140098569042619ac32f81290ce619c40e282110b0a0eac04880b900aa18d44b191c50b3a022427c87630ed20a9c2d886c30f2a35741a6824e80ab084c00281890ce6084402a828f0dd9093604886310685015616a82110dda084c0e286732662001433880b9002602441d585850ad219ac32f8129042216740bc808f1bd20154134830d049a061a134c34d07560db41c68268868702e4460828f21324274823879b06850b5600282130ce219cc0e28013031219ac32f81290ee61474141c01b0eda1c043b9850305aa0a0c5ad8b05050a2c921adc0b920923f14851909f084a07ba16ac08f01720244054802f20923f1404281ee815302a46238479188902a61978c6508f2319a002c2130cd6197c09486730ce2071409f8211032a048c20480a901720244002905320a21e6c21842138426438427b41f183e21b92109c21104261b92141caab15ba0a0c5694213842611bc10886370c6a019416a828f032a0d8c2b493630c961d8c29e859c85ab18dc31a821300ca11bc10893971faa0a2c1de83350a6a1d8c3ab843906b6192a109c71305aa14cc3c841f18c6a18dc10881f11c221c4c1a6821288df1bac108c21109510016002848908dd141610791e2842315a496382110dba1d8c9b142118a3e438430785690d6e14a40f89363005a1e5404886df06924cc4295850508e207bc05c808f1f32))))) (q (q (q (ReplayFast.packedGroup 6 0x2b461540a582de12a40c481d701023ecc146828b01662d9c5e98c3d072a040c1ba829b05b230ac293847281030294118816703ba05bc25481d702c63ecc05980c1048602045ab416782de12a40eb816302ce05bc7d980b30af60a2c61783c716a5059e254818905162efa0b1c4a903120a2c0b18bbf046212a4266816302ce158ca0587fd10fa05bc7d981d701660a2c14182b90cc634220b3c16f1f6612a40eb80b305160a0c5bc416389520cd41d0823106ee1ddc0b78fb303ae02cc145826b03ba02940b1839b01820fec0b38807101608f434587111066067c37281910eae22fc047808510e10296254823102de3ecc0eb80b303122d0c2b180a51f061ff443e82b90cc62f2a118c16f1f6612a40eb80b303120a341458231099a2d441308bbd0ac60b62130cbd7086632ca118c16f1f6612a40eb80b303120a34145823119562f5c2bd8260846305bc7d984a903ae02cc0c4828d04622ef2130c3c716a108c62bd839b0242079c5a8416f801208c40b7841684630a2c61a416f9d7a3234002828d03122d7464582610ac60acc11880a511f6201c3f7816f0cc6333a159c2d30ff2201447d8bc8850701ec40387ef051a0a2c61e8b5310ea305a134c28d05163b2a08bcea3022e0b8a129c7750ee6094c3764089832e401201fc337051a0f6c1a98ded070200dc01f851f0b36148c025808904d21bb4141871708760a4e047802285070cdc1c080370a3e148c28e82e30eda023c0c1861904ef101401142698ec61d7431a82e31d9a067408bced7173902261a982cb0dde01243b182e2809719d49b5403f806e05c419b828d07b60d4c1aa84530702023c04482cb0cc6148c01f804a8113023c33a826901121c9c08b804b043902263ba876f0dba0f54044426985c6035438b82690275012e025804901a909a61ea88d9033906e634c81b884cb186c973426186fa0dec5a842538de6094a12fcc6f15ae09dc618425b86aa0d2424c400988f2002212cc4850011093e20f8008849b1074004424988520022122c50f001108a62838008844b104c00442238822002210bc40f0011084e20680088423101c004420787ee0022101c42b001107ee213800883df0ccc160411186620442043c64d010d059e137816681030e5c04041eb8efa14820f0c34b05990186030851283b71b7419e41cd9f1e116a001c3510005070e1c38036837b183c01b41bb8ab20bca0b5c32d02d506e617f8450836f0cbc1968c40836317346e341a1861209840c54197883600220bece6b1515054e28a8008828f4bd41e9831d0696088a099c7410abd0216042800881ab03540a3410b821605f47fb40ed81da065a075c71901d603b60768e5081d703b407581531ccd03ae0758f9881ab04cc06a418f8966008a0bbc289080905d67e180e51f510566610814b84f2319a0a3c0d50c92051c0a58fc482ab188c30b802281f303e4004414d839a002203ec463051212dc03e413f88ee0022099c145029a05247e5412f913200c2095c033171102a600480a922be18b2065c61108d9017e0f1866f00be032c12f410d84de28f207cd4092002104c87e40d3862a002205bc4cb07e5008e011800880b30f640044043896a19ea004c009016d00fe33a903e801305d40c48009007e016402181230b75010e02c812300b200fc0048b5b08e2010c05681bb03b6331c22c8cb480b300fc004817516b6016425e8d2d0a3e034c5e781b681a700fc582405980122d6c1f181750f9215846ca84590cb6366a01fc03f0c1e05d201fc05900122d6c63f82d3013e00fc2cf8b25179e21d46c78cc70f56366426a828d0cea0b2a01fc059066e05d45ad800918fe0b4c04f85e301fe0dfc2cf8d9d164a160c26483a723a21d145e7887507b6363c663803f0b4e1a0c112845480b30dfc0ba80d3053a0cc442f824b00b22ca407c8d950e4e147c3b787751d9a0b843a6874307fa09141f340f980122d6c086804280b3034c004805916b5034e0ba80f916b6002406980ff0bc6217c0ba812b0a322ca4021868f1b2904ae0ba856506fe1c9c19b851f0eea1dbc309875505421be4170868f05b9034e069817481f30cdc12440d38aca1c9c19b812b0a3e361c04784ee801305d400480f903122f840ba860f01a503e60ba80d30ad23bdc0ba80d300ce00243fc88051a5e01ec1e48d2881a705d43fc880501a603e409940d381a602cc0978175001206245f0412f84c205d43ff882d031208d4601812f03ae01745fd8bdd158e11045ec828d0589034e0ba80090ff22014059851d04c2034c62b8e49072e047c5958d2f02ee0304681868f00ba080a069c1750a3a0cd43a787730ede179c069824b03f603d430b8d5d051618e2069c74f04c205d400487f9100a34bc7b5811903d606c2004c7f9100a05d400480d3027e02cc07cc25900f603e209fc175026706245e340f998ae133464040d380121ff443e87f9100a05d45ad802d0312048c38080d317fe10645fe40d382ea019c640807b18f100260048c5702ea034c5ad87fd108209841598701005a03e40c4812f980230143d58c0281f31fe44028e49190100260ba80d30a3a1a3c28e83350e9e1dcc3b785e707420aac40c851d0e9e1dcc3b785e7063a04bc1ae80090aca04ca004c009027e1cba069c0f902aa034c0ba84cd1902063c3c180b3031e1ff443e87f9100a) (ReplayFast.packedGroup 6 0x1ac0158c6918e202bc0f18113040202c633c82da815f00140d8402b80d609e401580af000a30aa057c02b1cb600da015c27f005601ac0d8818d22223292015c06b006e09ac0ff842d02f612040f1827f084600aa035c03700021e0c035817b04fe00ac8a2924280d7198c00084cd032231a2025c05f004d00de01b849d118207748708273187a00042c28bb70f5e30fa01bc49d006e006c28e804b000200dc00d8533284d012e963849c806f12742c280370a1218cc0f64037893a00044608b590b0a07741d5826b176e31cc01b81870096319c33a936d038a1da478f875d028d012e2bc849d118207748708c710eee2f3c0dd866303d900de24e81dd010a23045ac90e118e20df408c80370096319c30087f28097127400088c116b207748708c7106fa04e40ab81ed020601ac62140379182077433a8001023204c4096813903da02c40f983e1012e02ba000c26b011e030401b80a1010a00040a5804b033e37dc076941f2002065c1268211200a401c801859b051212ba0cfc009067206f401b80850182319c0cf81e916ba054c187419f8296067c0c6414b8296012e0ff84f503c609ac0254193899603720a5c565011e000401b808504d60284060851f02960ce40769005012e091495383b10035052e0478001006e0304135872702963b54076414b8e4e0aac28f84a3006e31740a585b50035052e01b8085011e091412c8009029640ac7f385e1034e205c3e888b911421c3c2d486f10c5640b43af902482b71ebc646403784d600dc27a81ff03c6012e6fa8192806f090c047826b000200dc23281d70b2d00de01b86bb04cd00de0eb801b04d6023c02588c1000200dc0ad80c1035603b4956818f0dba122a0d5c08f000209ac326800b1182030419c82a10e2e06ac376825704ba27141b481b918d2315416b8b58837309e40cf82ef05ae306a0d5c7690ebe02f437f415b84d6012c39188c08097159c135867502b608840e2818b0b0a099c940804a82b709ac95981c50c22023c00081d70592006c0ad81b91dce06aa0dcc1d700360914042808f0002030440d81b7024a31520dbcfd70ed23f720adc245010a1a2c06082731dce06ac617812502b61fc440288d51efa08ac61f81a9178906ae12e81b8818306ac08584a7064e06dc28f851d0182090a01bc1d3075e00da0e3c6ff00c903062b3826b0b0210bc11b85f7038e230406086a5261a32b477f858c838f0e1433a8524836f06ac35e84a683570024235410b836e31541958c42806f063c37684cb03350006072808500023eec121826b0be21bbc956824d1f6900061358001021602146ee8243094e001400483b718e2319c2c08f370816159c14a8693018a21c2000c085048609ac2f8800106721da431b80371e0e065c7da804d0d1e0fc2000c0851f760984961825f0c06090c35b826b0be20ce415586ef09a63eb423085d91142227c3e8885d0356069c000826f038d09860428fbb04463eda12fc0e51f5d090e0ee81b103c6062c1358df4847b40641089022846308448104205836217f446040998b02026498b93388133160491f80992409058e964816283db31a41398c3683bb198412f41b1836209f413f8c1c83630b3c637419f800a09e41398c23186e324c6fd81918f5e32520c6cc6904fe32420b7c249032e3fe20b1d2e50641058601882f9253d04468198225226904365f687ab17d503fe041930081df03bc18187b3036103be6e585cd1b0102b628f90fa81030204204828d051603bc2b38189015a1b7c0eb8140815b10242c0918b0cc602b2077c0811d7a0a34145826b01de1b8c2048607159e2b9c5688aab15b62b940ee8779073a05841bc80ab0ac219644678205097e1c0415a829915a60dfc19b829081df0a34040840901723af4145826b159e2b9c5688aab15b607743bc839d02c20de4055856101de181c5728659119e419c10284bf056a03fc101829915a63e9c1bf83371ea903be0408adb15560a34567828b15a20774135864d031903a62218fa4817f062420440a5811e0532040c0bf010a12a4040816f0ace15fc2ce808f0b6a10bc0b18ddf0149030e2be852e810305bc7d980b3021a09ac3e6880b0fda020404f808501dd02060b784a9031204347d980b30242044409d83c30f9a201c3f7868f010240f4074808f1f550206040816f0952159c7d9828d018504460b78fb3016604343e688070fde0204146828b03da067c79d81110321067e0f6816f1f6602cc08687cd10121fd440387ef024202042548567051a0f0c347819f0187058c8cb80c30321067e281903d01d2055c7d580ff09d2067a0f6c16f1f6602cc08687cd100e1fbc04084a903120a34145820f02ce22fc8f1914703da08c434741ed8a9207b41898190846305bc25480811f660a34060918101e6067e243819196aa306443a8c5082cf083c79d85c4821b043405fc0bf02de12a41468581231646fc36f867d1e76075c98b410d810205bc25481890ace3ecc146828b1d7a4b1c1e1810d04d2058c8cb80c3178104360868bbc82c705bc2548189051a0a2c056410d8b02462c3458bbf17a62d0c5ea839d0219030631d935309a64602056cecb079902966ee8f9681030a2c0b78fb30952062404080a503ae02cc5e980ad050633c42668d14815b0a340b78fb3095202040eb80b316e2201c3f78b670206)) (q (ReplayFast.packedGroup 6 0x2fb208ec08508f5028e051811c80f7063403d80668267179420a41238eba09da08fd199095101b631d91f900da008c9e1800d236d01b603684fe821b21dc1e740f58bde0532073d15f001a4cfa06ad03b0a01030e1088fda812b04940868092810f124c28486ac80f704fc0c68ae280ef40ac0fd903280d7092410b81972019017e0dc806b15aa017c31883350812133404a8ae300ce15840c48077005a1c040438adf018601ec59c8251161101ee284807b050a2c3a061cbcb07822b0a043c40900ce0254571805f066a18c40c483c900ef1024266856102d6021c091807715be1eac2bf851d0e9e2c343b787731f62179c39787f9026e04ca043cb390f562cda03bc07b0245017e04a8ae30812019c1bf8189066e06f406184cd034a07bc02f8adf02d6035459b807b1681017e204837f053a0e840de83370a3a1d3c02f81c102fa03d430b8077236e09542258087075103561d0837f0f56194c1be826b053a158459c859f1006234c3c6870122560b840d1862f041a199457c40c3837a10240c4809515c601ac5898b17158a167c3fc87ab11022c6426481a10e622b7c262857b047d0256035840900ce001404081b9012a062419b803f07b6092c56280b902ae39c41c58b13162e077c0a9805915be147483040958372001403580670c6202545898b01162e054c02c8709096221fc40183e2812b06e420480810c6202441d0833502e206941a5809501861bbc05c91c500ce00740a98adc8187147415480bf0ddd02560dc8409010218c40d2834b02e202e419a83a1012200140358de9057e025428e80bf0eda18f414940bf8eba023c18f831d00ee02a204ac081034a05c419a87750ede023c962874f0c7a035456f80a92326091402b8071012901ae204866300d6030c05f819f000a2f2c59c8b37072e047c724857d1fa6201c31887ef007e039a0cfc19f0373198c204419f95c602fc061806b00ce15845e58b390f562cdc72481bd100e1c1458440c3881206240614123961e0cfc5a040c380d6030c0de8123007e2b8c57387ab15c905ae56687ab1595048e175819f1581030e03580c30246128c04886890812019c002802d15c6128c009815300b242b485486bf0ec642aa091c4a30812048c2b49397005a19042f687130876019430880130525048e03580c38186019c2b081230795030e5618b0d01862c3a091c70915c901ae035840903122b02035c1a115be0e5c03580670ac23f44569406b80ce0e9c1ed8081027e2b8a033c40902d62b240918b1d156a01ac59a858300ce2ccc26681a116222b7c1cb81df0c662cb2035c16b159215f41cf806b160e048c58e8ab506fe0cdc0de8b330f562b8c04083db034a0d4c588811f0a5e3f4c7a78b2c824701ac5838123166a06ec571806b160e06f40dc4123837a070a035c06b166607140918b2d0812019c59a816b15922ad403d81ce838b01ac599800515c62c740e287b3166907160b58ac9163a01ac59981c5081213340d08b1115be074c15782c715fd01ae0b58ac9081201ac59a84cd03422c4456f857b078e2ad2035c16b15920e7c2be806b03ae2b7a035c16b159215f41cf84090afe14742ce8ab5078e079c0358b1083af04840f38ab4838b2c7419781c483871ebc599416b8812062458e816b166a070c59987b3000a2b8a0e1c51b02d710241d9830115c605ac5778347037105ae1808ae3076605ac58381c30371074e19684091efa201442a826d15de43845718275046607160de8b0683773af418341b98f722cca0b5cab504f610240b584cd162106c656d805915b906ae18b8252834f050c82b419f95aa2b3c5558adb048e2b9a0abc3a5156102ae56780ab155501ee284855d020a124c2bc812100f6201c404887b0fea1f4c25681570426137a0cecadf0276024431884c5212506563be85910a9906466268ad6831b09640048c8882c318340b0417b82f60844112901282f7445c127901e80432e9c0108db482df080c08991c5227505664578e9482973f341118fc8828f051c127824d200d051e8008203220104e612790ce825b04b48134095812a081c1128fb91fe240a48eb8fa2812b418c84090ed012a44c209ac76905a104b6112912e8147028c27883de823b0ca45fc40ff8ace03fc33e85ad037e0034202848a8233093c8174113849e092488f4103a012093c88140fd81fa4464112901681fb093c11840ed975e040c074cd3b020a2e1a060c173001218c2058c0e9205d02be2999427031501ae08c85310a66147489c406382de43d41278ffc80bf1d3c1e9404b8e7248fa01bc19d01f900ae0ca802b006e000413580630182078c5ac8105016231c42cf87fd108221f402f804b070a310c15c801b026a01aa025c1e30756059415883670096119a02fc37d03c60eac14c834b053a0a9462180af0e12017c0ec40b18ad2044c1c480b103c21e62058c0b10225030603181b10182001463840c180c630745ac81b1006e00040608c430c4e098c09440c1805613043fe887d032a452415c81f102b1018e0ca827900c608140d88c2d000a1ebc615406384fe00dc0b2800104d6078c060829d07d64574089804b194a1ebc03140c1832a00dc13f802b0002396c5b28c4f065e02bc08e8ca4815f1e0c1cc406b8a3a4af41d5919b091e1f3c098840480970eac1a8877f009500ae01b800104d6) (ReplayFast.packedGroup 6 0x2aaa095c00d250208040f181691e761a9c06240cb8ec600b43ae816b011e02fc0c481c10386032c0959281238a003402681390be2059c8db8321021a06720b3c3a3078a0d3423e8efa8273013400781d9085e11a435386a5245904ae04880b3047a03e407e810d010a045c0178fc0822f13740a28fc881971d8c0c481c306fe0f6c1788353074617ac17182911d9a00fc0878639003e032a083c2df04b218c205fc1c1017e062428240bf8382070c0c4820f02761e9c1d080f30272008c3b1822f020e01ec0c480f3038204ec1d081c3041e1e9c04081a5069610dc011802f017d041e0c480f30382041c35388bf02b649340f7410d95ba2b943848ad2820f07040b3811e81e7070410781c3250200ea019c03309e604aa076cae300be019c3298abc81d303a4155810701d9037e7668116812b048404a40278702009c1b0821f03860fe2013c027017502ae0a580ab0286053c11290c4815b13741118fde8157052c055814500973f7c1118fda807707040ad92fb038603cc0b78265029600ec042860a8077056c97d804b0086070c0ca80f302de09940a583f90d9e00ec80e8fe50ba602b4058d01d0c5622843e891dd007a02ac3b39020815b407430185ff1fde0c64129403b82b64bec025804302de099436781c3032a03cc0a583f904463fa401d85dd015a02ac15b81c50e0645547d280b1002207f439c81ad1f76205406f810c838b010c110822702221e1462840ad82b64bec0e183f91fd2012c021819501e605bc132814b0ece0ccc11381110f0a0af4074404b82b6070c0b7826502d637a405680110095052e0a581c5044a42c2038d41f04a206ec0f78071009a11241f988130b6e0ba20b7c1c302b605bc0fd81f107dd088619982e483f7056c0e1816f00221ce423641c58406052a0b7c16f25cd06560ad81c3032a070409e81c4832f111c6f4419582b607040e1927b02d601341f985b709ce507c224870304a20fe409d8165032a0624226824106be0d440cb876c838b08041f741b1a5ce09940b7c0e10b66078c1f980110e71056e8e4802309da09940b7815b02fe078a0adc02309da0994968816f116a01ec0e180050dda02cc040815a832f19b419c415b832e0024633815b1915065e56e8ad70362021c555416f804613b40b78445027505ee0bd8e0f049a37fa0bdc203049e3d020b7c02309da04ec16182a3086e0e840c54139858604ec1518436825b02ec03d4119847e080c09c40c381863f62081c0810dd903ee1a880ba8157400c111900680cb01945698aab00ce02ac1564065810a0bf47cf40618a9a17dc1a782e6800f05ec003806480870194030817b000f001c8e29281009a0762003c00700c209240e1812c800f03ec030817b00ca407c10b812d1c26001c081804d2502010c0b5844c8207076407dc06102f6019480f8217025a070c8e2406580c2019480f8223205d019610182252265018607d8061049a046201bc6e100ca00dc14740fb80c203ec0818197031a409a081c24f00c103ee081915f03ce49340b780fb0386060a0b7c76903cd040e0e081e680c3001c0fd810300c20774089c169085e06ec0b8851109ca095a030c1fb00c2040e7bb8f450bd21052030c06104ba044c0fd9123249a43440a48769020501860dd825d03f6001c03081c5044209240b7818d09c9071600380e101ce06e42a68249096a44ea030d19f04ba07ec22f845d038a4b9407080e7049244ec25d926521ce420c8a090ef228642d403088990079071629a825d03f60ffc0f38f91038a49948e290b50286436a12ec1fb202640bc2f4825d07da0fc40dc800d22be073c0e2819e84bb17a4709800703b202ec02683f3096a07720fdc203202609740fd902684bb0704709800704ba4b947fa8e13000e467c93280e11fd63f3c0dc84bb096a06ec23190390a9a3ef401e845d1022120c81b425d84ae12d405d425783b202ec02683f30b6e16cc2a884a084230844111824d214d0846858821121550956047825384a6088c101902284a744dc0478225206908f611e824f044a446a128c1b902e2507a125d2870ebe084a0e3c7630c6e071a123c4cb07e1090e85582031f8d08fe7ec824d1fbd08de819824d202d05de03a81768467350c0f3419ba5fe07ba035c06b0336403c108901a83370894127911280cb01940cd837284631ebc63040898462093c0444231a002092487f416982d212a2056c0ad0951026604c84a882830504254422ba1d212a205ec0bd0951088628684a88427172c25440bb817612a2009c0130951083631984a8840f1ae4254420586d612a2012c025095108062d684a883ff1b6425441f3898612a20f8c48b095107be8df84a883db16d425441e98cc612a20f3d2c7095100b601684a883c71a4c25441e1903e12a20efd36d0951077634784a883b319f425441d7a1e212a20e9d0e10951073e2bf84a8838b146425441c38a3e12a20e0c51d095106ee2c084a88373159425441a38b0a12a20c4c1890951067e2ce84a8831b166c254417d8ad212a20b8c567095105ae2cc84a8823712a430e85670236115c03241578952122c349851d095d054e0a9824f049a40d20a9d1290406406209fc4a925fe010499d919881ff12a42c082670ace1b749b58e8f0cf9020e254842f0ace160407f81411e76020c0df8d34826f04841b28beb0f5e))) (q (q (ReplayFast.packedGroup 6 0xa66e380e125ca00a409081251822359c0b283ab064a0d7c12b402981c2379c6f28256804f05a403d400b83fe020a001c003008e009c0e0802902d201a40058297018a07fc0c5400b8052000c02381690bca0704034861105fe190407f864d023e1d743b180270d56072410a85a700160a9c0c580bb019a0d140ff815e80d310bc0dd833b03e100a60018047004e07040e180290046051c01d8119028a05ec0a4811b1dce019605d818301ee359202ac06f262e04fc0f14029800600a4037806903dd00a695d8047023e000e0c6807b005201cc0e0800325ca00140328301010e0c84047807300aa009c0e0801b024a011c0e18503028e0514060823118c5021e03980550006011c0e081c30646187c0918087028d0196002802900e601540e08003008e009c0e180650646187c0a38405010f05240a28183023501660e18bcb000a070402c809317e101969728321248a006c0928137003500a603980550382000c97280270eba12bc30a8321037600a419d9173086a01ec0e3835326f606d400484c5003500a600181c122be00640dd80290386117404383570a9a128403d834906a6000c0e0915f001a4b94039875d06424cbc3b1802703861b840c180df002e042c12d8064810f070400192e500e61d7419084af00aa009c9bd801b024204945e1405b80b603ba014c07300aa070400192e5008e009c1af877d0ef60d6429f831b00524c5c232861b00de061c17f817b0c6e02540774029800601cc0e092e50052152429f804703860cec3b6817b1ec601d420285b3274606ba039c003249a00ea02ac0870382000c972875d06424cbc03980270a06093c02a81b6810f011c08c8003038201bc98b8163259201cc9728087049a4322043c8cd0386093485e90df21ba0bd43cd8d5f00b2356a039c1c100064b9402390c3217601cc8678119259201bc86a931705ea434c360820a80e707040e1932f22be3f640a781832115000e023800300e6023c06140738156009c0e08073014602fc00d875d008e070c090812501522f2c0368087169a2d1c1d687af169d02fe05180ab0eba000c02381c3017e02a406588370121028e01381c10036028c065c027008e023c02a80f88147048403980ab0eba1d8c0018047038611f411580cb106e024404780a2819707040e18bcb00b2024a054c0a909ba43f40a290a68153441c0a290ae8147032c11e4073804e070400d8047000602ac05180a90eba009c0e081c300e6001403d40a9808e051404780f880e704940d18503018220dc1d583210122061c039808f0151030634d8d4f1a9a35445c584930ab21952051c0ab0eba1d8c00180270386140c05f812106ca2f2c5a4847d020a08ac0518bf6817f009c0e0801a8157011c14940a382422f2c5a48bf10926156c2cf805900a5024e0da8c09075a1ebc605406d838606f4048402f8bca131c31c81d70089000e023802f00461d8c3ae81c1000604ec036861100f61a9434b88bf24fa0e42036c1c1008e000c09d802f00461d8c3ae816b00f618d48a584690a860e42017c1c10a0a000e04781c10302011c0e180230eba000c3d38183012204f41e9815503aa04a403d4003808e008c3b180f9004e00bc09a8003087a1d740e0807b0c6a015427183d3025201b202ac46b00120642017c04701f2009c0e081c3005e02a4098810a808f070c02a8047060a471473887cb0182052a03ec2250406435a023c05500fa011c0cd407d812601f405180550386024405540a380aa028c079407d80aa024c03e803b015501f603e81c300a2482c76b829f01f6148a049c1c325020134049834503fe055c06281d8814705fc0f74093804e062a02dc1210145015603e80550386016c02a81c1038603840b8915f080a4c5c2df85b303c609c48f58463035e1db203ec0271dcd016e006927525021db202ac1c103860384972802725a213ac00690fb00523b9c12b402986be0d6464f40278382070c05f818900b6009c09583f901c20154014802d0eda0b9408b84eb005e21a400690fb012639fc12b402981c205c493a91550be64c5c00881af03c601f4014800e8257009c04780bf025a046202ac1c307f20152013c05b004e02040e081c30eba12bc8af830b025601ea096c08f0386024c01681bd0ec6051c0a281490122046e7e3824d1f99024e01380810312070405981170126096426241178382016c9728027010202fc0e183a106420c6c252835f05464d24096405b804e020404780bf031207040e1805b00461d8c3ae802d061608f405980cb0186125404a40c38186089412790cc819703e408b80cb029e030a08bc149022d016e0138081011e02fc0c481c103860fe402d87630eba4a048e292cf0bd204d4016830b009a02cc08380cb012a0e84361832102364ac40b5918a819742341128fc080b7070c1fc808f017e02ac02ad33d0122482c1bf8e38804f023c05f81c30196009c055802301224cf41fc82f0804f032c0c6816b0382070c02a80e1004e1db499e927522aa17cc02d9317002206bc03e918a804f03842758019001a4d2487d80270281015604780cb03824b940c680bf0312070c08c81470292051402a87590c3e00b420280b3030604846f18de1158205dc0ba4055828e0464190815300aa0bdc5e140cb811e07040e1875d0616032c257915f0256005c2f8805f80be) (ReplayFast.packedGroup 6 0x2c04080670142023c0dd81ed0802008423286eb026617940008189004600ac3438645001e4e9402e824b012203aa007c1890002007c007810f01d60cd419b83bb077e206c0d9402b831202041c0858f23b200fc00780d50439008e05c858f1d2500860f6801d0c2a002c0338085011e02042f880b9009205d40e88172803b002c04081bb003a0834154401d803a023c03580230dba1d8c0218eaf01f9007600082328023005c2f8400b8002019c042807b0022006c0e781ed0342067c057800b0062073400e83d7060a01046f48109055209743ba807704d61e1419380211af1007600080a50017000403d80110036073c0cf80af031607b48e2802b011e11ac031808900160ce43af87650b85004600084d1011e07a402391c5008a004400e4047829a038406940458002023c0354041800200f604780d28077062409d403786aa0792015c02b00cd00d60428ac08067062c19c817f089d00a60a8802880631a940818383093d00a604e81a71f45009e56a8ad301162b9a005c6e30c6e18d401b853d0015007600d84af03d2077401381e10dc21b742f88067003a08a456e402783ba079c0dc80e080331bb426593170c360bfc00680bb07e1004e0098249042e3e82009d063044a3e8a008c017080a457c2d980dd029a03c40208098801718d401b8535033d001e000820680070774000c0030ece1d843b483270382000435b8005000e002c972808f02a6004401386ed04d602cc1018029046e004c1268dfd1bf240542ff815b00320462013c0030ed21d9c00381c10002002c047801100521d840a992e50d6e099408c802704060042014c5d5040608da013c0130bfe18ac8fd8030802709347f64011800e000c3b087690382002c047815325ca1d9c008901121d6449c30686f100261194132907f0232038c01390f7249e04840b040278382002c97280030ed2001c00890eb0ec2000404781530026099408c82f92022119483f80e30ece449c00281c30dbe010c3c28b1706660432009c0030ed2001c0088001011e40443b08153248a44943cd808515cd004600380030ec21da40e080010016023c0a992e5000a1adc3b38327002209ac0598013262e10142fd805b0232093c11b8ff31c1a382481885df00331e6c0cc86f109b6136417c873b117622f406788b111b618fc348848d092e08e43c487870fae0ee2009c001000a070400880b3000e000c3b4800b011e01e408c824f02421d840a992e51fe60be403a8fbb001a0064093808102d6491400986df03c640c402c879b04764d0c0688cf28027000c3b480010016023c3b38007049e08dc0bd8119000a010c0898785087e01649a18d588023001c00187610ed20704000800b011e054c97287670dda063c98b826500ae046412782371fe63ffc7dd86f10c1a0be411680e50396208441187e9111e031c090873c8017000c3b48293000f000c3b081c30ed20004047800704a60fe435b8767064e140c0058011044617fc8108fe50de217541e880b11142228c0a5815d116e236c02887f5016e43ec42c826b00861e14385849709221e7423a40118002001c001800b0ed2023c3b08253000a070480e803b0021002e0018769011e1d9c10181110006070c3b4808f000a0214005814b00a243ec06480428017000c3b48143007600a2003c1c300061da4000808f000a1d9c3b081c10362001c0708013040605ac01381590015009e5288eb480274b9400981bb01c205c41fc800b0a8e152c01a8de11c3201843c280e88027386c6f38def1bc60d0470f812f0079004605680b2801705c412b810121f6065c008800d0935001e0e081c323d616cc0c184048003000c3b38769038600043bd817d02f200b40de81f3044e01b41a780070026002c0c282df0f6600ca005d0fb001a00442f791ef032e052c0b5849b0201001e0018767000201b411381d7037a1da40e081c3000e002c083821080170aec02a8044800f001c083811a800f01fc1278107048500060018053022a062408e80470382001c00081c3009643ec03480030ed2014c03d817b022a06240b2818d02d6465c21780650016086c10c80271f99011e0e080070002070c02590fb00d2000c3b4805300f605ec08a818902ca06340b5824d232e10bc032800b043608641218027808e009a034c2bb00aa1c52029c0070002070c02590fb00a6062a02dc0030ed200ea029c0030ec21da40e083350616056c059808f012a0462025c1c125ca070c008800d1aca101498b81bb0b6616f40df871503c607240b89197085e08141fc91ef0096062c0fb800e809705c40e181650312118c1a881eb008e02140138de28003001c04780030ed2008c0e190fb00a2052c8d2819707f21d8412a8767038205ac025816503120454013847b01de08846ea85f7008e0214000803b06a202b44358ffa8097000c3b4802300a2052c0e183f90ece1d840e0820f0052012c19b833506160254104404b804e016c6ea91ae805301f4025402785be03a43dc8184800f023c01380070d9e01ec0ec80270382000c3b480b315c602140e1876104aa1d9c01440478382070c2fb866c8053027c01183d70a06011c6e180291775011e00380231e8e1e1403880ad204100a6249810502da15740294027811e070400187670ec2070c02186cf004e03840fa81b100523d1c3c28e1904ad)) (q (ReplayFast.packedGroup 4 0x401f82c9000606ac01b850a801b001c000818b03c2004411980750055001e0dd80150316001404781bb017200040f385370a7206e4003800d03c208cc03a80d9013601d4040915f001e006a006c005011e017c05c80810be2002c23280a70025001e04086ed0dde48a436e80f480070004001803d037600540008003011e053400381e901c1001e04781cf000600040ee814d000e067c106800d234a094408487cb0086036c22180288007000c00bc00103ba01ea001c0010006001400481dd0015000e04787650ebe0c9c0008003002e006400e8337066a0c2c0c4803b048a13147ee8027006900760028637231a06a40c54019803a1d7c00c401d811e1d9400081dd0039000e00d8002803b00b401780ed0085006e0e7800103be017a001c1cf0ebe00040018637033e084c0c5853502fe00cc412823503f1000e0d0876508f6089c001802e803306ec0c58007062211ea00bc01b005a02ca00ac00103bd004604b800301e202d4026801f0006062474980b9050e06240dd80b9002e3a4c0118381011a00948ec80150d4e179414081db0cfe07dc8a5804f2585003603d800b8016020400e8011048e0aa40c9800d03da070c01c80e7017a0062008c08f0022007e000814c8023002c0478067003a020430a801f080a12bc008401f803a) (q (ReplayFast.packedGroup 2 0x400286a50376001c0c58003002a08340f08233011e02042c7810300ba024405c84af01d6006a003c0050d4a035c0f04005800e0c04002800703460834006800903a64632004c00d1182023c14780070346000400a82a900c50016002800703460054004800a801b0624003c007001a1a840c583810102) (ReplayFast.packedGroup 0 0x2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32050 : (runProg 6 (evenMask 217) (s32050,get4 s32050 0) p32050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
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
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [12] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h40 h64 h72 h76 h78 h80 h84 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z6829,(R u1 Z3 1)⟩,⟨Z1117,Z4463,Z1117,Z1117⟩,⟨(R u103 Z1809 103),(R Z5273 u100 100),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),Z5994,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z146 12),Z3716,Z7138,(R u12 Z146 12)⟩,⟨(R Z1224 u20 20),Z4679,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2047 40),(R (R (R Z5381 u20 20) u84 84) u100 100),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2782,Z6182,Z2782,Z2782⟩⟩,⟨⟨Z466,(R Z4022 u72 72),Z7691,Z466⟩,⟨Z1384,(R Z4826 u72 72),Z1384,Z1384⟩,⟨Z2241,(R Z5549 u100 100),Z2241,Z2241⟩,⟨Z2946,Z6452,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4253 u20 20) u84 84),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1528 93),(R Z5121 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5742,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6676,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,Z6853,(R u65 Z29 65)⟩,⟨Z1144,Z4519,Z1144,Z1144⟩,⟨Z1832,(R (R Z5318 u20 20) u84 84),Z1832,Z1832⟩,⟨(R u113 Z2616 113),Z6030,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z255,Z3794,Z7241,Z255⟩,⟨(R u93 Z1287 93),Z4719,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,(R (R Z5410 u20 20) u84 84),Z2133,Z2133⟩,⟨(R u103 Z2821 103),Z6238,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4127 u20 20) u78 78) u84 84),Z7751,(R u12 Z519 12)⟩,⟨Z1410,(R Z4858 u72 72),Z1410,Z1410⟩,⟨(R (R Z2290 u76 76) u100 100),Z5604,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u124 Z2985 124),Z6488,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4308 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5158 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),(R Z5777 u100 100),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3258 u128 128),Z6722,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,Z6894,(R u65 Z62 65)⟩,⟨Z1172,(R Z4556 u100 100),Z1172,Z1172⟩,⟨(R u40 Z1937 40),(R (R Z5340 u20 20) u84 84),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2708 113),Z6074,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z308,Z3855,Z7340,Z308⟩,⟨Z1329,(R (R (R Z4768 u20 20) u72 72) u84 84),Z1329,Z1329⟩,⟨Z2180,Z5455,Z2180,Z2180⟩,⟨(R u40 Z2846 40),Z6288,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z564,(R Z4170 u78 78),Z7833,Z564⟩,⟨(R u29 Z1473 29),(R Z4903 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z5642,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3028 124),Z6548,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z954,Z4350,Z954,Z954⟩,⟨(R u80 Z1646 80),(R (R Z5195 u20 20) u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2513 113),Z5846,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 (R Z3289 u60 60) 64),Z6748,(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z6994,(R u1 Z100 1)⟩,⟨Z1196,Z4599,Z1196,Z1196⟩,⟨(R u103 Z2020 103),(R (R Z5361 u20 20) u84 84),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2763,Z6122,Z2763,Z2763⟩⟩,⟨⟨Z359,(R (R Z3980 u72 72) u78 78),Z7390,Z359⟩,⟨Z1355,(R (R (R Z4794 u20 20) u72 72) u84 84),Z1355,Z1355⟩,⟨Z2212,Z5512,Z2212,Z2212⟩,⟨Z2873,Z6412,Z2873,Z2873⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4211,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R (R (R Z5082 u20 20) u78 78) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z5694,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3088 124),Z6592,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u29 Z1057 29),Z4399,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1735,(R Z5237 u100 100),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z5962,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,Z6774,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3463,Z6834,(R u1 Z11 1)⟩,⟨Z1122,(R Z4474 u100 100),Z1122,Z1122⟩,⟨Z1820,Z5283,Z1820,Z1820⟩,⟨(R u49 Z2588 49),Z6005,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3724,Z7177,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1231,Z4691,Z1231,Z1231⟩,⟨(R u40 (R Z2051 u39 39) 40),(R (R Z5386 u20 20) u84 84),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨Z2786,Z6190,Z2786,Z2786⟩⟩,⟨⟨Z478,(R Z4030 u72 72),Z7700,Z478⟩,⟨Z1391,(R Z4831 u72 72),Z1391,Z1391⟩,⟨(R u12 Z2246 12),Z5571,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2965,Z6460,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4270 u20 20) u84 84),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1535 93),(R Z5126 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),Z5748,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3171 64),Z6682,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,Z6865,(R u65 Z34 65)⟩,⟨Z1148,Z4534,Z1148,Z1148⟩,⟨(R u40 Z1836 40),(R (R Z5323 u20 20) u84 84),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2649 u60 60),Z6038,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z263,Z3800,Z7250,Z263⟩,⟨Z1304,Z4732,Z1304,Z1304⟩,⟨Z2156,(R (R Z5417 u20 20) u84 84),Z2156,Z2156⟩,⟨Z2828,Z6248,Z2828,Z2828⟩⟩,⟨⟨Z528,(R Z4135 u78 78),Z7757,Z528⟩,⟨Z1414,(R (R Z4866 u72 72) u100 100),Z1414,Z1414⟩,⟨(R u45 Z2304 45),(R Z5611 u100 100),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2989,Z6510,Z2989,Z2989⟩⟩,⟨⟨(R Z906 u20 20),Z4314,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1590 93),(R Z5172 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),(R Z5782 u100 100),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3263,Z6731,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,Z6906,(R u65 Z66 65)⟩,⟨Z1178,(R Z4567 u100 100),Z1178,Z1178⟩,⟨Z1957,(R (R Z5345 u20 20) u84 84),Z1957,Z1957⟩,⟨(R u113 Z2720 113),Z6082,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3868,Z7347,(R Z325 u39 39)⟩,⟨Z1337,(R Z4775 u72 72),Z1337,Z1337⟩,⟨Z2185,(R Z5467 u100 100),Z2185,Z2185⟩,⟨(R u40 Z2850 40),Z6358,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4176 u78 78),Z7846,(R u12 Z573 12)⟩,⟨(R u93 Z1484 93),(R Z5062 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z5652,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3032 124),Z6556,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4362,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5199 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z5859,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,Z6755,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z7029,(R u65 Z115 65)⟩,⟨Z1200,Z4615,Z1200,Z1200⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5366 u20 20) u84 84),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2770,Z6132,Z2770,Z2770⟩⟩,⟨⟨(R u40 Z366 40),(R Z3990 u72 72),Z7559,(R u40 Z366 40)⟩,⟨Z1359,(R Z4800 u72 72),Z1359,Z1359⟩,⟨Z2220,Z5520,Z2220,Z2220⟩,⟨(R Z2889 u104 104),Z6424,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4219,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R (R (R Z5087 u20 20) u78 78) u84 84),Z1500,Z1500⟩,⟨(R u109 Z2358 109),(R Z5708 u100 100),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3098 124),Z6632,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u93 Z1082 93),Z4415,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1756,Z5254,Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z5974,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3385,Z6800,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z6842,(R u65 Z21 65)⟩,⟨Z1134,Z4494,Z1134,Z1134⟩,⟨(R u40 Z1824 40),Z5308,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2602 113),Z6010,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z3739,Z7183,(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4702,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2083,(R (R Z5399 u20 20) u84 84),Z2083,Z2083⟩,⟨(R Z2811 u39 39),Z6200,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4043 u72 72),Z7725,(R (R Z508 u76 76) u78 78)⟩,⟨Z1396,(R Z4840 u72 72),Z1396,Z1396⟩,⟨Z2253,Z5582,Z2253,Z2253⟩,⟨(R Z2972 u60 60),Z6472,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4280 u20 20) u84 84),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1556 29),(R Z5139 u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),(R Z5755 u100 100),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3205 u128 128),Z6694,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,Z6870,(R u1 Z38 1)⟩,⟨Z1158,Z4546,Z1158,Z1158⟩,⟨(R u109 Z1905 109),(R (R Z5329 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6054,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z292,Z3821,Z7259,Z292⟩,⟨Z1315,(R (R Z4756 u72 72) u78 78),Z1315,Z1315⟩,⟨Z2160,Z5426,Z2160,Z2160⟩,⟨(R u103 Z2832 103),Z6260,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z555,(R Z4147 u78 78),Z7778,Z555⟩,⟨Z1440,(R Z4872 u72 72),Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z5618,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,Z6518,Z2999,Z2999⟩⟩,⟨⟨Z927,Z4326,Z927,Z927⟩,⟨(R u93 Z1594 93),(R Z5177 u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z5796,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3272 64),Z6736,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z6913,(R u65 Z70 65)⟩,⟨Z1184,(R Z4576 u100 100),Z1184,Z1184⟩,⟨(R Z1971 u104 104),(R (R Z5350 u20 20) u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2743,Z6090,Z2743,Z2743⟩⟩,⟨⟨Z343,Z3878,Z7357,Z343⟩,⟨Z1344,(R (R (R Z4785 u20 20) u72 72) u84 84),Z1344,Z1344⟩,⟨Z2189,Z5475,Z2189,Z2189⟩,⟨(R u64 Z2855 64),Z6374,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4186 u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1488 93),(R (R (R Z5073 u20 20) u78 78) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z5661,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3041,Z6564,Z3041,Z3041⟩⟩,⟨⟨(R Z983 u84 84),Z4367,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5204 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z5868,Z2522,Z2522⟩,⟨Z3328,Z6761,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,Z7057,(R u65 Z125 65)⟩,⟨Z1205,Z4620,Z1205,Z1205⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5371 u20 20) u84 84),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2774,Z6146,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z408 1),(R Z4006 u72 72),Z7625,(R u1 Z408 1)⟩,⟨Z1366,(R Z4806 u72 72),Z1366,Z1366⟩,⟨Z2230,Z5530,Z2230,Z2230⟩,⟨(R u49 Z2895 49),Z6432,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z695 u16 16),Z4234,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5097 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2381 u78 78),(R Z5715 u100 100),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u124 Z3102 124),Z6640,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z1096,Z4427,Z1096,Z1096⟩,⟨(R Z1761 u100 100),Z5259,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2555 113),Z5982,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3432,Z6811,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,Z6846,(R u65 Z25 65)⟩,⟨Z1140,Z4507,Z1140,Z1140⟩,⟨Z1828,(R (R Z5314 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6018,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,Z7234,(R u65 Z227 65)⟩,⟨Z1254,Z4714,Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R (R Z5404 u20 20) u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2817,Z6214,Z2817,Z2817⟩⟩,⟨⟨Z512,(R Z4048 u72 72),Z7738,Z512⟩,⟨Z1406,(R Z4848 u72 72),Z1406,Z1406⟩,⟨Z2269,Z5589,Z2269,Z2269⟩,⟨Z2978,Z6480,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4295 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z5150 u78 78) u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2468 80),(R Z5770 u100 100),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3209,Z6714,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,Z6875,(R u1 Z42 1)⟩,⟨Z1166,Z4552,Z1166,Z1166⟩,⟨Z1924,(R (R Z5335 u20 20) u84 84),Z1924,Z1924⟩,⟨(R (R Z2677 u84 84) u100 100),Z6062,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3847,Z7320,(R (R Z297 u72 72) u78 78)⟩,⟨Z1322,(R (R Z4763 u72 72) u78 78),Z1322,Z1322⟩,⟨Z2171,Z5436,Z2171,Z2171⟩,⟨Z2841,Z6276,Z2841,Z2841⟩⟩,⟨⟨(R Z560 u76 76),(R Z4155 u78 78),Z7789,(R Z560 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4888 u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2317 109),Z5633,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3020 u60 60),Z6536,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z932 u84 84),Z4336,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1627 u16 16),(R Z5186 u78 78),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2509 113),Z5806,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3279 64),Z6741,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,Z6948,(R u1 Z89 1)⟩,⟨Z1192,(R Z4588 u100 100),Z1192,Z1192⟩,⟨Z1975,(R (R Z5354 u20 20) u84 84),Z1975,Z1975⟩,⟨Z2754,Z6102,Z2754,Z2754⟩⟩,⟨⟨(R Z347 u72 72),Z3885,Z7378,(R Z347 u72 72)⟩,⟨Z1349,(R (R (R (R Z4789 u20 20) u72 72) u84 84) u100 100),Z1349,Z1349⟩,⟨Z2205,Z5495,Z2205,Z2205⟩,⟨(R u40 Z2859 40),Z6402,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4198,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z5077 u20 20) u78 78) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z5678,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3081 124),Z6582,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z988,Z4379,Z988,Z988⟩,⟨Z1723,(R Z5212 u100 100),Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z5954,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,Z6769,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,Z7107,(R u65 Z129 65)⟩,⟨Z1215,Z4660,Z1215,Z1215⟩,⟨(R u40 Z2043 40),(R (R (R Z5376 u20 20) u84 84) u100 100),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2778,Z6154,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4012 u72 72) u100 100),Z7670,(R u65 Z446 65)⟩,⟨Z1380,(R Z4812 u72 72),Z1380,Z1380⟩,⟨Z2237,Z5541,Z2237,Z2237⟩,⟨(R u113 Z2933 113),Z6440,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4246,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5114 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z5723,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6658,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1108,Z4447,Z1108,Z1108⟩,⟨(R Z1787 u39 39),Z5267,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2574,Z5989,Z2574,Z2574⟩,⟨Z3451,Z6819,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,Z6830,(R u1 Z4 1)⟩,⟨Z1118,Z4466,Z1118,Z1118⟩,⟨(R u103 Z1810 103),(R Z5275 u100 100),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2579 49),Z5996,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z152 12),Z3718,Z7158,(R u12 Z152 12)⟩,⟨(R Z1226 u20 20),Z4680,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2048 40),(R (R Z5383 u20 20) u84 84),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2783,Z6184,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z471 12),(R Z4023 u72 72),Z7692,(R u12 Z471 12)⟩,⟨Z1385,(R Z4827 u72 72),Z1385,Z1385⟩,⟨Z2242,(R Z5550 u100 100),Z2242,Z2242⟩,⟨Z2952,Z6454,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4254 u20 20) u84 84),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1530 93),(R Z5122 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),Z5743,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3158,Z6678,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,Z6854,(R u65 Z30 65)⟩,⟨Z1145,Z4520,Z1145,Z1145⟩,⟨Z1833,(R (R Z5320 u20 20) u84 84),Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z6034,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z256,Z3795,Z7242,Z256⟩,⟨(R u93 Z1292 93),Z4720,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R (R Z5411 u20 20) u84 84),Z2136,Z2136⟩,⟨Z2822,Z6242,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z520 12),(R Z4130 u78 78),Z7754,(R u12 Z520 12)⟩,⟨Z1411,(R (R Z4859 u72 72) u100 100),Z1411,Z1411⟩,⟨(R u45 Z2298 45),Z5607,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z2986 124),Z6494,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z883,(R (R Z4310 u20 20) u84 84),Z883,Z883⟩,⟨(R u93 Z1581 93),(R Z5159 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),(R Z5778 u100 100),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3259 u128 128),Z6724,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,Z6901,(R u65 Z63 65)⟩,⟨Z1173,(R Z4562 u100 100),Z1173,Z1173⟩,⟨(R u40 Z1940 40),(R (R Z5341 u20 20) u84 84),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2713 113),Z6076,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z321,Z3857,Z7343,Z321⟩,⟨Z1330,(R Z4771 u72 72),Z1330,Z1330⟩,⟨Z2182,Z5458,Z2182,Z2182⟩,⟨Z2847,Z6350,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z567 12),(R Z4172 u78 78),Z7834,(R u12 Z567 12)⟩,⟨(R u29 Z1474 29),(R (R (R Z5057 u20 20) u78 78) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z5643,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3029 124),Z6550,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z957 u20 20),Z4352,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u80 Z1649 80),(R (R Z5196 u20 20) u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2514 113),Z5848,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z6752,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,Z7002,(R u1 Z101 1)⟩,⟨Z1197,Z4607,Z1197,Z1197⟩,⟨(R u103 Z2021 103),(R (R Z5362 u20 20) u84 84),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2764,Z6124,Z2764,Z2764⟩⟩,⟨⟨(R u40 Z360 40),(R Z3983 u72 72),Z7547,(R u40 Z360 40)⟩,⟨Z1356,(R (R (R Z4795 u20 20) u72 72) u84 84),Z1356,Z1356⟩,⟨Z2215,Z5516,Z2215,Z2215⟩,⟨Z2879,Z6414,Z2879,Z2879⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4214 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),(R (R (R Z5083 u20 20) u78 78) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z5697,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3092 124),Z6594,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u93 Z1070 93),Z4402,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1736,Z5247,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z5964,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3372,Z6776,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,Z6836,(R u1 Z18 1)⟩,⟨Z1124,Z4478,Z1124,Z1124⟩,⟨Z1821,Z5284,Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z6006,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3733,Z7178,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1236,Z4692,Z1236,Z1236⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R Z5388 u20 20) u84 84),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨Z2787,Z6194,Z2787,Z2787⟩⟩,⟨⟨Z505,(R Z4035 u72 72),Z7702,Z505⟩,⟨Z1392,(R Z4834 u72 72),Z1392,Z1392⟩,⟨Z2247,Z5573,Z2247,Z2247⟩,⟨(R Z2968 u60 60),Z6466,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R (R Z4274 u20 20) u84 84) u100 100),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨Z1553,(R Z5127 u78 78),Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z5749,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3173 64),Z6683,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨Z35,Z3528,Z6866,Z35⟩,⟨Z1149,Z4538,Z1149,Z1149⟩,⟨(R u40 Z1837 40),(R (R Z5325 u20 20) u84 84),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6046,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z267,Z3811,Z7251,Z267⟩,⟨Z1307,(R (R (R (R Z4752 u20 20) u72 72) u78 78) u84 84),Z1307,Z1307⟩,⟨Z2157,Z5419,Z2157,Z2157⟩,⟨(R u103 Z2829 103),Z6250,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z531,(R Z4138 u78 78),Z7761,Z531⟩,⟨(R u12 Z1416 12),(R (R Z4867 u72 72) u100 100),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2306 45),(R Z5613 u100 100),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2990,Z6512,Z2990,Z2990⟩⟩,⟨⟨(R Z907 u20 20),Z4316,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1591 93),(R Z5173 u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),(R Z5784 u100 100),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 Z3266 64),Z6732,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,Z6908,(R u65 Z67 65)⟩,⟨Z1179,(R Z4568 u100 100),Z1179,Z1179⟩,⟨Z1967,(R (R Z5346 u20 20) u84 84),Z1967,Z1967⟩,⟨Z2731,Z6084,Z2731,Z2731⟩⟩,⟨⟨Z340,Z3875,Z7348,Z340⟩,⟨Z1341,(R Z4782 u72 72),Z1341,Z1341⟩,⟨Z2186,(R Z5469 u100 100),Z2186,Z2186⟩,⟨(R u40 Z2852 40),Z6362,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4182 u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1485 93),(R Z5064 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R Z5653 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3033 124),Z6558,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z962,Z4363,Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5201 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z5862,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3320,Z6757,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,Z7041,(R u65 Z116 65)⟩,⟨Z1201,Z4616,Z1201,Z1201⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5367 u20 20) u84 84),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2771,Z6134,Z2771,Z2771⟩⟩,⟨⟨(R u40 Z369 40),(R Z3992 u72 72),Z7591,(R u40 Z369 40)⟩,⟨Z1360,(R Z4801 u72 72),Z1360,Z1360⟩,⟨Z2223,Z5521,Z2223,Z2223⟩,⟨(R (R Z2890 u104 104) u128 128),Z6426,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4226,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5092 u78 78) u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R Z5710 u100 100),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6634,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),Z4418,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1758,Z5256,Z1758,Z1758⟩,⟨(R u113 Z2552 113),Z5976,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3393,Z6801,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,Z6843,(R u65 Z22 65)⟩,⟨Z1135,Z4499,Z1135,Z1135⟩,⟨(R u40 Z1825 40),Z5309,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2603 113),Z6012,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3741,Z7185,Z194⟩,⟨(R Z1251 u72 72),Z4704,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u45 Z2084 45),(R (R Z5401 u20 20) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2812 u39 39),Z6206,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4044 u72 72),Z7734,(R Z509 u76 76)⟩,⟨Z1400,(R Z4842 u72 72),Z1400,Z1400⟩,⟨(R u12 Z2255 12),Z5583,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u124 Z2973 124),Z6474,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4286 u20 20) u84 84),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5141 u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,(R Z5757 u100 100),Z2435,Z2435⟩,⟨(R Z3206 u128 128),Z6696,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,Z6871,(R u1 Z39 1)⟩,⟨Z1160,Z4547,Z1160,Z1160⟩,⟨(R u109 Z1906 109),(R (R (R Z5330 u20 20) u84 84) u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6056,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3823,Z7276,(R (R Z294 u72 72) u78 78)⟩,⟨Z1316,(R (R (R Z4758 u72 72) u78 78) u100 100),Z1316,Z1316⟩,⟨Z2162,Z5430,Z2162,Z2162⟩,⟨(R u103 Z2833 103),Z6270,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z556,(R (R Z4150 u78 78) u100 100),Z7782,Z556⟩,⟨(R u124 Z1443 124),(R Z4874 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2314 109),Z5619,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3015,Z6520,Z3015,Z3015⟩⟩,⟨⟨Z928,Z4327,Z928,Z928⟩,⟨(R u93 Z1595 93),(R Z5179 u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z5797,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3273 64),Z6737,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z6915,(R u65 Z71 65)⟩,⟨Z1186,(R Z4583 u100 100),Z1186,Z1186⟩,⟨(R Z1972 u104 104),(R (R Z5351 u20 20) u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2748,Z6092,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z344 103),Z3879,Z7358,(R u103 Z344 103)⟩,⟨Z1345,(R (R (R Z4786 u20 20) u72 72) u84 84),Z1345,Z1345⟩,⟨Z2197,Z5476,Z2197,Z2197⟩,⟨(R u40 Z2856 40),Z6378,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4187 u78 78),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1489 93),(R (R (R Z5074 u20 20) u78 78) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z5662,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3044,Z6576,Z3044,Z3044⟩⟩,⟨⟨(R Z984 u84 84),Z4368,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5206 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z5871,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3333,Z6766,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z7064,(R u65 Z126 65)⟩,⟨Z1209,Z4651,Z1209,Z1209⟩,⟨(R u103 Z2029 103),(R (R Z5372 u20 20) u84 84),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2775,Z6148,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),(R Z4007 u72 72),Z7636,(R u65 Z434 65)⟩,⟨Z1368,(R Z4808 u72 72),Z1368,Z1368⟩,⟨Z2231,Z5531,Z2231,Z2231⟩,⟨(R u113 Z2921 113),Z6434,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z696,Z4238,Z696,Z696⟩,⟨(R u29 Z1505 29),(R Z5098 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R Z5716 u100 100),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6641,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z1101,Z4434,Z1101,Z1101⟩,⟨(R Z1762 u100 100),Z5261,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2556 113),Z5984,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3433,Z6812,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,Z6849,(R u65 Z26 65)⟩,⟨Z1141,Z4510,Z1141,Z1141⟩,⟨(R u40 Z1829 40),(R (R Z5315 u20 20) u84 84),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2613 113),Z6020,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,Z7235,(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),Z4715,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R (R Z5406 u20 20) u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2818,Z6216,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z513 12),(R Z4122 u78 78),Z7739,(R u12 Z513 12)⟩,⟨Z1407,(R (R Z4849 u72 72) u100 100),Z1407,Z1407⟩,⟨(R u124 Z2271 124),Z5592,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2979,Z6482,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4296 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5151 u78 78) u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2474 80),(R Z5772 u100 100),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 Z3216 64),Z6715,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z6876,(R u1 Z43 1)⟩,⟨Z1167,(R Z4553 u100 100),Z1167,Z1167⟩,⟨(R u40 Z1925 40),(R (R Z5336 u20 20) u84 84),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2681,Z6064,Z2681,Z2681⟩⟩,⟨⟨(R Z298 u78 78),Z3852,Z7322,(R Z298 u78 78)⟩,⟨Z1323,(R (R Z4764 u72 72) u78 78),Z1323,Z1323⟩,⟨Z2176,Z5437,Z2176,Z2176⟩,⟨(R u40 Z2843 40),Z6278,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4156 u78 78),Z7818,(R Z561 u76 76)⟩,⟨(R u29 Z1468 29),(R Z4894 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z5636,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3021 u60 60),Z6542,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z933 u84 84),Z4342,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1638 80),(R Z5188 u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2510 113),Z5838,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3280 64),Z6742,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,Z6971,(R u1 Z90 1)⟩,⟨Z1193,Z4594,Z1193,Z1193⟩,⟨(R Z1976 u104 104),(R (R Z5357 u20 20) u84 84),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2755,Z6106,Z2755,Z2755⟩⟩,⟨⟨Z354,Z3889,Z7383,Z354⟩,⟨Z1350,(R (R (R Z4790 u20 20) u72 72) u84 84),Z1350,Z1350⟩,⟨Z2208,Z5498,Z2208,Z2208⟩,⟨(R u64 (R u40 Z2860 40) 64),Z6404,(R u64 (R u40 Z2860 40) 64),(R u64 (R u40 Z2860 40) 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4202,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z5078 u20 20) u78 78) u84 84) u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z5679,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3082 124),Z6584,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z1042,(R Z4382 u100 100),Z1042,Z1042⟩,⟨Z1727,Z5213,Z1727,Z1727⟩,⟨(R u49 Z2528 49),Z5956,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3352,Z6770,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,Z7111,(R u65 Z130 65)⟩,⟨Z1216,Z4667,Z1216,Z1216⟩,⟨(R u40 Z2044 40),(R (R (R Z5377 u20 20) u84 84) u100 100),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2779,Z6156,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),(R Z4013 u72 72),Z7680,(R u65 Z447 65)⟩,⟨Z1381,(R Z4813 u72 72),Z1381,Z1381⟩,⟨Z2238,(R Z5544 u100 100),Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z6442,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4247,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5116 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z5724,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6660,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1111,Z4450,Z1111,Z1111⟩,⟨(R Z1788 u39 39),(R Z5268 u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,Z5990,Z2575,Z2575⟩,⟨Z3452,Z6820,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3460,Z6832,(R u1 Z6 1)⟩,⟨Z1119,Z4467,Z1119,Z1119⟩,⟨(R Z1815 u100 100),(R Z5276 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2586 49),Z6002,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3719,Z7165,(R u12 Z159 12)⟩,⟨(R Z1227 u20 20),Z4686,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2049 40),(R (R Z5384 u20 20) u84 84),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2784,Z6186,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z472 12),(R Z4027 u72 72),Z7694,(R u12 Z472 12)⟩,⟨Z1386,(R (R Z4828 u72 72) u100 100),Z1386,Z1386⟩,⟨Z2243,Z5553,Z2243,Z2243⟩,⟨Z2953,Z6456,Z2953,Z2953⟩⟩,⟨⟨Z767,(R (R Z4258 u20 20) u84 84),Z767,Z767⟩,⟨(R u93 Z1531 93),(R Z5123 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z5745,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3169 64),Z6680,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,Z6863,(R u65 Z31 65)⟩,⟨Z1146,Z4527,Z1146,Z1146⟩,⟨Z1834,(R (R Z5321 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2626,Z6035,Z2626,Z2626⟩⟩,⟨⟨Z261,Z3797,Z7243,Z261⟩,⟨(R u93 Z1293 93),Z4730,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,(R (R Z5413 u20 20) u84 84),Z2150,Z2150⟩,⟨(R u103 Z2823 103),Z6244,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4132 u78 78),Z7755,(R u12 Z522 12)⟩,⟨Z1412,(R (R Z4861 u72 72) u100 100),Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R Z5608 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2987 124),Z6496,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4311 u20 20) u84 84),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1582 93),(R Z5160 u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2494 49),(R Z5779 u100 100),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3260 u128 128),Z6725,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,Z6903,(R u65 Z64 65)⟩,⟨Z1175,(R Z4563 u100 100),Z1175,Z1175⟩,⟨Z1943,(R (R (R Z5342 u20 20) u84 84) u100 100),Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6078,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3861,Z7344,(R Z323 u39 39)⟩,⟨Z1332,(R Z4772 u72 72),Z1332,Z1332⟩,⟨Z2183,(R Z5464 u100 100),Z2183,Z2183⟩,⟨(R u64 (R u40 Z2848 40) 64),Z6354,(R u64 (R u40 Z2848 40) 64),(R u64 (R u40 Z2848 40) 64)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4174 u78 78),Z7835,(R u12 Z568 12)⟩,⟨(R u29 Z1477 29),(R Z5058 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z5648,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3030 124),Z6552,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z958 u20 20),Z4354,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1654 u128 128),(R (R Z5197 u20 20) u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2515 113),Z5856,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,Z6753,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,Z7017,(R u1 Z102 1)⟩,⟨Z1198,Z4608,Z1198,Z1198⟩,⟨(R u103 Z2022 103),(R (R (R Z5363 u20 20) u84 84) u100 100),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2768,Z6126,Z2768,Z2768⟩⟩,⟨⟨(R u40 Z363 40),(R Z3984 u72 72),Z7549,(R u40 Z363 40)⟩,⟨Z1357,(R (R (R Z4797 u20 20) u72 72) u84 84),Z1357,Z1357⟩,⟨Z2217,Z5517,Z2217,Z2217⟩,⟨(R (R Z2887 u104 104) u128 128),Z6416,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4215 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),(R (R (R Z5084 u20 20) u78 78) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z5701,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3093 124),Z6596,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u93 Z1076 93),Z4406,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1737,(R Z5248 u100 100),Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z5966,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,Z6797,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,Z6839,(R u65 Z19 65)⟩,⟨Z1132,Z4479,Z1132,Z1132⟩,⟨Z1822,Z5299,Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6007,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3735,Z7179,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1242,Z4694,Z1242,Z1242⟩,⟨(R u40 (R Z2054 u39 39) 40),(R (R Z5389 u20 20) u84 84),(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,⟨(R Z2808 u39 39),Z6196,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4036 u72 72),Z7713,(R (R Z506 u76 76) u78 78)⟩,⟨Z1394,(R Z4836 u72 72),Z1394,Z1394⟩,⟨(R u12 Z2249 12),Z5576,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2969 u60 60),Z6468,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R (R Z4276 u20 20) u84 84) u100 100),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),(R Z5134 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5752,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3183,Z6684,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,Z6867,(R u1 Z36 1)⟩,⟨Z1154,Z4539,Z1154,Z1154⟩,⟨Z1838,(R (R Z5326 u20 20) u84 84),Z1838,Z1838⟩,⟨(R Z2651 u20 20),Z6050,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z270,Z3813,Z7253,Z270⟩,⟨Z1309,(R (R Z4753 u72 72) u78 78),Z1309,Z1309⟩,⟨Z2158,(R Z5421 u100 100),Z2158,Z2158⟩,⟨(R u103 Z2830 103),Z6254,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z550,(R Z4142 u78 78),Z7776,Z550⟩,⟨(R u12 Z1419 12),(R Z4869 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2308 45),(R Z5615 u100 100),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2991,Z6514,Z2991,Z2991⟩⟩,⟨⟨Z908,Z4318,Z908,Z908⟩,⟨(R u93 Z1592 93),(R Z5174 u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2498 49),(R Z5785 u100 100),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3267 64),Z6734,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,Z6910,(R u65 Z68 65)⟩,⟨Z1180,(R Z4574 u100 100),Z1180,Z1180⟩,⟨Z1968,(R (R Z5347 u20 20) u84 84),Z1968,Z1968⟩,⟨Z2734,Z6086,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z341 103),Z3876,Z7353,(R u103 Z341 103)⟩,⟨Z1342,(R Z4783 u72 72),Z1342,Z1342⟩,⟨Z2187,(R Z5472 u100 100),Z2187,Z2187⟩,⟨Z2853,Z6366,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z575 12),(R Z4183 u78 78),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1486 93),(R Z5071 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z5654,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3034 124),Z6560,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z979,Z4364,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5202 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z5864,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,Z6758,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,Z7055,(R u65 Z117 65)⟩,⟨Z1203,Z4618,Z1203,Z1203⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5368 u20 20) u84 84),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2772,Z6136,Z2772,Z2772⟩⟩,⟨⟨(R u40 Z372 40),(R Z4000 u72 72),Z7598,(R u40 Z372 40)⟩,⟨Z1362,(R (R Z4803 u72 72) u100 100),Z1362,Z1362⟩,⟨Z2224,(R Z5522 u100 100),Z2224,Z2224⟩,⟨(R (R Z2891 u104 104) u128 128),Z6428,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4227,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5093 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),(R Z5711 u100 100),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6636,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z1091,Z4419,Z1091,Z1091⟩,⟨(R Z1759 u100 100),Z5257,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2553 113),Z5978,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3395,Z6808,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,Z6844,(R u65 Z23 65)⟩,⟨Z1137,Z4500,Z1137,Z1137⟩,⟨Z1826,Z5312,Z1826,Z1826⟩,⟨(R u113 Z2604 113),Z6014,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3756,Z7227,(R u1 Z195 1)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4706,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),(R (R Z5402 u20 20) u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2815,Z6210,Z2815,Z2815⟩⟩,⟨⟨(R Z510 u78 78),(R Z4046 u72 72),Z7735,(R Z510 u78 78)⟩,⟨Z1402,(R Z4845 u72 72),Z1402,Z1402⟩,⟨(R u12 Z2257 12),Z5586,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u124 Z2975 124),Z6476,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R Z4293 u20 20) u84 84),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1564 29),(R Z5147 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u64 Z2441 64),(R Z5759 u100 100),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R Z3207 u128 128),Z6704,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3542,Z6872,(R u1 Z40 1)⟩,⟨Z1161,Z4550,Z1161,Z1161⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5331 u20 20) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2659 124),Z6058,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3830,Z7278,(R (R Z295 u72 72) u78 78)⟩,⟨Z1317,(R (R Z4759 u72 72) u78 78),Z1317,Z1317⟩,⟨Z2164,(R Z5433 u100 100),Z2164,Z2164⟩,⟨Z2835,Z6272,Z2835,Z2835⟩⟩,⟨⟨Z557,(R (R Z4151 u78 78) u100 100),Z7784,Z557⟩,⟨(R u124 Z1446 124),(R Z4875 u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2315 109),Z5620,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3017,Z6524,Z3017,Z3017⟩⟩,⟨⟨(R Z930 u84 84),(R Z4330 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1606,(R Z5182 u78 78),Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z5800,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3274 64),Z6738,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z87,Z3614,Z6920,Z87⟩,⟨Z1187,(R Z4584 u100 100),Z1187,Z1187⟩,⟨(R Z1973 u104 104),(R (R Z5352 u20 20) u84 84),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2749,Z6094,Z2749,Z2749⟩⟩,⟨⟨(R u103 Z345 103),Z3880,Z7360,(R u103 Z345 103)⟩,⟨Z1347,(R (R (R Z4787 u20 20) u72 72) u84 84),Z1347,Z1347⟩,⟨Z2198,Z5477,Z2198,Z2198⟩,⟨(R u64 (R u40 Z2857 40) 64),Z6382,(R u64 (R u40 Z2857 40) 64),(R u64 (R u40 Z2857 40) 64)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4190 u20 20) u84 84),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1490 93),(R (R (R Z5075 u20 20) u78 78) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),(R Z5666 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3051,Z6578,Z3051,Z3051⟩⟩,⟨⟨(R Z985 u84 84),Z4370,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5207 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z5907,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,Z6767,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,Z7066,(R u65 Z127 65)⟩,⟨Z1210,Z4652,Z1210,Z1210⟩,⟨(R u40 Z2041 40),(R (R (R Z5373 u20 20) u84 84) u100 100),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2776,Z6150,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),(R Z4008 u72 72),Z7645,(R u65 Z440 65)⟩,⟨Z1369,(R Z4809 u72 72),Z1369,Z1369⟩,⟨Z2235,Z5536,Z2235,Z2235⟩,⟨(R u113 Z2927 113),Z6436,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z724,Z4239,Z724,Z724⟩,⟨(R u29 Z1506 29),(R Z5101 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z5718,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6654,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z1102,Z4442,Z1102,Z1102⟩,⟨Z1765,Z5264,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z5986,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3434,Z6813,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,Z6850,(R u65 Z27 65)⟩,⟨Z1142,(R Z4515 u100 100),Z1142,Z1142⟩,⟨(R u40 Z1830 40),(R (R Z5316 u20 20) u84 84),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2614 113),Z6022,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,Z3774,Z7236,Z244⟩,⟨(R u93 Z1281 93),Z4716,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R (R Z5407 u20 20) u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2819 103),Z6218,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4123 u78 78),Z7748,(R u12 Z515 12)⟩,⟨Z1408,(R Z4850 u72 72),Z1408,Z1408⟩,⟨(R u124 Z2274 124),(R Z5598 u100 100),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z2983 124),Z6484,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4298 u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z5153 u78 78) u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5773 u100 100),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u64 Z3218 64),Z6719,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,Z6885,(R u1 Z44 1)⟩,⟨Z1169,(R Z4554 u100 100),Z1169,Z1169⟩,⟨Z1931,(R (R Z5338 u20 20) u84 84),Z1931,Z1931⟩,⟨(R u49 Z2687 49),Z6066,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3853,Z7326,(R (R Z299 u72 72) u78 78)⟩,⟨Z1327,(R (R Z4766 u72 72) u78 78),Z1327,Z1327⟩,⟨Z2177,Z5439,Z2177,Z2177⟩,⟨Z2844,Z6282,Z2844,Z2844⟩⟩,⟨⟨(R Z562 u76 76),(R Z4162 u78 78),Z7824,(R Z562 u76 76)⟩,⟨(R u29 Z1470 29),(R Z4899 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z5637,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3023 u60 60),Z6544,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z934,Z4343,Z934,Z934⟩,⟨(R u80 Z1640 80),(R (R Z5193 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2511 113),Z5839,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3284 64),Z6743,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,Z6975,(R u1 Z91 1)⟩,⟨Z1194,Z4595,Z1194,Z1194⟩,⟨(R u103 Z2015 103),(R (R Z5358 u20 20) u84 84),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2757,Z6114,Z2757,Z2757⟩⟩,⟨⟨Z356,(R Z3935 u100 100),Z7384,Z356⟩,⟨Z1353,(R (R (R Z4792 u20 20) u72 72) u84 84),Z1353,Z1353⟩,⟨Z2209,Z5499,Z2209,Z2209⟩,⟨Z2867,Z6408,Z2867,Z2867⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4206,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z5079 u20 20) u78 78) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z5689,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3086 124),Z6586,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u29 Z1044 29),Z4386,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1733,(R Z5225 u100 100),Z1733,Z1733⟩,⟨(R u49 Z2529 49),Z5958,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3353,Z6772,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z7116,Z139⟩,⟨Z1217,Z4670,Z1217,Z1217⟩,⟨(R u40 Z2045 40),(R (R (R Z5378 u20 20) u84 84) u100 100),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2780,Z6162,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z452 65),(R Z4015 u72 72),Z7688,(R u65 Z452 65)⟩,⟨Z1382,(R (R Z4816 u72 72) u100 100),Z1382,Z1382⟩,⟨Z2239,(R Z5545 u100 100),Z2239,Z2239⟩,⟨(R u113 Z2939 113),Z6444,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4250,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5117 u78 78) u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2398 45),Z5739,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6662,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1114,Z4454,Z1114,Z1114⟩,⟨Z1789,(R Z5270 u100 100),Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z5991,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3454,Z6822,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,Z6833,(R u1 Z8 1)⟩,⟨Z1121,Z4471,Z1121,Z1121⟩,⟨(R u40 Z1819 40),Z5279,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2587 49),Z6004,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3722,Z7176,(R Z164 u20 20)⟩,⟨Z1229,Z4687,Z1229,Z1229⟩,⟨(R u40 Z2050 40),(R (R Z5385 u20 20) u84 84),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2785,Z6188,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z475 12),(R Z4028 u72 72),Z7695,(R u12 Z475 12)⟩,⟨Z1388,(R Z4829 u72 72),Z1388,Z1388⟩,⟨Z2244,Z5567,Z2244,Z2244⟩,⟨Z2964,Z6458,Z2964,Z2964⟩⟩,⟨⟨Z776,(R (R Z4262 u20 20) u84 84),Z776,Z776⟩,⟨(R u93 Z1533 93),(R Z5125 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5746,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u64 Z3170 64),Z6681,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,Z6864,(R u65 Z32 65)⟩,⟨Z1147,Z4531,Z1147,Z1147⟩,⟨(R u40 Z1835 40),(R (R Z5322 u20 20) u84 84),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2628,Z6036,Z2628,Z2628⟩⟩,⟨⟨Z262,Z3799,Z7248,Z262⟩,⟨(R u93 Z1299 93),Z4731,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,(R (R Z5414 u20 20) u84 84),Z2151,Z2151⟩,⟨(R u103 Z2827 103),Z6246,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z524,(R Z4134 u78 78),Z7756,Z524⟩,⟨Z1413,(R (R Z4864 u72 72) u100 100),Z1413,Z1413⟩,⟨(R u45 Z2300 45),(R Z5610 u100 100),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z2988 124),Z6500,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4312 u20 20) u84 84),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1583 93),(R Z5163 u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2495 49),(R Z5781 u100 100),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3261 u128 128),Z6726,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z6905,(R u65 Z65 65)⟩,⟨Z1177,(R Z4564 u100 100),Z1177,Z1177⟩,⟨Z1956,(R (R Z5343 u20 20) u84 84),Z1956,Z1956⟩,⟨(R u113 Z2719 113),Z6080,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3866,Z7346,(R Z324 u39 39)⟩,⟨Z1335,(R (R Z4774 u72 72) u100 100),Z1335,Z1335⟩,⟨Z2184,(R Z5466 u100 100),Z2184,Z2184⟩,⟨(R u64 Z2849 64),Z6356,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4175 u78 78),Z7844,(R u12 Z569 12)⟩,⟨(R u29 Z1483 29),(R Z5061 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z5649,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3031 124),Z6554,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4356,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5198 u20 20) u84 84) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z5858,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,Z6754,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7022,(R u1 Z104 1)⟩,⟨Z1199,Z4614,Z1199,Z1199⟩,⟨(R u103 Z2023 103),(R (R Z5364 u20 20) u84 84),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2769,Z6130,Z2769,Z2769⟩⟩,⟨⟨Z365,(R (R (R Z3986 u20 20) u72 72) u84 84),Z7552,Z365⟩,⟨Z1358,(R (R (R Z4798 u20 20) u72 72) u84 84),Z1358,Z1358⟩,⟨Z2219,Z5519,Z2219,Z2219⟩,⟨(R Z2888 u128 128),Z6422,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4218,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R (R (R Z5086 u20 20) u78 78) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z5703,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3094 124),Z6630,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u93 Z1077 93),Z4414,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1755,Z5249,Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z5968,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,Z6799,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,Z6841,(R u65 Z20 65)⟩,⟨Z1133,Z4486,Z1133,Z1133⟩,⟨(R u40 Z1823 40),Z5302,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2591 49),Z6008,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z3737,Z7181,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4696,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u40 (R Z2055 u39 39) 40),(R (R Z5398 u20 20) u84 84),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R Z2810 u39 39),Z6198,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4042 u72 72),Z7715,(R (R Z507 u76 76) u78 78)⟩,⟨Z1395,(R Z4837 u72 72),Z1395,Z1395⟩,⟨(R u12 Z2251 12),Z5577,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2970 u60 60),Z6470,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4277 u20 20) u84 84),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1555 29),(R (R Z5138 u78 78) u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5754 u100 100),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3201,Z6690,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3533,Z6869,(R u1 Z37 1)⟩,⟨Z1155,Z4540,Z1155,Z1155⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5328 u20 20) u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6052,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z283,Z3818,Z7255,Z283⟩,⟨Z1310,(R (R Z4755 u72 72) u78 78),Z1310,Z1310⟩,⟨Z2159,Z5425,Z2159,Z2159⟩,⟨Z2831,Z6256,Z2831,Z2831⟩⟩,⟨⟨Z551,(R Z4146 u78 78),Z7777,Z551⟩,⟨(R u12 Z1425 12),(R Z4871 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2312 45),(R Z5616 u100 100),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2997,Z6516,Z2997,Z2997⟩⟩,⟨⟨Z926,Z4322,Z926,Z926⟩,⟨(R u93 Z1593 93),(R Z5176 u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2499 49),(R Z5788 u100 100),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3268 64),Z6735,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,Z6911,(R u65 Z69 65)⟩,⟨Z1181,(R Z4575 u100 100),Z1181,Z1181⟩,⟨Z1969,(R (R Z5348 u20 20) u84 84),Z1969,Z1969⟩,⟨Z2742,Z6088,Z2742,Z2742⟩⟩,⟨⟨(R u103 Z342 103),Z3877,Z7356,(R u103 Z342 103)⟩,⟨Z1343,(R (R (R Z4784 u20 20) u72 72) u84 84),Z1343,Z1343⟩,⟨Z2188,Z5474,Z2188,Z2188⟩,⟨(R u64 (R u40 Z2854 40) 64),Z6368,(R u64 (R u40 Z2854 40) 64),(R u64 (R u40 Z2854 40) 64)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4184 u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1487 93),(R Z5072 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z5656,Z2329,Z2329⟩,⟨(R u124 Z3035 124),Z6562,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z980,Z4366,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5203 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z5865,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3327,Z6759,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,Z7056,(R u65 Z118 65)⟩,⟨Z1204,Z4619,Z1204,Z1204⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5369 u20 20) u84 84),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2773,Z6142,Z2773,Z2773⟩⟩,⟨⟨(R Z374 u16 16),(R Z4002 u72 72),Z7618,(R Z374 u16 16)⟩,⟨Z1363,(R Z4804 u72 72),Z1363,Z1363⟩,⟨Z2225,Z5523,Z2225,Z2225⟩,⟨(R (R Z2892 u104 104) u128 128),Z6430,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4231,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5096 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),(R Z5713 u100 100),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6638,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z1095,Z4422,Z1095,Z1095⟩,⟨(R Z1760 u100 100),(R Z5258 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2554 113),Z5980,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3397,Z6809,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,Z6845,(R u65 Z24 65)⟩,⟨Z1138,Z4506,Z1138,Z1138⟩,⟨Z1827,(R (R Z5313 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u113 Z2605 113),Z6016,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,Z7231,(R u65 Z221 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4708,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2115 109),(R (R Z5403 u20 20) u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2816 103),Z6212,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4047 u72 72),Z7736,(R (R Z511 u76 76) u78 78)⟩,⟨Z1403,(R Z4847 u72 72),Z1403,Z1403⟩,⟨(R u12 Z2260 12),(R Z5588 u100 100),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z2976 124),Z6478,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4294 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5148 u78 78) u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u64 (R u40 Z2452 40) 64),(R Z5760 u100 100),(R u64 (R u40 Z2452 40) 64),(R u64 (R u40 Z2452 40) 64)⟩,⟨(R Z3208 u128 128),Z6713,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,Z6874,(R u1 Z41 1)⟩,⟨Z1165,Z4551,Z1165,Z1165⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5333 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2665 124),Z6060,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z296 u72 72),Z3843,Z7285,(R Z296 u72 72)⟩,⟨Z1321,(R (R Z4761 u72 72) u78 78),Z1321,Z1321⟩,⟨Z2165,Z5434,Z2165,Z2165⟩,⟨Z2840,Z6274,Z2840,Z2840⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4152 u78 78) u100 100),Z7785,(R Z559 u76 76)⟩,⟨(R u124 Z1452 124),(R Z4887 u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),Z5632,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3018,Z6534,Z3018,Z3018⟩⟩,⟨⟨(R Z931 u84 84),Z4334,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u64 Z1624 64),(R Z5183 u78 78),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2508 113),Z5803,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3278 64),Z6739,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z6925,Z88⟩,⟨Z1190,(R Z4587 u100 100),Z1190,Z1190⟩,⟨(R Z1974 u104 104),(R (R (R Z5353 u20 20) u84 84) u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2750,Z6096,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z346 103),Z3881,Z7364,(R u103 Z346 103)⟩,⟨Z1348,(R (R (R Z4788 u20 20) u72 72) u84 84),Z1348,Z1348⟩,⟨Z2199,Z5488,Z2199,Z2199⟩,⟨(R u64 Z2858 64),Z6386,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4194,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z5076 u20 20) u78 78) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z5674,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3080 124),Z6580,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z986 u84 84),Z4374,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,Z5208,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z5935,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3339,Z6768,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,Z7083,(R u65 Z128 65)⟩,⟨Z1211,Z4659,Z1211,Z1211⟩,⟨(R u40 Z2042 40),(R (R (R Z5375 u20 20) u84 84) u100 100),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2777,Z6152,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4011 u72 72) u100 100),Z7646,(R u65 Z441 65)⟩,⟨Z1370,(R Z4811 u72 72),Z1370,Z1370⟩,⟨Z2236,Z5540,Z2236,Z2236⟩,⟨(R u113 Z2928 113),Z6438,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z745 u16 16),Z4240,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5111 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z5719,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6656,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1107,Z4443,Z1107,Z1107⟩,⟨Z1773,Z5266,Z1773,Z1773⟩,⟨(R u113 Z2558 113),Z5988,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3437,Z6818,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,Z6851,(R u65 Z28 65)⟩,⟨Z1143,(R Z4516 u100 100),Z1143,Z1143⟩,⟨(R u40 Z1831 40),(R (R (R Z5317 u20 20) u84 84) u100 100),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2615 113),Z6024,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z247,Z3793,Z7238,Z247⟩,⟨(R u93 Z1286 93),Z4718,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),(R (R Z5408 u20 20) u84 84),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2820,Z6220,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4126 u20 20) u78 78) u84 84),Z7749,(R u12 Z518 12)⟩,⟨Z1409,(R Z4857 u72 72),Z1409,Z1409⟩,⟨(R u124 Z2280 124),Z5601,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z2984 124),Z6486,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4306 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5155 u78 78) u100 100),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),(R Z5775 u100 100),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,Z6720,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,Z6889,(R u1 Z45 1)⟩,⟨Z1170,(R Z4555 u100 100),Z1170,Z1170⟩,⟨(R u40 Z1936 40),(R (R Z5339 u20 20) u84 84),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2693 49),Z6068,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z300,Z3854,Z7332,Z300⟩,⟨Z1328,(R (R Z4767 u72 72) u78 78),Z1328,Z1328⟩,⟨Z2178,Z5441,Z2178,Z2178⟩,⟨(R u64 Z2845 64),Z6286,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4167 u78 78),Z7825,(R Z563 u76 76)⟩,⟨(R u29 Z1472 29),(R Z4900 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),Z5639,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3026 124),Z6546,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z936,Z4347,Z936,Z936⟩,⟨(R u80 Z1644 80),(R (R Z5194 u20 20) u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2512 113),Z5842,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 (R Z3285 u60 60) 64),Z6745,(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z6987,(R u1 Z92 1)⟩,⟨Z1195,Z4596,Z1195,Z1195⟩,⟨(R u103 Z2016 103),(R (R Z5359 u20 20) u84 84),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2762,Z6118,Z2762,Z2762⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z3979 u72 72) u78 78),Z7386,(R u40 Z357 40)⟩,⟨Z1354,(R (R (R Z4793 u20 20) u72 72) u84 84),Z1354,Z1354⟩,⟨Z2211,Z5510,Z2211,Z2211⟩,⟨Z2870,Z6410,Z2870,Z2870⟩⟩,⟨⟨Z618,Z4210,Z618,Z618⟩,⟨(R u93 Z1495 93),(R (R (R Z5081 u20 20) u78 78) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z5692,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3087 124),Z6588,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u29 Z1056 29),Z4394,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1734,Z5236,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z5960,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,Z6773,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z7131,Z141⟩,⟨Z1221,Z4671,Z1221,Z1221⟩,⟨(R u40 Z2046 40),(R (R (R Z5380 u20 20) u84 84) u100 100),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2781,Z6170,Z2781,Z2781⟩⟩,⟨⟨Z459,(R Z4016 u72 72),Z7690,Z459⟩,⟨Z1383,(R Z4817 u72 72),Z1383,Z1383⟩,⟨Z2240,(R Z5547 u100 100),Z2240,Z2240⟩,⟨Z2942,Z6450,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z755 80),Z4251,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1527 93),(R Z5118 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z5741,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6674,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1116,Z4462,Z1116,Z1116⟩,⟨(R u103 Z1808 103),(R Z5271 u100 100),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2577 49),Z5992,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3455,Z6823,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32050 ok32050)
