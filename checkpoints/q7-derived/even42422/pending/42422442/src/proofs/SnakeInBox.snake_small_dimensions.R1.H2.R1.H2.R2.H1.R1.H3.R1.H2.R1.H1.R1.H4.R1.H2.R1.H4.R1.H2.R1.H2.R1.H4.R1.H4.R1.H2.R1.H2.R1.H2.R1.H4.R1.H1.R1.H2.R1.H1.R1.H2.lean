import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s34440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577781943) (lf 8560118009296671146032) (lf 57349)) (node (lf 253979) (lf 918839888039215168) (lf 253979) (lf 253979)) (node (lf 499763) (lf 7084369478396991160372) (lf 499763) (lf 499763)) (node (lf 9076798002144061571222) (lf 6789194527430081380360) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 13745036271623) (lf 3408159) (lf 13745036271623) (lf 13745036271623)) (node (lf 3288637449) (lf 8855220860888101011472) (lf 3288637449) (lf 3288637449)) (node (lf 1614019) (lf 747682759421771784) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 8560226075896518934540) (lf 14967038111) (lf 14967038111))) (node (node (lf 9731956871) (lf 3375445) (lf 9731956871) (lf 9731956871)) (node (lf 96218744414351) (lf 117657945423896) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595131529) (lf 13154607172) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 8560117995003019984918) (lf 7449927751) (lf 7449927751))) (node (node (lf 810733704834072708) (lf 85772108062744) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93091568025198314593337364) (lf 7084369466302363254814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 1044949473161969744) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 13959692368) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1597579) (lf 1108019664322756792) (lf 7969930289725995352120) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 1080976071694614604) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 855787295240175770) (lf 123157382692916) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709622509721) (lf 8560172030501967134728) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 900803498022609030) (lf 3440941) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15772000427) (lf 8855355968876922372112) (lf 15772000427) (lf 15772000427)) (node (lf 12027664485213765386246) (lf 747682759690207244) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123709958062288) (lf 7305649321597894688782) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 26939175854089) (lf 3408225) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695688749) (lf 1008900885000749100) (lf 62125695688749) (lf 62125695688749)) (node (lf 1663115) (lf 828752501791981604) (lf 1663115) (lf 1663115)) (node (lf 13282160193960349040712) (lf 129753378816036) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615985504407) (lf 94568940011564) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 7895990184446622285868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16174948553) (lf 7969624018563054534664) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695729) (lf 7969741127546529169444) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 10000343173) (lf 3293443) (lf 972885280242204740) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 16107044931) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 109964048269376) (lf 4362592303) (lf 4362592303)) (node (lf 778267) (lf 1044909888931430408) (lf 778267) (lf 778267))) (node (node (lf 9887797121270329483268) (lf 3506491) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130303739125925) (lf 7526983234382605828120) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 828747553117241358) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 134150351650836) (lf 1990891) (lf 1990891))) (node (node (lf 97316510998665) (lf 3162479) (lf 97316510998665) (lf 97316510998665)) (node (lf 62126769446929) (lf 900825489059938368) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912724033677) (lf 1071947981182058534) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 108863462883376) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900678) (lf 900806791724818462) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968418983) (lf 8265042159511796252716) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430134419) (lf 7674521149379438624776) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 8781532974780047196196) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 4764852231) (lf 3211535) (lf 1062963869859545168) (lf 4764852231)) (node (lf 819750800901554310) (lf 900805697045331984) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11806492703664705601592) (lf 131954818023496) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6510321741) (lf 118756651761676) (lf 6510321741) (lf 6510321741))) (node (node (lf 7526974222789667537028) (lf 3227975) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 7084369463003828371480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874249) (lf 738675561106538518) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 90170020102166) (lf 16443580645) (lf 16443580645))) (node (node (lf 14161207443) (lf 734170311808974864) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 6420241643651337650206) (lf 1466419) (lf 1466419)) (node (lf 14027382927) (lf 1071957876786708536) (lf 14027382927) (lf 14027382927)) (node (lf 16175177901) (lf 114362363281476) (lf 16175177901) (lf 16175177901))) (node (node (lf 10330573028832560988168) (lf 864786796906020910) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825655833) (lf 100067235512366) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151174) (lf 6125057697579801018376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679221) (lf 7969786164642314584102) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577896665) (lf 7969930285327948841008) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 12885450816) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 8265006135112823734324) (lf 417835) (lf 417835)) (node (lf 1777753) (lf 7969786148149640167432) (lf 1777753) (lf 1777753))) (node (node (lf 4899151881) (lf 3522847) (lf 4899151881) (lf 4899151881)) (node (lf 7046733833) (lf 98965710602256) (lf 7046733833) (lf 7046733833)) (node (lf 1613893) (lf 891797947497889800) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095537232) (lf 90169483231246) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 96217938911371) (lf 3490133) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458746023) (lf 774706007795662878) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906121) (lf 13959651408) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 8560226081394077073430) (lf 16577798375) (lf 16577798375))) (node (node (lf 47830433718291) (lf 900803493190197272) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702322573477) (lf 7896071241543333707806) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 1071975468972752984) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 130857453863016) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1089541) (lf 15906611389) (lf 1098979472739041336) (lf 1089541)) (node (lf 999903581552459926) (lf 13691805772) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559221) (lf 7896071254737473241142) (lf 12953559221) (lf 12953559221)) (node (lf 15101272265) (lf 8560181037701221892104) (lf 15101272265) (lf 15101272265))) (node (node (lf 9597722763) (lf 3359023) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 131951059927056) (lf 1417261) (lf 1417261)) (node (lf 14430052551) (lf 891797947766325260) (lf 14430052551) (lf 14430052551)) (node (lf 942183) (lf 7674674275065304383502) (lf 942183) (lf 942183))) (node (node (lf 44531361882121) (lf 3514795) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416622097) (lf 900815593455288366) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388872717) (lf 1044925283906158628) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 11006902308) (lf 16175145189) (lf 16175145189))) (node (node (lf 118209782161559) (lf 105564056289344) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508519) (lf 7084360466799689891884) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948497) (lf 81372987424776) (lf 16174948497) (lf 16174948497)) (node (lf 70926084153393) (lf 7969786163542802956324) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 8707800060372300988486) (lf 11074117765)) (node (lf 810742502000967812) (lf 6420151563962208682000) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228243487) (lf 8265105220901695832128) (lf 4228243487) (lf 4228243487)) (node (lf 1810643) (lf 6051198665889813790732) (lf 1810643) (lf 1810643))) (node (node (lf 95118293049483) (lf 3440961) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577765) (lf 7527046284777389129752) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453641) (lf 10403086356) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990819) (lf 6789140490831622602772) (lf 1990819) (lf 1990819))) (node (node (lf 792713258540826760) (lf 3482023) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783057) (lf 918844285615964232) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886822541) (lf 882802294390292528) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148749316948012) (lf 129754184122416) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 31337759301653) (lf 1080950779504255006) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 8265060173910305767468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852466197) (lf 96766150443016) (lf 7852466197) (lf 7852466197)) (node (lf 1085498367919390896) (lf 8560181053094384680996) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 9597689991) (lf 3440913) (lf 1044953869396541528) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 7084261372214724771856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691389105) (lf 123158993305676) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101304989) (lf 9396289548) (lf 15101304989) (lf 15101304989))) (node (node (lf 7527046286980976582788) (lf 3375433) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026184060943) (lf 7379562404179991855128) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 882790749182656534) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 114359276273686) (lf 15906676933) (lf 15906676933))) (node (node (lf 3556974613) (lf 900809545336029200) (lf 3556974613) (lf 3556974613)) (node (lf 16308936883) (lf 8264916051025648255006) (lf 16308936883) (lf 16308936883)) (node (lf 14966907023) (lf 936856485035114564) (lf 14966907023) (lf 14966907023)) (node (lf 15906480301) (lf 135253084520516) (lf 15906480301) (lf 15906480301))) (node (node (lf 119307280507029) (lf 819754099167117364) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543129) (lf 8265006131814288850990) (lf 4362543129) (lf 4362543129)) (node (lf 119311441748119) (lf 7305649318299359805448) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 8560118003799113007142) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 1335429) (lf 16577667257) (lf 8560262124484747264048) (lf 1335429)) (node (lf 990878240020267148) (lf 963880284506996808) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548459) (lf 7896107282434980642868) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 7305739390291907379208) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 84122371432581) (lf 3326245) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046897673) (lf 8855301925681393827856) (lf 7046897673) (lf 7046897673)) (node (lf 112713432342661) (lf 1071941932593037320) (lf 112713432342661) (lf 112713432342661)) (node (lf 12987084341976450662480) (lf 129751902421006) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 10671480967) (lf 3424599) (lf 10671480967) (lf 10671480967)) (node (lf 8781442908838841073806) (lf 918821195871780894) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262138234951729288) (lf 15973179502) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 91270471270436) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832447000599) (lf 1008895936929988632) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025317) (lf 8855355976573503766558) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396644407632368042000) (lf 1108013062084804712) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 70926084202601) (lf 135255903092846) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 4630585349) (lf 15839494332) (lf 891820486949388356) (lf 4630585349)) (node (lf 319523) (lf 1080981571400237142) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 112162400469046) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905540248) (lf 8707800026287440527368) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13624270987) (lf 3473717) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 810733705034629144) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 1071941932861472780) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 90169885884436) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090457605750792) (lf 3178857) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288702993) (lf 11678220334) (lf 3288702993) (lf 3288702993)) (node (lf 100344237589254090412032012) (lf 90170356400164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 114360350015526) (lf 1925227) (lf 1925227))) (node (node (lf 100615985488007) (lf 112160655638595) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 8855247897879028072492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556881) (lf 7305577260705321746440) (lf 123709085556881) (lf 123709085556881)) (node (lf 111225898279994892218925104) (lf 7969822192339821985828) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 8560262142076933308496) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 7895891089861657165840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 123158187999296) (lf 12819292335) (lf 12819292335)) (node (lf 1827019) (lf 6051207673089068548108) (lf 1827019) (lf 1827019))) (node (node (lf 112709673787525) (lf 3547567) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460010125) (lf 7527055291976643887128) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852101) (lf 828747553519894548) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852597349) (lf 9076536755975767752724) (lf 7852597349) (lf 7852597349))) (node (node (lf 936845489248256136) (lf 3277175) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 132504104607917) (lf 13423050824) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132620) (lf 1071953478740197424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 107764488110136) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 48932092846103) (lf 864785697394393132) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651826838) (lf 8855401020266358947884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262711205908) (lf 114358336749576) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16577896691) (lf 9076770951952484466724) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134610055) (lf 3162391) (lf 10134610055) (lf 10134610055)) (node (lf 7046750245) (lf 7084324422609508073488) (lf 7046750245) (lf 7046750245)) (node (lf 106115624304824) (lf 131955757547606) (lf 106115624304824) (lf 106115624304824)) (node (lf 1826911) (lf 8560027917512914272268) (lf 1826911) (lf 1826911))) (node (node (lf 9961376916589078724614) (lf 3391821) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318524510375) (lf 8855301930079440338968) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668906183) (lf 1044920335768289302) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369543845) (lf 7231862349700968775702) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321931657349) (lf 1008895936393117712) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 7895990176750040891422) (lf 1482805) (lf 1482805)) (node (lf 1071971074081079438) (lf 1098986071620747332) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129856897071) (lf 127556637229126) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715094446217) (lf 1008905283517022260) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526455) (lf 109962840309806) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415255) (lf 6494001586253917896712) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 891803994274971686) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335431) (lf 15638143161) (lf 7969876246530466807864) (lf 1335431)) (node (lf 10551816850382935736334) (lf 13423370312) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564827) (lf 112162266251316) (lf 1564827) (lf 1564827)) (node (lf 5973286937) (lf 828737106817253384) (lf 5973286937) (lf 5973286937))) (node (node (lf 684626317392527492) (lf 3424553) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154485291) (lf 8265042144118633463824) (lf 3154485291) (lf 3154485291)) (node (lf 1026930679425286276) (lf 698139315498287116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976714764496) (lf 6125057700878335901710) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1187857) (lf 3359067) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 819749700650844204) (lf 1450033) (lf 1450033)) (node (lf 1679563) (lf 747687708499165220) (lf 1679563) (lf 1679563)) (node (lf 15503777959) (lf 108862657576996) (lf 15503777959) (lf 15503777959))) (node (node (lf 87421443301523) (lf 10201096216) (lf 87421443301523) (lf 87421443301523)) (node (lf 6936804533563976614036) (lf 123155906297886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206733) (lf 5460866824533992112136) (lf 15101206733) (lf 15101206733)) (node (lf 70926084202545) (lf 16509829238) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 936856483223175236) (lf 2483200005)) (node (lf 1466531) (lf 15033720928) (lf 1466531) (lf 1466531)) (node (lf 1548461) (lf 7527172407557188288576) (lf 1548461) (lf 1548461)) (node (lf 1007709) (lf 8781623031379431981064) (lf 1007709) (lf 1007709))) (node (node (lf 42332338626571) (lf 3408183) (lf 42332338626571) (lf 42332338626571)) (node (lf 90673421238059478307651596) (lf 1008892088639291416) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466154191170060422) (lf 10403037198) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 108861583835156) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059469) (lf 3309929) (lf 114908697059469) (lf 114908697059469)) (node (lf 62125695672337) (lf 1008905283047260212) (lf 62125695672337) (lf 62125695672337)) (node (lf 100344827939109294114897932) (lf 891803996086911014) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 135251071254566) (lf 15906726059) (lf 15906726059))) (node (node (lf 6715326495144419672198) (lf 1335452) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 7896071249239915102252) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609772716176) (lf 9002677715489687502856) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074449) (lf 7305793448880598712356) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 2617319431) (lf 3195149) (lf 8707908152260916215888) (lf 2617319431)) (node (lf 100617059360903) (lf 774704907478728720) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 8265105225299742343240) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 101164465455116) (lf 1663131) (lf 1663131))) (node (node (lf 95118293049477) (lf 3293509) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 7084360455804573614104) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166948361) (lf 1044920335634071572) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 8560181044298291658772) (lf 7852564549) (lf 7852564549))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 13691486284) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16040730827) (lf 891813891691561016) (lf 16040730827) (lf 16040730827)) (node (lf 16175177957) (lf 127555697705016) (lf 16175177957) (lf 16175177957))) (node (node (lf 48932092846089) (lf 963877534184423468) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655861) (lf 131952938975276) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254343) (lf 130851011411976) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 1044925282094219300) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13355901063) (lf 3424537) (lf 13355901063) (lf 13355901063)) (node (lf 3825524745) (lf 8855211853688846254096) (lf 3825524745) (lf 3825524745)) (node (lf 565315) (lf 698139315229851656) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 7674674273965792755724) (lf 15101321431) (lf 15101321431))) (node (node (lf 96216999387275) (lf 3539277) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 109961363914776) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035269) (lf 11141341222) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986815079) (lf 7674593214670058078230) (lf 7986815079) (lf 7986815079))) (node (node (lf 6641530511650192507012) (lf 10939924496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864341) (lf 7084360459103108497438) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 972886381565771846) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 127557308317776) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 972861642219094152) (lf 1080963977066709046) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416622745) (lf 8855401021365870575662) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 7674593206973476683784) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798700558169410289718) (lf 8560262118987189125158) (lf 13798700558169410289718) (lf 13798700558169410289718)))))) (node (node (node (node (node (lf 155653) (lf 16577650871) (lf 7969876242132420296752) (lf 155653)) (node (lf 1286299) (lf 1008911880586788928) (lf 1286299) (lf 1286299)) (node (lf 499755) (lf 100067638165556) (lf 499755) (lf 499755)) (node (lf 9076770979996205891734) (lf 7231916385199915925512) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1677860873) (lf 3440927) (lf 1677860873) (lf 1677860873)) (node (lf 7046832165) (lf 95667175669776) (lf 7046832165) (lf 7046832165)) (node (lf 1630403) (lf 792718755695558664) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 8707800028486463782924) (lf 1826975) (lf 1826975))) (node (node (lf 96217938927759) (lf 3391829) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971431) (lf 8855446045267516456984) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668971721) (lf 13154345028) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 7674728322658879438870) (lf 7986798663) (lf 7986798663))) (node (node (lf 810733705035423876) (lf 107212853936152) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 93091568025198314593222676) (lf 7379517371482252951582) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750395921) (lf 1107999867945271376) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911023) (lf 127557845188696) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335443) (lf 135255501242552) (lf 8560226100085774745656) (lf 1335443)) (node (lf 105014031999119) (lf 1080976068271767619) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575925) (lf 131953475846196) (lf 4362575925) (lf 4362575925)) (node (lf 14564384969) (lf 882780302345797640) (lf 14564384969) (lf 14564384969))) (node (node (lf 900803498022609028) (lf 3457325) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11745452171) (lf 112159850332176) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 792718755963994124) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123709823844560) (lf 8560027918612425900046) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 44531361898505) (lf 3440993) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477615) (lf 1080958479038808108) (lf 4362477615) (lf 4362477615)) (node (lf 1679437) (lf 882795697320525860) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 130852890460196) (lf 16175145191) (lf 16175145191))) (node (node (lf 118208171548823) (lf 95668451639342) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 8264925065921484406828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027399313) (lf 8559919828922833928200) (lf 14027399313) (lf 14027399313)) (node (lf 70926084186193) (lf 8560036937906308562980) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 1062957272789778500) (lf 11074084997)) (node (lf 99517413499013) (lf 16107724912) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 8265060184905422045248) (lf 4362592287) (lf 4362592287)) (node (lf 680011) (lf 6493893502061884063756) (lf 680011) (lf 680011))) (node (node (lf 86321394720907) (lf 3350935) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125901) (lf 7895918115857467949080) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 882790748645785614) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 135249863294996) (lf 1925315) (lf 1925315))) (node (node (lf 114908697043081) (lf 3244399) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751783085) (lf 918839887569453120) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323533) (lf 1107976778201088038) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 114361021104176) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7896026205551422750854) (lf 900806791725080606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 8855337969871575646252) (lf 105015642742935) (lf 105015642742935)) (node (lf 1089988771729391762) (lf 8559964864919107715080) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132506789224625) (lf 9076680879959936892964) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2617434119) (lf 3244303) (lf 1071971069114302544) (lf 2617434119)) (node (lf 1035927981531652258) (lf 10470162448) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11806492703664705601584) (lf 8855401037858544992332) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 761933) (lf 127552744914956) (lf 761933) (lf 761933))) (node (node (lf 7527046280383705464964) (lf 3260743) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 7379517368183718068248) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 747682760361295894) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 101165136543766) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161436819) (lf 89620667826192) (lf 14161436819) (lf 14161436819)) (node (lf 3691421747) (lf 6715389548831227346974) (lf 3691421747) (lf 3691421747)) (node (lf 16040845521) (lf 1107986673805738040) (lf 16040845521) (lf 16040845521)) (node (lf 132507057627309) (lf 118760409858116) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330573028832560971784) (lf 918829992434565166) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543157) (lf 7379562416274619760686) (lf 4362543157) (lf 4362543157)) (node (lf 103366625961301253300994070) (lf 6493992579054663139336) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1675403390463279156) (lf 8560081975002093977638) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 1106053) (lf 16577896633) (lf 8560226095687728234544) (lf 1106053)) (node (lf 103914386137229) (lf 13087801408) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558540946620442) (lf 8855301945472603127860) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288983) (lf 8560081958509419560968) (lf 6510288983) (lf 6510288983))) (node (node (lf 79791760533807327459983364) (lf 3178789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3825606665) (lf 7084369458605781860368) (lf 3825606665) (lf 3825606665)) (node (lf 5167980613) (lf 936833943771676680) (lf 5167980613) (lf 5167980613)) (node (lf 12986944728738600517712) (lf 91268994875406) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10671480971) (lf 3539285) (lf 10671480971) (lf 10671480971)) (node (lf 131403384938639) (lf 783713207050420254) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769540) (lf 14496784472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 8707800033984021921814) (lf 15638257863) (lf 15638257863))) (node (node (lf 17044108140551) (lf 918817891968114712) (lf 17044108140551) (lf 17044108140551)) (node (lf 134702322573461) (lf 105563719991326) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843385361) (lf 1098997066737025112) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926084202605) (lf 135255500439656) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 872488965) (lf 16376496348) (lf 7674737355146901635140) (lf 872488965)) (node (lf 999903581552459918) (lf 1008923977362178134) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559213) (lf 105565330604086) (lf 12953559213) (lf 12953559213)) (node (lf 123709622395033) (lf 891787501600555016) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 11476770955) (lf 3506479) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 711654513232298008) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503794375) (lf 936833944040112140) (lf 15503794375) (lf 15503794375)) (node (lf 843811) (lf 828740405352136718) (lf 843811) (lf 843811))) (node (node (lf 44533509398541) (lf 3539297) (lf 44533509398541) (lf 44533509398541)) (node (lf 62126769446959) (lf 918829991964803118) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928820162573) (lf 1071946881670430756) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 96768163708966) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615985488019) (lf 109962102800456) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 7379508371979579588652) (lf 65424633159703) (lf 65424633159703)) (node (lf 132505178579145) (lf 6051198663690790535176) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129454063665) (lf 8560081973902582349860) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 936857582734803014) (lf 13221601413)) (node (lf 1026919682631049378) (lf 7084234350616960499728) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575607) (lf 8855401031261475225664) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 7674512144379207122956) (lf 1810635) (lf 1810635))) (node (node (lf 112710479093899) (lf 3473729) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915728511117) (lf 8855211858086892765208) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745223) (lf 738675560972320788) (lf 57730333745223) (lf 57730333745223)) (node (lf 8929278100447367282850) (lf 7969732111551181389844) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936828446616682632) (lf 3178869) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 132504104607919) (lf 963880281889751112) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898132676) (lf 891809493645049904) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429734148748914294828) (lf 130853695766576) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 48929945346069) (lf 10940039198) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 8855355984270085161004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852302357) (lf 101164197019656) (lf 7852302357) (lf 7852302357)) (node (lf 1085498367650955440) (lf 891802894763343908) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 1062968267906056280) (lf 10134560903)) (node (lf 3288653861) (lf 7526983229984559317008) (lf 3288653861) (lf 3288653861)) (node (lf 106115557171377) (lf 131955086458956) (lf 106115557171377) (lf 106115557171377)) (node (lf 1810637) (lf 6789140486433576091660) (lf 1810637) (lf 1810637))) (node (node (lf 1171471) (lf 3424585) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 7527136356769936703512) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 891797948437413910) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 118757322850326) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321931657363) (lf 900827137522073616) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 8855211861385427648542) (lf 12282388627) (lf 12282388627)) (node (lf 16040648847) (lf 972885282054144068) (lf 16040648847) (lf 16040648847)) (node (lf 8855504637150434525356) (lf 13154385988) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 101715094462601) (lf 878301994975412276) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 8855301942174068244526) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610110881991) (lf 7969732104954111623176) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007221) (lf 828753599491670054) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 1597573) (lf 16443580633) (lf 8707836077074692112432) (lf 1597573)) (node (lf 990895282651873428) (lf 1008916278633300040) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548443) (lf 8265042163909842763828) (lf 1548443) (lf 1548443)) (node (lf 53332287348761) (lf 7674674271766769500168) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 110510650499205) (lf 3211559) (lf 110510650499205) (lf 110510650499205)) (node (lf 10920940892388130586632) (lf 105562780467216) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 1026932878649893058) (lf 1098963530357309448) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 12987084341976316444752) (lf 130851414065166) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 11745222791) (lf 3490135) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959783715651726) (lf 10604478494) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262142083443769480) (lf 16375832692) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 96768029491236) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447049751) (lf 1008913529116033048) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 112160789856286) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716465226405969936) (lf 1108016360619688046) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856913489) (lf 15972958318) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1409392645) (lf 134156258083004) (lf 7969930296323065118788) (lf 1409392645)) (node (lf 1351843) (lf 14362001475) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 117659958689846) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 936823497874341896) (lf 778333) (lf 778333))) (node (node (lf 7453250302387237781643) (lf 3506485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 819740904289386520) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503909063) (lf 1107970729880502284) (lf 15503909063) (lf 15503909063)) (node (lf 1990885) (lf 96766955749396) (lf 1990885) (lf 1990885))) (node (node (lf 10035389090457605734408) (lf 3211625) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7583703085) (lf 900818891990171700) (lf 7583703085) (lf 7583703085)) (node (lf 100344827885064449117683724) (lf 792724804284579878) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 118758396592166) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532423) (lf 117658213859395) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 98967589650476) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178579089) (lf 7674512142180183867400) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107241) (lf 8560118002699601379364) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1105927) (lf 3227913) (lf 8707836094666878156880) (lf 1105927)) (node (lf 1368103) (lf 8855121781696298680336) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 131954281152576) (lf 12819292319) (lf 12819292319)) (node (lf 1826971) (lf 90169349013516) (lf 1826971) (lf 1826971))) (node (node (lf 95118293082253) (lf 3178821) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884133) (lf 7895990173451506008088) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874309) (lf 882790749048438804) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 7674674278363839266836) (lf 7047258181) (lf 7047258181))) (node (node (lf 936845489248239752) (lf 3309943) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132503030833297) (lf 963882480913006668) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707854107422429315212) (lf 1098975076504469552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 108863999754296) (lf 15906726093) (lf 15906726093))) (node (node (lf 31337759285257) (lf 900827139401121836) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 117659287601196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308436063285182484) (lf 118756383326216) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 16443662547) (lf 972867688056160292) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11208351879) (lf 3277079) (lf 11208351879) (lf 11208351879)) (node (lf 3825606695) (lf 7379472327789397770256) (lf 3825606695) (lf 3825606695)) (node (lf 106115624304816) (lf 131956428636256) (lf 106115624304816) (lf 106115624304816)) (node (lf 6510338135) (lf 9076536751577721241612) (lf 6510338135) (lf 6510338135))) (node (node (lf 9961448974183116652550) (lf 3440973) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510351) (lf 105563317338136) (lf 97318524510351) (lf 97318524510351)) (node (lf 119310502125705) (lf 1071941933532561430) (lf 119310502125705) (lf 119310502125705)) (node (lf 9003074085041038983332) (lf 8560027923010472411158) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516339658901) (lf 1008885487811190800) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987412501) (lf 8264925058224903012382) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071978771065159822) (lf 1107993270875504708) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13503521126143666995246) (lf 135253218738246) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 119307280490633) (lf 12080930868) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416639129) (lf 7896125293534955274286) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 6789149491433807593480) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684411689229664342) (lf 7969930279830390702118) (lf 1684411689229664342) (lf 1684411689229664342))))) (node (node (node (node (lf 1597575) (lf 135256306680024) (lf 8560172056890246201400) (lf 1597575)) (node (lf 10551960965571011592206) (lf 963882476215304259) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466539) (lf 8855401024664405458996) (lf 1466539) (lf 1466539)) (node (lf 53332287234073) (lf 7305793433487435923464) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 7379382255801213173892) (lf 3457321) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251147) (lf 8855337954478412857360) (lf 3020251147) (lf 3020251147)) (node (lf 1026932878448541828) (lf 698140415009931276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976714764496) (lf 6493992582353198022670) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9346855575561) (lf 3440987) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719405) (lf 864785696924631084) (lf 3288719405) (lf 3288719405)) (node (lf 15772262603) (lf 747687706351681572) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 114360215797796) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615582834835) (lf 13087473688) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 131951999451166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948557) (lf 76974940848136) (lf 16174948557) (lf 16174948557)) (node (lf 62129856716849) (lf 6494001601647080685604) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 4630683653) (lf 3195139) (lf 8560262135479863541828) (lf 4630683653)) (node (lf 1351717) (lf 15033172035) (lf 1351717) (lf 1351717)) (node (lf 1548445) (lf 7896107289032050409536) (lf 1548445) (lf 1548445)) (node (lf 778323) (lf 9002983960264349253640) (lf 778323) (lf 778323))) (node (node (lf 42334217707533) (lf 3424567) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 10470227992) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1646665) (lf 738675560569667598) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 114359142055956) (lf 1990887) (lf 1990887))) (node (node (lf 97316511015049) (lf 3195245) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477585) (lf 1080962877085319220) (lf 4362477585) (lf 4362477585)) (node (lf 114912724082885) (lf 936839992360697894) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 11141120038) (lf 16040943819) (lf 16040943819))) (node (node (lf 7895918115861830975622) (lf 1278019) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 8265006130714777223212) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 82472499068936) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 7969876235535350530084) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4764803079) (lf 3244301) (lf 8781695128555888640080) (lf 4764803079)) (node (lf 127005875364007) (lf 783712106733486096) (lf 127005875364007) (lf 127005875364007)) (node (lf 70922862534705) (lf 8855401035659521736776) (lf 70922862534705) (lf 70922862534705)) (node (lf 999920077649821850) (lf 107761535320076) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 112710479093893) (lf 3342661) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 7896017195049270280216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 1071941933398343700) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 8560226080294565445652) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 14362574934) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14027415695) (lf 936849887965347896) (lf 14027415695) (lf 14027415695)) (node (lf 132507057823949) (lf 135252279214136) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10330428896601853558792) (lf 1080971124496269356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 7896017207143898185774) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106488855) (lf 134149546344456) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 9003074047650059616292) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13356032135) (lf 3490073) (lf 13356032135) (lf 13356032135)) (node (lf 7046897703) (lf 94567664025616) (lf 7046897703) (lf 7046897703)) (node (lf 581699) (lf 698140414741495816) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 7305793435686459179020) (lf 1843423) (lf 1843423))) (node (node (lf 9731956875) (lf 3178833) (lf 9731956875) (lf 9731956875)) (node (lf 105015240155279) (lf 7896125281440327368728) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455598217) (lf 11812429872) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 8560036930209727168534) (lf 7047274567) (lf 7047274567))) (node (node (lf 702645114753925252) (lf 9664225296) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 64324987297813) (lf 7379508364282998194206) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 1044943975603830854) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 129756331606096) (lf 16175194343) (lf 16175194343))) (node (node (lf 972878684850667668) (lf 12215148598) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953526425) (lf 117659421818926) (lf 12953526425) (lf 12953526425)) (node (lf 135804116066455) (lf 7969741112153366380552) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 972868787567788070) (lf 16577880279) (lf 16577880279)))))) (node (node (node (node (node (lf 90119) (lf 1112522164304265398) (lf 882802292578353200) (lf 90119)) (node (lf 1302683) (lf 1008913531800387648) (lf 1302683) (lf 1302683)) (node (lf 516139) (lf 7527136372163099492404) (lf 516139) (lf 516139)) (node (lf 9076798002144061472918) (lf 7305703361494888349704) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 40133852274697) (lf 3473695) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825508361) (lf 7379508356586416799760) (lf 3825508361) (lf 3825508361)) (node (lf 1663171) (lf 828747552714588168) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 936825696897597452) (lf 1843297) (lf 1843297))) (node (node (lf 10671497359) (lf 3424597) (lf 10671497359) (lf 10671497359)) (node (lf 131403384971407) (lf 123155503644696) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311039013001) (lf 13288824902) (lf 119311039013001) (lf 119311039013001)) (node (lf 6912794663) (lf 8560172038198548529174) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 810737553325326360) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 100066161770526) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418129) (lf 114359612211280) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080995317913796782) (lf 135254426697816) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 1597587) (lf 134155989614776) (lf 972878683172438072) (lf 1597587)) (node (lf 855771350710796430) (lf 1080976073842098252) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 7379562420672666271798) (lf 4362575917) (lf 4362575917)) (node (lf 119311441666201) (lf 7674737322161552801800) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 1138699) (lf 3506477) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 117657408552976) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 828747552983023628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 6789194530728616263694) (lf 843877) (lf 843877))) (node (node (lf 44533509398543) (lf 3473761) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288719377) (lf 11544002604) (lf 3288719377) (lf 3288719377)) (node (lf 44535388921925) (lf 891802896575283236) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404873) (lf 134151425392676) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 100615582834823) (lf 98966986522676) (lf 100615582834823) (lf 100615582834823)) (node (lf 1499191) (lf 8855220876281263800364) (lf 1499191) (lf 1499191)) (node (lf 16175079633) (lf 6493893499862860808200) (lf 16175079633) (lf 16175079633)) (node (lf 62129722499121) (lf 747687706687225892) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 7969930297422576746566) (lf 13221568645)) (node (lf 125906229502117) (lf 702645114417381392) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 8855355995265201438784) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608356753915930) (lf 7674485122781442850828) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95117487743115) (lf 3375425) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511141) (lf 8855148807692109463576) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933703852103) (lf 1044920335231418382) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925283) (lf 9933160468) (lf 1925283) (lf 1925283))) (node (node (lf 114910844559501) (lf 3285391) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524526737) (lf 1008911880117026880) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306960629957) (lf 91269868027942) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429734148749317144620) (lf 118759067680816) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1253401) (lf 918821190502998046) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 109962706092076) (lf 135802505322663) (lf 135802505322663)) (node (lf 7852466245) (lf 90169080578056) (lf 7852466245) (lf 7852466245)) (node (lf 1085498367919587536) (lf 882795695508586532) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 4764917767) (lf 3375377) (lf 8707908156658962727000) (lf 4764917767)) (node (lf 1035923583015338118) (lf 6346391609265000529936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11806492703664705568816) (lf 117661435084876) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15101305037) (lf 129751768203276) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046286980976582794) (lf 3293511) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941189316623) (lf 7896026202248525037592) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135164195684672269221896) (lf 792718756635082774) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 107762206408726) (lf 15638241445) (lf 15638241445))) (node (node (lf 7748434236364146507923) (lf 774708755769425936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 7084324430306089467934) (lf 12282405043) (lf 12282405043)) (node (lf 16040730767) (lf 101165472677944) (lf 16040730767) (lf 16040730767)) (node (lf 15906676941) (lf 127556503011396) (lf 15906676941) (lf 15906676941))) (node (node (lf 84122774184073) (lf 11678277678) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 7527136368864564609070) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151126) (lf 6789140484234552836104) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007283) (lf 792724802472640550) (lf 2007283) (lf 2007283))))) (node (node (node (node (lf 1138821) (lf 16577798361) (lf 8707800048277673082928) (lf 1138821)) (node (lf 121506572181645) (lf 918844288233209928) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564861) (lf 105565196386356) (lf 1564861) (lf 1564861)) (node (lf 5973401673) (lf 792708309798223880) (lf 5973401673) (lf 5973401673))) (node (node (lf 84122371432583) (lf 3195173) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046897713) (lf 8855256889685120040976) (lf 7046897713) (lf 7046897713)) (node (lf 97926681079912863791333380) (lf 972862740790706184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12987084341976450695256) (lf 96766553096206) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 11745222795) (lf 3359063) (lf 11745222795) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 819742004069449758) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7969930299079227113608) (lf 15570526312) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 936831194455736342) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650343447) (lf 918841536568459288) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447589) (lf 7896107270340352737310) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192721) (lf 118755846742104) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 15570305128) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1409359877) (lf 16376496316) (lf 7969885260326791331908) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 1080981569252753494) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559197) (lf 7896107283534492270646) (lf 12953559197) (lf 12953559197)) (node (lf 15101272217) (lf 7969930263337716285448) (lf 15101272217) (lf 15101272217))) (node (node (lf 13624254603) (lf 3391797) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 774704908015599640) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512007) (lf 972862741059141644) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 82473304375316) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398537) (lf 3195235) (lf 44533509398537) (lf 44533509398537)) (node (lf 62125695688721) (lf 1008901984512376878) (lf 62125695688721) (lf 62125695688721)) (node (lf 59928551661581) (lf 1098968479434702884) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 101166210285606) (lf 16175145161) (lf 16175145161))) (node (node (lf 118208171532435) (lf 109964250284104) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 7527082324569524437036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912724066449) (lf 6789068426640514777096) (lf 114912724066449) (lf 114912724066449)) (node (lf 70926083956785) (lf 792723702961012772) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 972886379753832518) (lf 11074183301)) (node (lf 1026915284114751620) (lf 7379382255796850196496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575599) (lf 117660629778496) (lf 12953575599) (lf 12953575599)) (node (lf 1810587) (lf 7969660049559096819724) (lf 1810587) (lf 1810587))) (node (node (lf 86321394720901) (lf 3506497) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304812916909) (lf 94568200896536) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933166964745) (lf 747682760227078164) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 8707601874500905631764) (lf 1876069) (lf 1876069))) (node (node (lf 7674638247921714299016) (lf 3211639) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132503030849681) (lf 1008916278163537992) (lf 132503030849681) (lf 132503030849681)) (node (lf 8117504253868195217548) (lf 972874286937866288) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177963) (lf 135251742343216) (lf 16175177963) (lf 16175177963))) (node (node (lf 31337759301641) (lf 10603749406) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 112161729380396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262711205956) (lf 107761266884616) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1085497268139327664) (lf 8560262117887677497380) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 11208302727) (lf 3490065) (lf 1098997064925085784) (lf 11208302727)) (node (lf 3825524773) (lf 86871082516496) (lf 3825524773) (lf 3825524773)) (node (lf 869299194305118384) (lf 8855446079352376918102) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832738461) (lf 7231862344203410636812) (lf 14832738461) (lf 14832738461))) (node (node (lf 25839664226311) (lf 3457353) (lf 25839664226311) (lf 25839664226311)) (node (lf 91277957943850287122169894) (lf 7896071238244798824472) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035271) (lf 936833944711200790) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 135249997512726) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190675) (lf 918841536031588368) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308953267) (lf 94568603549726) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065159878) (lf 1044942876092203076) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1957999) (lf 114362497499206) (lf 1957999) (lf 1957999))) (node (node (lf 119307280507017) (lf 864790095440904244) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639157) (lf 105564793733166) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 8560027915313891016712) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 7969876236634862157862) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1138823) (lf 16443580601) (lf 972874285125926960) (lf 1138823)) (node (lf 990895282651873420) (lf 1080973874818842696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564851) (lf 109963242962996) (lf 1564851) (lf 1564851)) (node (lf 6510288969) (lf 7969822176946659196936) (lf 6510288969) (lf 6510288969))) (node (node (lf 110511187370117) (lf 3227943) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920940896786848186376) (lf 7527172381168909221904) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 918844288368394372) (lf 1107970729612066824) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025179345) (lf 135249460641806) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11745353871) (lf 3539287) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715618958) (lf 783720903631814700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443753096) (lf 16510050422) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781959) (lf 101166076067876) (lf 16577781959) (lf 16577781959))) (node (node (lf 84023517546404981246148614) (lf 1080947480969371672) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 8855401012569777553438) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716473473078722576) (lf 135250333139062) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856913457) (lf 135256305746036) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 2483134469) (lf 70926084087873) (lf 8560226106682844512324) (lf 2483134469)) (node (lf 1368227) (lf 14362894422) (lf 1368227) (lf 1368227)) (node (lf 1548469) (lf 123157516910646) (lf 1548469) (lf 1548469)) (node (lf 761939) (lf 8560262102494514708488) (lf 761939) (lf 761939))) (node (node (lf 1155085) (lf 3522869) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 864776900563173400) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430036103) (lf 85221547442188) (lf 14430036103) (lf 14430036103)) (node (lf 1876163) (lf 101165002326036) (lf 1876163) (lf 1876163))) (node (node (lf 79724190736521) (lf 3228009) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416605713) (lf 918833290499686452) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114947084) (lf 828753601303609382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 127554489745446) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782210711) (lf 131951865233475) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 100067101294636) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178546321) (lf 7969660047360073564168) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107217) (lf 9002839860469435924516) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 8781623070961850581072) (lf 1006706695)) (node (lf 3691372583) (lf 83572547584016) (lf 3691372583) (lf 3691372583)) (node (lf 12819226783) (lf 8855355999663247949896) (lf 12819226783) (lf 12819226783)) (node (lf 1728715) (lf 91268860657676) (lf 1728715) (lf 1728715))) (node (node (lf 112710479126669) (lf 3195205) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 8855220865286147522584) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 891797948303196180) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 7674728321559367811092) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 1008918477186793548) (lf 132504104607889) (lf 132504104607889)) (node (lf 8707854109071898083468) (lf 1107982275759226928) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726061) (lf 114361557975096) (lf 15906726061) (lf 15906726061))) (node (node (lf 48929945329673) (lf 918828892922937388) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515577) (lf 8855446056262632734764) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711091220) (lf 127552476479496) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16443662515) (lf 8781695104366632828964) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 13355835527) (lf 13355835527)) (node (lf 3288653833) (lf 7527046280379342618640) (lf 3288653833) (lf 3288653833)) (node (lf 106115624272048) (lf 698134917183275016) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510338079) (lf 7674638245168773726220) (lf 6510338079) (lf 6510338079))) (node (node (lf 9961448981879765196806) (lf 3457357) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 105015240155303) (lf 7896107267041817853976) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147913) (lf 1107970730551590934) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 8781388851895389683734) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 1008913528579162128) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638464533) (lf 95668115193886) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065127054) (lf 107762542444612) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1648378493627318318) (lf 13288603718) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 119309428007049) (lf 13087703092) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703129) (lf 8265060175009817395246) (lf 106115288703129) (lf 106115288703129)) (node (lf 118211661586583) (lf 7231871349203642138632) (lf 118211661586583) (lf 118211661586583)) (node (lf 1684411689229533238) (lf 8560226090190170095654) (lf 1684411689229533238) (lf 1684411689229533238))))) (node (node (node (node (lf 1204363) (lf 135256306679992) (lf 882806690624864312) (lf 1204363)) (node (lf 10551960982613777399830) (lf 963882483530252364) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466523) (lf 117659824472116) (lf 1466523) (lf 1466523)) (node (lf 12691792317210438467608) (lf 7674728314962298044424) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 900799099506311300) (lf 3375405) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 109960827043856) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 10403020812) (lf 1630279) (lf 1630279)) (node (lf 123709958095064) (lf 6789140487533087719438) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 26939175854093) (lf 3318163) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622125) (lf 918828892453175340) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980235) (lf 792723704772952100) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 118758262374436) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879251) (lf 86871888125982) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 7084333445201925619756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432081) (lf 6493884492663606050824) (lf 14027432081) (lf 14027432081)) (node (lf 70926084186217) (lf 6789149506826970382372) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 8707836088069808390212) (lf 4630814725)) (node (lf 3557138469) (lf 15033983072) (lf 3557138469) (lf 3557138469)) (node (lf 1564735) (lf 8265042170506912530496) (lf 1564735) (lf 1564735)) (node (lf 778315) (lf 972852294893371400) (lf 778315) (lf 778315))) (node (node (lf 9887797105876965343236) (lf 3359035) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390292645) (lf 6641539518842936737816) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453701) (lf 747682759824424974) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 118757188632596) (lf 1892547) (lf 1892547))) (node (node (lf 114908697059465) (lf 3309933) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583834161) (lf 12080873524) (lf 7583834161) (lf 7583834161)) (node (lf 112713566560397) (lf 972868789379727398) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 101166881374256) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551489900690) (lf 1597596) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 8855301941074556616748) (lf 135802102669463) (lf 135802102669463)) (node (lf 712787) (lf 7231799291609604079624) (lf 712787) (lf 712787)) (node (lf 132507057856721) (lf 8560172045895129923620) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1543626759) (lf 3293453) (lf 1044949471350030416) (lf 1543626759)) (node (lf 127005338427527) (lf 810733704497758224) (lf 127005338427527) (lf 127005338427527)) (node (lf 11806208975238779568176) (lf 117661166649416) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810525) (lf 108861046964236) (lf 1810525) (lf 1810525))) (node (node (lf 112711552966797) (lf 3162439) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 8855247886883911794712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333810761) (lf 1098963531162615828) (lf 57730333810761) (lf 57730333810761)) (node (lf 6778560549) (lf 936830094944108564) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564880016) (lf 15033663584) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14966988999) (lf 972878684984377400) (lf 14966988999) (lf 14966988999)) (node (lf 132507057823917) (lf 12349079608) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330573011789929414664) (lf 11544059948) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543159) (lf 8264952088618760306734) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254295) (lf 135249057988616) (lf 65426915254295) (lf 65426915254295)) (node (lf 1108019665060905138) (lf 6789194543922755797030) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 7305658333200028598407) (lf 3522841) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046750217) (lf 7084333429808762830864) (lf 7046750217) (lf 7046750217)) (node (lf 614467) (lf 10402988040) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 7969876222341210996748) (lf 15101321375) (lf 15101321375))) (node (node (lf 87420906365063) (lf 3211601) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458762415) (lf 8855355973274968883224) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107668906181) (lf 12349300792) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 7305739397988488773654) (lf 7047274535) (lf 7047274535))) (node (node (lf 810733705035423890) (lf 13087408144) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93089501971846011145191444) (lf 7896017198347805163550) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843418185) (lf 1071965573368102982) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 134154378182736) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 972878684850667656) (lf 13087719478) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495992472) (lf 123156980039726) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061571270) (lf 8560036922513145774088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 1044926381605847078) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 155659) (lf 16577896681) (lf 891809491833110576) (lf 155659)) (node (lf 1269907) (lf 12886237248) (lf 1269907) (lf 1269907)) (node (lf 1007679) (lf 7896071253637961613364) (lf 1007679) (lf 1007679)) (node (lf 9076798001593970114710) (lf 7674638242969750470664) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 4899086345) (lf 3490079) (lf 4899086345) (lf 4899086345)) (node (lf 7046897701) (lf 8855247882485865283600) (lf 7046897701) (lf 7046897701)) (node (lf 1728707) (lf 882790748243132424) (lf 1728707) (lf 1728707)) (node (lf 70925010280529) (lf 8560262104693537964044) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 11745239183) (lf 3473749) (lf 11745239183) (lf 11745239183)) (node (lf 105015105872015) (lf 131951596797976) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107132035209) (lf 13959913552) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 7674737329858134196246) (lf 16040927463) (lf 16040927463))) (node (node (lf 17044108140563) (lf 864780748853870616) (lf 17044108140563) (lf 17044108140563)) (node (lf 99517816152213) (lf 7379562407478526738462) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 1044953871208480856) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 14496563288) (lf 1974385) (lf 1974385)))) (node (node (node (lf 7158066364012550996100) (lf 16443613373) (lf 1044936277210497080) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 13690830915) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 7527136373262611120182) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 7969885227341442498568) (lf 14564384921) (lf 14564384921))) (node (node (lf 1006739467) (lf 3522861) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 123154966773776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 882790748511567884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 876645) (lf 7674638246268285353998) (lf 876645) (lf 876645))) (node (node (lf 26939175837705) (lf 3490145) (lf 26939175837705) (lf 26939175837705)) (node (lf 7583703087) (lf 864786796436258862) (lf 7583703087) (lf 7583703087)) (node (lf 59928820162629) (lf 972867689868099620) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 135250937036836) (lf 15638257865) (lf 15638257865))) (node (node (lf 118207768879239) (lf 107214598799414) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772698647) (lf 95669054717996) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206673) (lf 7674485120582419595272) (lf 15101206673) (lf 15101206673)) (node (lf 70926084153425) (lf 6789194542823244169252) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 8560226107782356140102) (lf 10000375941)) (node (lf 125906229436549) (lf 6346364587667236257808) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309023) (lf 112163071557696) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 81373255860236) (lf 1827037) (lf 1827037))) (node (node (lf 112709673787531) (lf 3408193) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390243469) (lf 86871619387416) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874311) (lf 1071941932995690510) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 6493992585651732906004) (lf 1990851) (lf 1990851))) (node (node (lf 114910844559497) (lf 3457393) (lf 114910844559497) (lf 114910844559497)) (node (lf 132503030849709) (lf 12886179904) (lf 132503030849709) (lf 132503030849709)) (node (lf 121509793800333) (lf 828759098861748272) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016382146554406048989228) (lf 127555160834096) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13745439023113) (lf 1080953531370700830) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 7896125292435443646508) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973254165) (lf 91268592222216) (lf 5973254165) (lf 5973254165)) (node (lf 1085498367919587504) (lf 7969885242734605287460) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 4765048839) (lf 3408145) (lf 8781695132953935151192) (lf 4765048839)) (node (lf 1035927981061849222) (lf 6420178585559972954128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11806492703664571351088) (lf 8855446073854818779212) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1843421) (lf 135249326424076) (lf 1843421) (lf 1843421))) (node (node (lf 7527046286980775231620) (lf 3342663) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060967) (lf 100065759117336) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502125765) (lf 828747553654112278) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 108861718052886) (lf 16443613413) (lf 16443613413))) (node (node (lf 1220629) (lf 864780748316999696) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 7527046288075924013086) (lf 12148170899) (lf 12148170899)) (node (lf 13624729743) (lf 891820488761327684) (lf 13624729743) (lf 13624729743)) (node (lf 15906676909) (lf 134153572876356) (lf 15906676909) (lf 15906676909))) (node (node (lf 101715094462613) (lf 13087653934) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639449) (lf 7896071250339426730030) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 7231862342004387381256) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662517) (lf 7674674288259443916838) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1204357) (lf 16577798329) (lf 936845488106897456) (lf 1204357)) (node (lf 846763051944411276) (lf 963880277192015939) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548467) (lf 7527172400960118521908) (lf 1548467) (lf 1548467)) (node (lf 5973401625) (lf 7231952413996934955016) (lf 5973401625) (lf 5973401625))) (node (node (lf 110511187370119) (lf 3309861) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046832137) (lf 100065222246416) (lf 7046832137) (lf 7046832137)) (node (lf 125907840344261) (lf 1044920334828765192) (lf 125907840344261) (lf 125907840344261)) (node (lf 12987084341976450695248) (lf 127552879132686) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 96217938911367) (lf 3408215) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 900806797362266142) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560226109437932765320) (lf 15838961772) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 9076843001849941131286) (lf 16577847527) (lf 16577847527))) (node (node (lf 47830836387863) (lf 963877532842246168) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 109961766567966) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473473078755400) (lf 1071984265065775208) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946225) (lf 135255768875116) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 2483101701) (lf 16376365244) (lf 8560181070686570725444) (lf 2483101701)) (node (lf 303139) (lf 1080981565829988419) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 109963377180726) (lf 1581245) (lf 1581245)) (node (lf 14564270233) (lf 8560226073697495678984) (lf 14564270233) (lf 14564270233))) (node (node (lf 11476787339) (lf 3424565) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 783712107270357016) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023060679) (lf 1044920335097200652) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 7674521155976508391444) (lf 1892581) (lf 1892581))) (node (node (lf 10035389090457605750796) (lf 3309923) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477613) (lf 1080959578550435886) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947140) (lf 1107975678689460260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 107763280150566) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118209782145171) (lf 112161126056012) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 8264952087519248678956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353741) (lf 7231790284410349322248) (lf 132506252353741) (lf 132506252353741)) (node (lf 111225898279995991998988336) (lf 7231952429390097743908) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 1098987169320435782) (lf 13221666949)) (node (lf 1026919682161262724) (lf 7526956208386795044880) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575583) (lf 8855446067257749012544) (lf 12953575583) (lf 12953575583)) (node (lf 1827027) (lf 82472767504396) (lf 1827027) (lf 1827027))) (node (node (lf 95117487743109) (lf 3522881) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 7084333434206809341976) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 792718756500865044) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 9002749779680795328532) (lf 7315726437) (lf 7315726437))) (node (node (lf 936845489248256140) (lf 3252619) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751766673) (lf 1080973872201597000) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707800064226900869260) (lf 1044931880975925296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 11812208688) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 48929945346057) (lf 13087522846) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 8265105209906579554348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544200349672228290580) (lf 108860778528776) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 7986913395) (lf 8707836070477622345764) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13355786375) (lf 3522833) (lf 1099008060041363564) (lf 13355786375)) (node (lf 2617548809) (lf 6420241635954756255760) (lf 2617548809) (lf 2617548809)) (node (lf 869299194305118384) (lf 123159664394326) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1810589) (lf 7969732107153134878732) (lf 1810589) (lf 1810589))) (node (node (lf 25840603766799) (lf 3539273) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 8265006119719660945432) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455614601) (lf 972862741730230294) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 10067378198) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339626131) (lf 963877532305375248) (lf 99516339626131) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 7084333437505344225310) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999913480043151502) (lf 1071964473856475204) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856929839) (lf 118760544075846) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 119309428007063) (lf 963877534721294388) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719513) (lf 7896107279136445759534) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441649815) (lf 738665114269679624) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 882796795020214310) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1204359) (lf 16443449529) (lf 7674728341350577111096) (lf 1204359)) (node (lf 8117414155484147122316) (lf 13422362691) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 8855355988668131672116) (lf 1564843) (lf 1564843)) (node (lf 6510288921) (lf 8560117987306438590472) (lf 6510288921) (lf 6510288921))) (node (node (lf 110511187435657) (lf 3326247) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 7896107262643771342864) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 85221279006728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961617) (lf 9530507278) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 6420178585566483398790) (lf 3277145) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 810742501396086828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663051) (lf 1269888) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 107763145932836) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517546408279781031942) (lf 1080971123154092056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134702322458773) (lf 117658348077086) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432137) (lf 5239505895649074839560) (lf 14027432137) (lf 14027432137)) (node (lf 70926084202577) (lf 16375611508) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 4630618117) (lf 211114890362944) (lf 8707800059272789360708) (lf 4630618117)) (node (lf 1400995) (lf 15033172003) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 131953610063926) (lf 12684992669) (lf 12684992669)) (node (lf 761931) (lf 8707836055084459556872) (lf 761931) (lf 761931))) (node (node (lf 24740152582155) (lf 3359031) (lf 24740152582155) (lf 24740152582155)) (node (lf 90673421184014633310388236) (lf 900805697582202904) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15503777927) (lf 698140415144149006) (lf 15503777927) (lf 15503777927)) (node (lf 1876131) (lf 107762072190996) (lf 1876131) (lf 1876131))) (node (node (lf 97316511015053) (lf 3260777) (lf 97316511015053) (lf 97316511015053)) (node (lf 62126769446957) (lf 963869286773473332) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939107644646129676) (lf 882796796832153638) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 130853024677926) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145159) (lf 131954482839664) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015777091751) (lf 7527136367765052981292) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353681) (lf 8559955857719852957704) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107185) (lf 828752499980042276) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1543577607) (lf 3178765) (lf 972891877311971408) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 711654512695427088) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 864796144030826654) (lf 112163608428616) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1728667) (lf 96766418878476) (lf 1728667) (lf 1728667))) (node (node (lf 112711552868493) (lf 3227973) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 95667712540696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745221) (lf 972862741596012564) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 7674737328758622568468) (lf 7315693637) (lf 7315693637))) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 1080976071224852556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027415751) (lf 882806692436803640) (lf 14027415751) (lf 14027415751)) (node (lf 130307900154029) (lf 118759604551736) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48932092846101) (lf 918841537910636588) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558581) (lf 123156845821996) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 129751499767816) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 9076843009546522525732) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11208417415) (lf 3408153) (lf 11208417415) (lf 11208417415)) (node (lf 7046832167) (lf 7895981161854204739600) (lf 7046832167) (lf 7046832167)) (node (lf 106115490054320) (lf 698136016694919176) (lf 106115490054320) (lf 106115490054320)) (node (lf 6376054815) (lf 7969786150348663422988) (lf 6376054815) (lf 6376054815))) (node (node (lf 87420906365067) (lf 3490125) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524477583) (lf 8855337958876459368472) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311039013061) (lf 11007123492) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944167) (lf 6789149499130388987926) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516339626117) (lf 1080971122617221136) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864357) (lf 6715425577628246376478) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978770662473870) (lf 936857584546742342) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194347) (lf 118761215164496) (lf 16175194347) (lf 16175194347))) (node (node (lf 828746454143238280) (lf 864791194952532022) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 112161863598126) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164759) (lf 7305658325498614562824) (lf 135804116164759) (lf 135804116164759)) (node (lf 1684411688424226870) (lf 8707800042780114944038) (lf 1684411688424226870) (lf 1684411688424226870))))) (node (node (node (node (lf 1335435) (lf 135256306548920) (lf 891813889879621688) (lf 1335435)) (node (lf 10551960982613777399822) (lf 1008918473160097859) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1400987) (lf 8855446060660679245876) (lf 1400987) (lf 1400987)) (node (lf 15101272279) (lf 7969876220142187741192) (lf 15101272279) (lf 15101272279))) (node (node (lf 900803497552822404) (lf 3391789) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11611234443) (lf 7896125277042280857616) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504451858498) (lf 738675560435449868) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 123709958095056) (lf 7231862345302922264590) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44531361898509) (lf 3375457) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189365777) (lf 963864888726962220) (lf 26941189365777) (lf 26941189365777)) (node (lf 1925323) (lf 792723702625468452) (lf 1925323) (lf 1925323)) (node (lf 7584161865) (lf 127554355527716) (lf 7584161865) (lf 7584161865))) (node (node (lf 87421443301511) (lf 107212988186654) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002839869819446395028) (lf 7379481350381815316524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 7674476113383164837896) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695761) (lf 7231871364596804927524) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 9463472261) (lf 3227907) (lf 9002983993249698086980) (lf 9463472261)) (node (lf 6778363941) (lf 16107462768) (lf 6778363941) (lf 6778363941)) (node (lf 4362592311) (lf 8855337980866691924032) (lf 4362592311) (lf 4362592311)) (node (lf 1007711) (lf 8707908112678497615880) (lf 1007711) (lf 1007711))) (node (node (lf 81000834017446539126980612) (lf 3391803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 7379409281792660979736) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166964805) (lf 792718756098211854) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 127553281785876) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559503) (lf 3342701) (lf 114910844559503) (lf 114910844559503)) (node (lf 7583703057) (lf 12215091254) (lf 7583703057) (lf 7583703057)) (node (lf 130306155323589) (lf 1044926383417786406) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071986469458493610) (lf 107763951239216) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7896026202252887867526) (lf 878300893987373086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 105564659515436) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309215443) (lf 7305586267904576503816) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856689) (lf 8707745998485074772004) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2617368583) (lf 3162383) (lf 8781713142954398154832) (lf 2617368583)) (node (lf 127005875298439) (lf 819740903752515600) (lf 127005875298439) (lf 127005875298439)) (node (lf 96718788228421268288241712) (lf 123158724870216) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 794717) (lf 114358605185036) (lf 794717) (lf 794717))) (node (node (lf 6346382602072256233604) (lf 3211591) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 98966247473176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852041) (lf 10403102742) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906709733) (lf 972858891963138068) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013723795) (lf 3178881) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564863632) (lf 16107405424) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16040730823) (lf 1044936279022436408) (lf 16040730823) (lf 16040730823)) (node (lf 16175177933) (lf 108864805060676) (lf 16175177933) (lf 16175177933))) (node (node (lf 10330573028832560988180) (lf 13087637548) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558553) (lf 98967723868206) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426780905495) (lf 9127854088) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 7674638259462424887334) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1122313) (lf 3359007) (lf 1122313) (lf 1122313)) (node (lf 3825606693) (lf 8264925050528321617936) (lf 3825606693) (lf 3825606693)) (node (lf 680003) (lf 738675560167014408) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 7969885229540465754124) (lf 1827031) (lf 1827031))) (node (node (lf 96216999387271) (lf 3244369) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221903) (lf 112160387203096) (lf 131403519221903) (lf 131403519221903)) (node (lf 119310502109321) (lf 13153894427) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986864231) (lf 7674674279463350894614) (lf 7986864231) (lf 7986864231))) (node (node (lf 810731505810817156) (lf 89620667891736) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 98966650126366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535388905489) (lf 972891879123910736) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194287) (lf 135253889826896) (lf 16175194287) (lf 16175194287))) (node (node (lf 972878684850651272) (lf 900825489529700416) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516157) (lf 131953073193006) (lf 516157) (lf 516157)) (node (lf 8191327264458147414166) (lf 747672313524437000) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 7305739412282139934768) (lf 16577781975) (lf 16577781975)))))))
set_option maxRecDepth 524288 in
private def p34440 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e42fd84b8a373001c07951b786da1f728dac7bb0e5d24ee4ac893a8aeb45d42b8c5710ca215d242fc95710bd250e4a78942a3670abc36b852d232117c60f785f0a36307cc8d7c041013d45ee371917aa35b041c05048bd92ba22f420551aba30a462a8d2d1a5011546a636f87350f661daa8d3c6a50945469642a88c311ce128623d84a0a34707cc020809aa34308d4856519f90060f3a8cec1e5013d466e3fe86caa333200c3014499890212628cbc4a3230b03cc43188e091ab23544ac8067230921c64ab8870a32b19542fe45f18be20ef40de51938a3215ca8c8c7330e8d08a6114912ea2b71c2c24184f122b5463e17b90daa31b1af435f80268a8f151c29e865aa1bb120c38484f121b9462e38084a285e70bcc15f80af054d43de33383a2878b016c8bb43c187820f14210495389d21cba413c76b104e43da3fcc70308f645942ef88e50ff224744a95189846a099a8c3c7f70d95461646f911ea2f345e404551838e6a1daa8c0c3bb04cd45ee240917aa2ff0a9421047f78a3e1cfa3fac20b03011aa63fb86a90fe945ee027917aa2fb1c3486f517b89fa12628bcc8551186239c88f517788f61c0c2ec84a4a2eb0be486d517383ea028283ec00b003641f28b8d0af11bd444647291110e4145be3608784a2db0b3c2a480e2a223247449c4605890613ac88846038c06193c302516788f2019426085df22ca459c0ca516b8dda444a8b4c48120f9459e43988e2a2cb1c0c2ef84a4a2c707b48b0c06b013d0f4638a806f09710f3e1e7841507a1457e01f81352259218e4a78862a2bb1b1c35d915b8bde12e28acc00f001606e28abc00b037521ce4a28872a2ab142405043a38b4e43d21cfc3a3081e0e7a8a9c67f095217f2856c07b215945460d186810c0125362d2892d8cf61a7a3f9c6ad0fe624b44ac894c838300fc04c801501c506f60e080170379453e8a791511e3e0a147ac515185120a4478a514f9baa372c1438dc4a29b36a46ed837b1b89452e119804904914526221867521d52b861f383d907c62b828a3c5190add45160ac8178a287007406590809147252445140b18aea15b40588116914f234445342ef85320bba8a0c6f104a144fe39a8784a27b02a406f513b8216009a741c0bb1d0544e622883c8a26f05640dd51358d5e1ac43c2513382b205fa898c6830cb544be0548116a25b02a40715091840a424432d46a38c8e192c2b642298d0608a2350c6a30c8e1a8245dc955117544ae24086ed093508ae22a822a842b080c10a51298cfa1a6a893c0a901c1449611b829f004d448e226846ca2430064365511f8e0a128e23d84a2a23b11ec03384a4a2370d9421050e583da439288cc04f02f5445e11a87130d9517a60b085e90b854456389806d04c9237646e8957109d24164aa8904a227120427f9111808a1262887c44108bd123623c848c893f11ec24f510d9116442e4ab88dca21344248858f3504d63c7a885c28304ee3c42884cf131e8e09c479551078c9a19642a6510580d6026a881c069220301bc2b750ff80f615ba87ec4790da6134c24650fb8a32153287cc29d084143de15f8420a1eb19ec34d50f38fa6196a074c15902f50396072800d01d143c62c1812ea0ff114c83f50eba1d61a32877c201088e063410e50ed8d1e43ae2318637924e24a44664539840a08a2299c5330c6e14e2874c65f0c2a1a222f2c5e521cf211c44144778cd620c20c1c82f10621f4437386ca82fb05f4007818288eb08cc02186ef0722093a051c477081a11d2050c0a300160282872c06b014120f602784949077002441e883aa13f0d0c84f487992aa21e2871c6e309254386372872ea1bf08d41dc8266a1bb17b425c50db846a1c341324301815e0c0408b50d986da108286bc48309da1c2c25c50d586ca0f2a869c04f02fd4346240823300a2009a2a2c6e90a8a124a4a0c9571281331e663865aa19f1bc4028849691b3247446c50cd8f860d72446c959111922460ad8420908b211444840b3841202ca865c2f505e2108248bc945122d432633285190b32153285fc5610abe0c4a426c8890d1e2134495487fa17e21fa863c71704cd09a611a8268a18b057c0dc50c382b206e285cc5192171430608a8312a17f257448f50bd822a0a7418950bb8b2e3d0a85cc5970ae508ae3418205022a08aa855c203215542de11a871904d142d62168472a167235c42dc94f10b542c62178472a153080c85448b5909a22d2857c95911a942b638c8266921b257448649139242227e4ad889e922324a44894847908e2442850c203214142ae33690a9885a0852853c66b0aa54296215909688cf19b423350a18cde4282851c8d512b224ca850c43b0429251e14e830e909321244a3509f885611b284ec41b062d426e06d8214a13308dc11c8420a12f0a7416e509588721da4419509384e23c9a436c84910d604ba425c84b10d942460b08228a11f231c456c95b1159423624284870cb5422e1b18380a1130d94843c29d08621082842c16703bd420e21981730425420610a8211086605fa83fc205034208a283ec6ed0931233e42688ce91532574454507b82b2009a83cc205045541de462907592ba21fa443c929110d119e10180dd086e0852109c2030425119623383ff08c91a4e100867508860872348c6930c661a42839c3df087e1192838c51f0ad9) (ReplayFast.packedGroup 6 0x272750d1651f663e7413b8fa6950b2a147508ec703e63c5c4098eb10b963c92763ce531e362a1475081f52376488c78b85291d8d481e90391fe9d8f3c6c8fc8571211243ec7638a94a44f1a94246522380de25544ab921a938303c44e08008a3773ef48b5cf19097a3c5a7dec06f12aa3c5c2698f1e8013218c0044ef39de6134c7784ea19e363ef45428ea123761b8478e8f170b8a3c927decfbd03e23c6c8fc916b150a3a844ad85711d8e2a5a7deca851f79487e17c9114a3f7230446b516b950a01bc4ab8fbd03e2486a7decf1d23f63ac2750cfb900de25547de8fbb09a63f32542ce89234e3a843719217243e07cc0fa916b1e3647e42b8891d029e2a1290fcea10dc6469c8ddcf1b23f2485c4ad8571123a053c54b4ea1a34e3a8490f81f303ea45ac2b88f1b23f22a14763c08d029e420490d4a85873e2a1478a8eb106f23c92737ce510bb639ba61dc5db094230ec62d88e3067a21cc8dd8ec6a43f3a8490f81f12445489633e8226a4473c6c8fc91a712b62a5c046814f0ae2488c8408f10a4473c6423d911f11be017e02f82311d62394c77081570066029c41d521f9e3647e475091a7243601b490f9221a136053a90fc95b152f2a5c90ecf191e3a176c770521b9e22486678a827b1e3d3a86022806f1d41485e0378954a34f01148d392158dc61262909c7070ae14846371920f923a15c28d3cf1b234e01bc8f551a79e36469c8f5451d8a3a02ca906cd250cb5469e0228ea189721abc24c4e718d06089a61ec52909192a668d3848c92b7256c750806b1ce2255461e803f15323c6a750c06b1ce2255461e8045001e3c6c7dc81ed037606fc22990790cfa18c274fcea1097a3a7a903c83911a5256e0358c3d001e256a54cc1ed01222a648fcce89023e394a54cca9706122a643058f1c9ce330f4007806b12b601ac0f591f91e29225644a82569cdb39c42698e6c9f7b13742688fbc987b30f40359206a4171c4425c4ea39d46131c75052099d46134c74f4f9f9f46134c7cf5207813e07ac78a52059e3e137478e52038f561e6c7ea5201878e3c428ffc52921f91f4641287d1104530f61ea806b1e36027c8b181e51e3a47e44aa857123d20c248ff891d1e263ca4051868708b630f28ffceb11e3a1b8c8fdc5c71e2d47e678f91fb0ae247e484091fd851a3c4a8fdc9571e3e47e613d8f10a3ef05644ad51f38c9e19542b751ef92ae47ae78f84c71e3147a678e84c51e31478e0618026a38719f483c51b58cd208428d9c481004e031c24a5165a2ca3eac1398fa2a2cb09ec1468f9aa13715c4840c2f91f8f1c4c1324fb99f723f1c25e8fba9f7313442628fb892bb19ec8a3495b837606fc22989598d0641e24abc7190971255638584b8861343d433d8308904f1b9c4134951a11a470a4a7c07723dd252610190808ff301943fc4945890247ca497c07323d524a601f91e8924f01a48f1491d8e0e46d248dc78f2365246623d91648433080410c421f8402087a468c66d21350906117824084430804110421d8402087210dc2010435095e1188256894b11ec25244a788f6129a444c8d1111121f6468887c90df234443749099252249a47bc9291211230e49488f690f724a443d48439186210a42ac8c310a9210648e884091cb2474472485d923a217247ac94911e923b64a488ec9137252444d486b929221aa475c95511d522be4aa88ae9133255444c483f92b620fa478c95b11e122fe4ae88be916f257445b48ff928a2542460c94f11fd21664ac88589073255c41c46ad925e1ab2322c91b0c8922fe48c864488172304205483f917e102a004c83f001120e641c8008908321040044843908600228c5c061231547d63349128a2bb01e48ae515583ea45521e8c48307a10f1626683c4a28308cc8a05115846a44522f4c4870bd1447e033911e907b120441e509f889a427a2a2c4810a89438e24090e2a1c31c34870430180e60c020b2c20702c90a9e11b82a684cb08d41324263846a098a107c203041d08461018210842f080c10b425184660942127c233049d092e119824a849b08cc1264261846a098224ac4810929126e240849a8973120c25c436f84720dba2e1c4870b8509261198248844f0814113422d840a08b2112c2050449125e24084968927120424943c780ee0f1a2fdc7150bf545f603b917c85e708dc179518f80e6463a85bc07b216d433e24090cea12b19ac84a51f38a82125a8f8c0270d7a09928f7c235037a040c13051ed8332009a8f5c13b013947a60a08098a3cf03dc01342e180da08d417b826485b70b6c20882e0a3cb192c2b951e3827602628f0c7890e41477e09d9172a3bb007406f51db820e053a8ecc4f3090617b41e850898c8e0c26325856e86071144844426780da08d488a871306060c2413351d792421a2a8eac06d2301225e461889684cf099c8e9c3b30841474628c8550a39f011427f9162a2cf1cd483850c782ae459a1e3c235078e431a8e6c83b11bd472e32a8606a3930b8c07943bb846a0eec38b8262a38f08d413382650766432a8a1c66d2285460611a9180a38b2484481c95b120546f623d91bca38743cc32d81610b850bce39c82f2a3831bec25150ad846a42b28dfc10d004d46f62ed84a4a15b0ee485651818e2e46028ddc157039606528d7c1f1235d456e03c915a8ad315a432d45fb8906)) (q (ReplayFast.packedGroup 6 0xfc37b82a30e42009c498815510e2171c75891f71dc2017430b8e9c85e30de400191a1051a0fcc78a4003800e000c1788f188767001c178c4f31e39000e1bc806d000e12ec78d83b302323e7c8fc8cf71e32420449484f509d61c648d08f23038a3c7c78b8265074a1bdc3c986d305c60bc43908931126a24dc4a088c1122e171c3b98eb10e6607947908ee1059e0174001858f0c3a148c2ee80e51e4e082c1e040038b0624cc49890af10e243f40018e9d8c1606521d9cf13000e0ecc74e837900da24a478d800706f201b48408e9f89763c642758f231e2e394c3c9859180be14a42c843b386f201b484083b30ae23a6674c80069d3b3c6474cc4f51e3d0ece0038e9900ba3c642758f171dc207941d94e9ba1461c8274ccf1b000e0de403690811d32025404b806d046a12ec78c848309d61c647918f1704ca1bdc36982e30e4224cc4988935215e217c460805f0b8e03cc2c98e531d620294291802702d6038274ccf1b1ce71e4c7914e6f889e11ca1bccf1106f2001c73785090a023c4c78b8f1d0b8a09cc78a88151e4939be73782771e3d39be1bc8f12971b1b5c0538037055e02fc859848c931309dc7e6495b8a4e43f244ad0fd0b2347ec2c943799d123c441bc895b000e142478e8f1b000e12ec88f88e3122e262444a88df10b213d42848b8d0b22050472980a7006e14a405e4b8da3f200fc494801700d63b8490e85750c3a07440e585c51e2a3ac40bf83931e49164678d80070976447c47088c1131222545c685910a4614a42938e531e4239b616781c0912b12ec2848f1d223e238c48b81c51cda079477085db112939b62ba861d0b8a171c2ec8ecf100e3b424c4c5011e2d256e003837909ea3c621bcc95b06f2001c78d8e6f1e2212ec7368f19223e442c4988f1f1e2e1b4c4c487209cdf13fc78e4e51a2ee1764911495b9e22001c1bc86090a1639b490c895b1e3d30b6333882a92b7256c00384bb1e3630b4022811923f2026478c8015223e45b48858f21126221ca616cf1b000e12ec0228b8d1e32447c47088c10b2a16443cf8523150a3c825c6c5751e352afe24d86e90dda3b342e48fda950b1ba424d495b800e07ac4ad49c18da21c824adc1c50c1212ec78d8f19243a447c4718917112b15d430e48738d9e1e7c390437986f23c421e8c3b5037d0de600384f324323c74003806f09763c6c1bc83d1125247e478f8e5300be14a446b88c10b2215d63438f2887a307c41d9c5c71d610de600384eb1e2d065e885911e81e33ac478a81d71e39001e003806d06f2028404f803f12ae488202fc03723fd001e7448f11000e0de44ad83b300be3b8488f88e7112e1c1403081971ce203d41d280f0832f2bd41e8819301e3095c1728f12800f001c90b8f1880bf3c444ad83790766001c90b8f1900c23c6c050814102321c1488f88df11c2239c8578863112e017c07885711ce21c1c48e87bb0d6203d41d2825705c61e1207ac0f5171a063461640f58322063c5c140f195ea177c2ed8f27101a3c7202fce51014e03cc1758ef5123a1b343718ef1006e30f2003ce8922123c444ad83790766017c05081190aea050478c889500ba447c47088e310c621cc90d89c101e203d400380a704aa065c73785df102239ca4e0c3b31e36447c47088c11e3e063c72985711312164c62d852b0f6e3c824c4c7a71e51225657a85df0bb6486c79388111e3915d64ad8ee087a339c455f405f87660de44ad8f1b00de482c050809f023200a4022803f008239c4770805d00be0f445c689c3031227040538e5287a3017478f8f11030e063c7298f170462283c053920680bf01744c48f111ca63c8c02f80a705d6218407943b386f23c6c1e883b31d3201b44ab8a851d3d0ece1e883b306f23c6c2ba881907a23c6c1bc8575242e3a7c3718e9d04e6483c74d45759d4648240378a8487a30de41e8806d12ae2254036809f007e02842ba814e912b0f4403691ef1e35002600480f287a322541d9881907a12fbe02286e3092d0f4678a889507a23c445f78f1b242245aa7cfc1251e253bce328869e9cdb1bf43828fc898770d941cd48959e3647ac1e8c37912b63c6c03783d112aa482c25c86f51876017404f80a1008a00fc08c8f9f1cda029c77982eb1f7a03cc1d5886311293ef67eb84d31f853bce7ea84d31f8130ee7798a85808a027a1d9cf1b23d201bc4aa920486f30ecc0fa81f3234e3ef4542895b18763c64409839f1dc23ac47928fd106f23c527e8cc110bbe20347934c3b83ea00fc8dd8ec7028247f254bc42d04251e96227822487673a241d991a71f7a2a144ad8a97011a050461d870d04ca3c647708f1d1e36176c2b8877f18b61cbc78987a50dbe3c8261dca8512b63ef48d38a9702820ecc61d81f11e3a205475885c91e4930ee7888f1517df09cc78943b39d122fbc4ad8fbd234e01b454b8a85028247f48ea81f1046a00fc0e2857123e61c4c88a91890efe0e941d983ef1dc2059402e91b31e3230ec7658fcd1fa2431c7dd51fd9e2a47f478f4bef97de3a22911c8e3122e18725f7d1a71f7a2a144ad8a970282442254bcf1b0ae20c247388a97244603bc90e8bef18b21dfc2c68c5aa453114c1125223a43a2e328ddc1f52435469e037895712aa2a148d381411e3e3c4413b8f12a34f01bc8b2c03f01393ef678d91a71f7a45ac78d4ec780da) (q (ReplayFast.packedGroup 6 0x4b3e8d08570a59b1484059446d889a0d2423652cb82e6083a964c6eb04994b1e2f38576a2df1aec8b743a38cd20e8a962c7d70b8522f645e889d05694b0e3f5839aa4d319a493452c187ee11c295fc40107594a96213836307b208f41be92a505754af6375824a9157221c45552bb885a492a95cc5350c7a1a2295bc333047a0ad4204837ea56b16740a752b3885a11c2958c0d521554abe40b925aa55b4a941c152ab85320c8415c52a9887620c2953c5190a954a9645788a0a537227c456929aa54702d485052a18b521dfc0838572a53f059c2e7529d82021dec25b8570a5370ae42048380a5331fac41752978c761742945c5212515210612c91388d5b210435652958eba1d443655293869e49aa948c253020e0c32947c42b24e249aa946c42b24e1033e067928ca1ef18b487b528d818a009a945c0fb01654a261b2839c8a4b14942e652878dd21262942c4392507199c41752818cd2496a93fc8bb110549f63898262a4f701cc18952798cf6169434d5275886e49d293bc26f1fc549d63349238a4e71bac1275271a14219bc1678830a47f10ac1a1923ea4df034c850526d89661b2a1d7c255075d49ae1fd80a2a4d3169c49652678cce496a932c6672485498e30483a2a4c3170c106525f8cd24976316925b8cf61a7292cc67b0b4e495e333869ea4ab19a44a652538ec220c2928c0d705b9493e1fb80a2a497112c925524d889610bc925c3f108e149262179240a48f1d0429752458c7a14d2921c6790c3e1a72920c349247f1134239523d8cd22a5a91dc6ef049548e60698214a46f013412452358dca092a919c669215148c63348214a45f112c1f78470a1e302ec077831f043e43c4916c86b110944de0f29136a4571b94911c0430499485e27a921692a71b8c4a9522182b207a4023817e841b011c0c08203041a196a83dc07120f548760ad836ea4371ee4397430b80e60c2a3fac0470fea060484c91e28bd71bc42f551e9809a47a290cc68120f1484688584a08fab1f541b747f5808e1fd2904c6f100a23c6286fc07721bd45160268395049210dc8a24397809a1bbc1cb824ea40f012c24a52058de2014424d51ff854e108239ec73d054d47f632d815d0b8546ce17b91b289cf17bc2738956a3f70e4412745eb80a212622f3c5eb0bce196a4a2c6e309f225128fcc0511e4947be0279168928b012c4a245698ace15a28f5c8c110a547a637291e7871e093a8eac6dd091930f636e8c3ca39b1f0c27c872e8a37146c39f51bd8e161cba8ddc365079946ce09f8358a34f056429c4197832e213a8cdc07b238d462e0a287c306bd45b603b8f24a2d70b148e386af049e09341c282bd219610841db8260858b0b141c68248a2c71c641325115857a1082866c2fb08d24332882c02b0236431a87ec70100b600ac09490b30945431e02a918b2167237404542d1871a0b42851c06d013d426e0f691049fb7142402191629faf24143224fd58dde093a178c2f101393f461b2845107993f26357824c9f8f06740b24fc380d607ac04f4fc1808601b47924fbd8dca0932168c2d104913e7e2ed84c509493c9638686e51e334624132824f0606093277ac6f1049d3bc63e1872e9dc31bc41264ed1a43e15c2767c2c704993a8e0ab80a700663a8a766c06b03d60262751c47b239a24da74fc0430491210e42188e7094d3a7603680989d3319fc2fe4e7380de13d404e4555808a140404e454f8a9e192c2aa4e518e32041c1324abfa1f61464542c6470ad9264e0ac91e7226d0c2e1858fc6926f01948de49358fca1b2a001c0031d1123fe210815585861ce40aa46f9806e14a4354c59311fa23ec857910b1531163e030918b05d246121bcc15921a50c261b2839881e30a9436540078c9e19542b940038006018478d837900da001c078830923aa12ec78e8f270a1213fc0fa87031e3e3c5c25186d311be442c857893100be1c8472987ab12523c4a2bac6530cb215ba1e0d17123150c26078800300c23c6c1bc800700da12ec78a8f1d0a1213fc78f8f170df61b4c251828d22163c4c49890811ce61c82178c62f013103c6001849d06f201b400384bb0c120bc4244850b0e1a46241d2830901e247542c78f268613000c24e83791e3601b484d8f9e81e3001c1bc8003093a3c6c036860905e21224285870d23120994030823509763c542ba80f11e4e0f1c1e08ee1012e074418440f19e2a182472881c503a203c48fb8ee08b1f01848bb85d90767238c47f86a8861315c4184878113260eca1e0c57106121e044ba83b38e56466a178c2f1000e3c5c2808f1e85e3182400180611e3612741bc806d000e12ec38e86fb0a16128c02288e122162304498887307660bc408c91f901323c842a481f1157d0bc678d800709760f041bc806d1e361eac178849d0ae10ece37d80610946442c4988873008a0ecc8fc8f210a922a121d9c3b3051a3c521d9c6fb00c2128c47088c107661e4c1e0c5750b290ece0368f2305e34204789400380060ecc78c415581560a9a001c0031d323c62001cf191e36000c3d5812506f2001c25d84eb05e205542ca88c1126a0a3478b86d30e421be478a91d51e4d0556275871900da46841328451074a120c3d58125063208d467b8f1702aa1dfc1468f15215a475413383f11dc23c9c2ee843917a20cbc62541558da612ec74f8f230626) (ReplayFast.packedGroup 6 0x35969a88c74996b4e843968cfb05ca4e8c9d084f10cb219349cb854d0826194c20c846f0d3232d41458d5b1ac2355c6b28d5d0a521e6c3438c66996b19343298699195632c46528cad196a1e6c22d8687189d4e8e9d0865905ca19349cb854d272a33ec63a8c8b1922321c095879b0a521cb45508e5102994e8632c82e50c9a4e5c2a68cfb082610649d08c751916321c6428529192e11bc22d8c38a74333ec1458cfca73f200c1e653978412081c9ca82e519f6196420f84130ca6434427482d712ae15cc9cb9383273e4e849ce86530cae42b44078600a74313a440c871921ba09a40838a9ca73f33ec17293950826107c104820721a20b5c9cb8209040e43449cf82811e354e7e26f939ea1bb106420e90dd22b60f329cfc209040e4344140939d1032349a9cbc6530cb215cc1048207090608d4013848918ea322c9a9812b0556458c0838a7aa72b4e5c640918319f6081c10482732682321486891e910324e529c6d38d18f14e6e36f841d0cae1cd43658815101e1f729cbd18319f6081c104827505164d0469a90d123d220649c0cd37199a171c69e5183a70a33ec64782751a7d1e661458d5e85cb4e14686918319f6350420f84130dbe1ef417282d727021e64104820721a2321c3978503191a171464983970b8e31e23cccc910412081c868841f08321c348c68c81061e0134173939510321e629cacc79190e4e362e38c8ca71700ac0188ca6a70308241038413083e0b9416b90d119f634041458cfd102a20648f48cd71a250b966a08cfb272a4e2c9c091831a824e342cb87bd0dbe107c20c82e5061e4d2e386872e85cb460c6a0938d0f7a33ec9cb934b05ca29bc1998a80a72f4e349a5814895234e5c9cc8a7106422a429ccc31d065629e29cbca6f272e2a02172d0db05c94e36209864d271a20ba9cbc33714f9335e2e585c519ad4e366a093952716460c67d841f08324e5c9cc939b061e4e3440a939d85020a2c690539b841208142d18116a7334e5c2768653230619642bb53979a821ef436f876b0d721cba9cac6df0a7e13e4249538ba306350467d8c8719221b7c20f841927164e3418793950eb647a464985cb18f14e563de938d19020b9c3cccc850826106464b846f0f32116c5f553938826107491a9347009a0e729c6c413083a1c3491a934723121fac02683ed07394e2e63f84130c9a09fc6429365902a20ba8c1cd410f6a4e2c9c686df26ca460a9c8d391099a130c6b553919ace13646bc538f805e00ac64f53658e0e4d929c6d3851a194e2e9c2938b1a19465e0539196a7171c1c6a087350826107c16b86eb0466193441787e50fd61b2c009824e92df182c4b75389900e20ba9c3c4bb2712130c9c38d7aa71312ec6b693878e0e1cba9c2ccfb051e31f29c1c12d024e32aa9c0c12719394dfe32c86530ad9163e053811d0b1d4df60309196894b016c252537b840e080c026817aa6f31cd488b537784e234729bacd4926e6171c6675373840e080c0bd5371840e08142f781baa6df016c02c80571a9634cc8568ce4a6db0a441448d4723ce34729b5c6e909ee4da629f8496a6cf35342408d49102a17146a9518d840e08248c653658b2e1cba9b1c7070ad94d8632c86530e0e1c2c2b6535f88261934409882ea6bb081c20c841d040a06ec0e181ef079529d6095852914e94d6e1f69188a6b3029c08e80bea6af0a046944d77a6ae35dc26f8d78a6af13242668d7ea6ab080c58e4b8d8a5a2e3246cc93d11b2123285fc41f083231d4644812b217e322a9a9d35300a2011463f5353990e010c6915351994e130c6538ca909aa1584655534f840e08140e281d3038e348467083b903714d3633a8402a67b013c66551f18412081499e45ed8bda0f326a0c4130c9a20c265ec23523e10b9665e82e905ca350265ec6590ca6193432b8cbd05ce331a9a5c209040a167408b534984de320a9a3c2070412093411986b5004d4d162218460a6874cfc2809341a68209ac1408c80a683346413a8c7ea67f4cfc14182771a314cfe694826b1a7d4cf609e8116a6770a0c6575339831e086a99bc719241301ec904475b8722092a3a7c74f0eb61b2a97fc43b0cde4bfc41887e526591cee39d865aa66b08dc11a830ca667428402392f2a66306b40d98026a65f1204242854aa65b1d643a686caa6570cc40418132a653114c34081b50a714c9e3398c4ca64b114c0d08224a6471a040d18226a6431a040d18538a63f114c0d88224a63b1a4498dc12f263321bc49553178662021c09953158e4a12bc28553138dda47bc24c931181b6085a987c6550ca21802201c21f057721fc34642b78576100c15b530d81d615da8e5c67f239615da985c59b23254c2633a8b8aa06b40d471784c3208d460e3da9182a60f040425a85708d3719e430f869aa60b16f430785d0a5e719bc979530382e60e7a97cc425063a4be2980c66f25ff10ec41752a98cde4aa297ec6ef04a14bee3379082862b19fc25a857686230c5420b8310a59710cc96552f985320ae297bc75f0a954bd606a90a0a5e710ec10952f18cce2532977c0d504211c5e38b8262a5db0c6c95252eb8e824b5a974c5c102c94b9e05192e5889a0d62971c3fb08e14b8625a9146a5bf18b434e52dd885e48ba96dc44d25670fec95952d98cce4b5e2178830a5ab08f41be52d38cce1a72968c07304c1)))) (q (q (ReplayFast.packedGroup 6 0x107c209841905ae4dfc8b1831311f623f40838a7491fb35b41418d2291b7009c44ac4830ad9053615484a5029a236a252c043268d053611a86f5094a05342698caf055634a20a6c2350dea12941038209029a23f42418027005223ec09582ab0a5234a4901889491f74cec64f46a58cb20304134841f0ca61064386826523120c4c352856c91b732ac1558f1a894b129465346a58832107490b84f5235a0fcc0d4939e800b14a4002459399ee09fc67e4269818233ec20f841308321934683826905ae23ec2c9830f26fe4cfc90b84f50d3611cc352832f174d1a9632c864d13c22f8c5f486f50af615345f245938d4a164c46d48fd8cb2194c326865719520aac90648fb8d4a33ec2c988db19f20b9c68848db8ad63412354c7350f661c1c3c246a599f6106420f830d04d2350432c86530d521afc36285730d4a4cfa354c0c10d521bd610382090902011401346a999f6107c209826905ae350432c86530c9a153499f91a90ae51a963d987848b2712741348cfb26fe4cfc6a08413083e09a416b80c10dbe4d848d487b3220e140439744a58556348a134cd070412081c86886590c9a153411980c10086009c1348cfb193a082410382330086009c8688d010a5212f45068cf904ee09cc6868cfd0a1247a468582e58b8e3322134c4831a09053624e937e81830b940608c8b04d233ec32c86530ada15bc13a830b1a7503066a08cfb270a0b941348b490dbe196420f82070826194c10480c10a4605349c185930ada15bc3d991a905ae43449c3830b094a14a413a8d36894b32a465087050949164e1038209271e43449c544a580b6128c13a82810516239c6508c9f194a21548f4917d011632640e38c9a829b03042918cfb270a0b941348b491a82196420f82070826194c1048c750a52321c86882d711f503066a08cfb270a0b941348b490cb2081c3268209018231d4644812b029a31fc868854d190e4dfc8d482a9000a1eb464b4005897a00dc2c986f911fa001442c80be829b33ec0608c75025609a4644938505ca2d2420f84130ca6195c11d82ab05ae09fc9a08c850e1a09948be918118f6181c64a85df14ee041c0a640c199f64e141728269169203049af8d76818333ec1729383270a09a45a4820704120304654805b04ea0a041458ca1193e32948688ced2716329c3c386a8818333ec14086f5005633ec1729383270a09a45a48659083e081c20986530c9a195c10480c105ae483402d828b26824e7467a823522fa46044738ce10c0e34bc42a85df011627645e3934f004e4cf488340c18dea33ec1729383270a09a45a484a5005609d41458d391ab245f48f48ceb01823352252c2e519f64e0c13484a511c2230413a86a48be335bc2f88cc28d4b164c3d686590ca615b42b7830b1a89129617286f519f64e0c9c282691692350414584a48be30c2c69b44a580b6082410390d100561a9425285f1223e128c9138d368be347a402d8209040e43448be8ced0f0e1ecc37c8d6f19a633a40e390fc894b47a402d8209040e434446d8855011609d4252917d23022a6467489191ae512960e28207040a33340e381d519c634f42f881bb1a86175c38184a49533016c8c08a9899db438440c850c95331aa425187ad0e063652352c05b0412081c868802b1aae09d469a8a9910a223f404586a511ae216c9ac8cc1061635946b046a5838a082410390d11aae081424686a5094a4dec2eb8cd10376071c6734a99a15e2a6237accfb05ca35049c2826916920aac37a884f221634946768cf49acb1e6c2c94cf58cb2194c3268657241a348402d8cf522fa460467089191a5d34961458cfa99eb447c68c4ced8552196410386530c9a0824868854d11f746a42b646f599f60b949c2826916921bd402d805900ae34e4675917d0516356237accfb055600ac1729383270a09a45a4808b04ea0a2c37a8d391a4a35648be91e919d6071c66a46f599f60ccc197831b051609d415582e527064e141348b491a82081c104859311f6442c25186f50e0233b424090d11a3234ac54f8d2099db33ec15582a9270a0b941348b491a821964326854d235233b46958d6123d2336a676c41f0826080c20c81c716562d0c5ab87b308de0c3c65ad17d19e52d266578c8f1b0235ec65a84c90cb2081c101864d04120a0469490d10a9a143c5a44cb5840e08242948d6d21a24d5a060c057038e022c4288859018109a69c282691a1932ce3f2882e84d34e546a08269195b1b7c2418735222e107432b91a10ffa1f943ee4a9f846a4e6a134c209040e120c9ca8235004e00a424e82e519f6196420f86530832193432b93970a9a09a48569163234220648c083130c0225547288cb527062a7c6bf8ced1b0617740e783f314a12a7e32986570c022a7c6b58d731ad233a254fc6530cae180454f8cad1b1214a46b24a9f89762a7c6598d9319ea14a43cd8057039e164c8f5808a953f2a7c2948c9b1ad317745524a9f953e17746798d658f361cb45504cb58ca6195c30086590c9a153463a8c8b190e31ec85f8c8d192a14a42ee8a9e84d34e549cb8cb505ca194c32c85731aca19342a68cfb0826106423782691916321c6428c970a52116c62342698ca619642b98719270635a486e8269020e35d426a8d5b26a236126bacd571aea4d4622d8a929ad335a46b584d51afd35a626c84df1ad1) (ReplayFast.packedGroup 6 0x104c32693648be3319c0018207040a337c03581bb03720ef41dc8cf70be21a92633c04319e917c63298657029a024c40c85fc829b194c32b84f50a1217f2001c14d001600fc06080030e6a01040228ccb0be21964326854d193a34046838cb90a523444209864d105e345c3cb8c670d0e205c6854003829a00fc00185f10cb20114326803f0082002c0608ccb0a9a3502665c1470142141465f4cb98ca6193434f42ff8f7e1b7c3b540938f7e1b7c8de4003829a002c0208043008a024c00182ff247e09940508cf7197e142435242ff814212ec005803f0182010402285f106ba0b8c64e8cbf09e614242828d051a1a0bfc68380650df632e408f91969023172c689400381260534020803f0086011400580030be22042001c0a10412081491f8117199613bc27a9163095e000a665c2050412045c06080a1199614142ba4ccb8142194c32c8d252702332c28393629a4b08143298209022e196490f8576902302840a6800b007e0304408835c997f34946854811829a010402180450016061420c841d0e4e204465f83fd04b60f4a65fc413083a2f963f583a0902346044088d3681270534005803f0182051c049813b069e0d141a98be51a76061420c841d10161fac65f83fc9a77104c326882e997f0f4c38c857497cb05340208043008a002c0c28413083a099447e8cbf0dce0e845f28d3799964e0265fc0110026104c3268cb30d9505360c286590826193465f8d37029a249c69d809f1252026469e85f11a8a15342c8876b068a4d948c682650d4a33da2c8c207041216426a2c6530cae140427f86f509d617fc11a80038d4a000a6a0c4130c9a1dac373882e9a7b081c10486c30d8a009a69dc06f029a249c65f85748d4b33e41388d0c829b32fc69e8d3b1a6e32fc0c286530cae027c04c814d026a1a9469c84f50a1217fc9b99381000609ac9ba8d4c8d4b19641038653041208d43524d3b9a6e32fc69e809f0dea08d469d4d3d8cb2194c8814d39a67e34e269dc501268634e66a793771a6534de65f86590ca61bac67a824d05aa440c0604cbf997e050c0a380c100da104c32693651931349666485c71a0132fe13480a1013212ec282850709de014c034806d26e64e0466586eb19ea093416a8cbf1ada33642e38d86997f08c437e8277197e328c6a68d4b1d46333a665cccb1a4a171c69382711b0d349669182711ad9332e66c8271199533d616492c899db1bbc8fd4ce98dca3bc266ac41f0826080c10480e101ca012416c4ccd8986128a661c6590ca6463c8ba8576995b050c8b24ca9840e082411a807b004d3296840857285ff19643298209040a045c17f856c98eb0bdc03990810cb2194c65645f18cb2194c63a85f1194a1f0465482f7195b32842b64ca9994a17c43df8cad027632a463e4cad8be232943df8209040a32a46868cf918fa01a408b8347094a09c467b4cab84e23c6a654cd0d04fa33e2652c5f118ea3292653d07708c1329606080750cb2194c2b680c100e601a463e87bd17c52a7e6a784cf1a9517c663a8a9f0f821ef42d08ca50b52030400585f118fa329c68645f184d201bc05081f50be1329e26d84e3051e35249b58d4c994b107c20c831319f632e464e8d111a1a09dc2c78cf91a0a328603d9162993f228c4654a9f953e31d663a87b30f6a1edc06086590ca6327c63e90ff17c5327e32c86532201326667d8d0d04ee33e263ac7b70f660304039806923052f9620c841d07fa20441e94be397c634cc1478d3e97c709d413e8d4e96932fc462083231a6609546174a9f8cb2194c2b94a99851634d253bc01900361c1c9cd4a758e6a1c4c20c841d0dbe2a7c88b87fd079923f636f872e91f7030467d8c9d023a049c65c806918f9236e3ca8a148be3236c2f884c109ae35e246dcd671ada132c6b545f18be235ea2c8c6b50d6e009a134c6e9008a13ec9b440c184d233ec0608233046a4cfa060c0c111b6010c2c88a7719f5236e2c880c119f6081c1048027051a0a0c13b88db01321ad447d48db8b2233ec1048207004e09dc14686b5231a05340608d41083e104c47e88db05ae093c67e935b19f123f613b8283051a027c47dd18d19ee33e467e824f07d6462246dc6c30d6a16d42d6876a8be312fc6c345919a1a09a60a680c11a82196420f865308321b7c3de85070e5e1c1c386870b061e47c42bb414d9a8209a40a685910be223ec6c045f1818209a42c8814d0e2633ec6a091890be21bac021824f051a0fb46ad45f18b22236c67d4591818209a411a86f514ea2a642c884c709a6359a2c8ca9914ea09a40a6871304ca0b8c67d8c9d02561db406082350dea094c2c88d670be21bec03091968b2308241038269046a16440138cfb029a0c2c64e812b0cb2193406086f50a9a14a40a7896c8b2333ec53a87ab1a8209a406082350dea053447d8c9d0256164447e4a9999f629d413480c1046a081c1048483004e010c53bc28319ed23f602188fc94eb350413486590c9a030411a86f50a9a053447d830b19f6327420f8207082608246b685290aea120c013804305ae34a4155935491f70c2c32c8653195a15ba352c027090615ba0a6c6a5018209a411a8cfb040e08240a68d8126fe120c013804311b70a0c78d414d818209a411a8659040e194c104814d0086236a0a6ccfb018209a4352814d0cb2193411a86f50a9a)) (q (ReplayFast.packedGroup 6 0x1cb478d869909be1a1c62c4195850a0a046a382e5032a107c20c83bb24f646020cac65305ca35448be8ce5045e1c3411a86df083a195c6aa8195102a1bfc6a586071aa61f7423d85df0f9e1b6c0e542e58e1a08d49cd881926cd072e3f98a350e621b2a0cac48300f6206465480c11a9a012c0238c9882f34d0469993491a3900a66878003005205e40ca8cb91a0d0656209864d105e1b7c16487eb049505e632c8653078a164c3ad8179078e072a0bcc75b05ca05e43f8880f100e065467a82c900164e4a0e5c2e50eb635f400184f10b26072c6c48659078a19343298657198e12ec0bc85f1271e34ac37a8285039e32d46b0475b8e1a420417c801b00ee29d413146f580aa32c46c9811b216645da2f8ccf5009a129400591751b12336c2e38d6e85cb194c3b68593078a196417283c789da15ca172c3c505c9072e1018209059e072c0a2850d0096152407342e58cb2194c3b685768397080c16782e501ca012c2a1850c832b34ac6c98285101e35820bcc6df0006107432b8179046a0f142c9870d18ee12ec0ca880f22fa205464a8c7b0fba01740e583a5234246241318c89003629dc171870312321b2c64888e10e62250c3ba41cb800606544078c9502f2205464987cf0ca645f463d84f10cae18042c984bb078a072c03d87f9191106560bc859300060f142788657032a31ec03b83c722a6072e8ba8cc30cb2194c86b8572832b05e438683c50cb2194c0ca91a104c60be42bb4195830a104c20c864d083a4e241e64179800613c46468c8102f2065463c81cb190a341c1368cf50b8e4d4a0e5cc7b18f232340e58c810ca6106420e8657101e18041e98c95075617740fc8ae4832b000c0bc8c7b190213c464686530832107432b85f11a0e203c30083d3192a0eac2ee8c3282f3000c0ca81791a0e17c60268cf482f3000c2788c8d101e079c2f88179190e20542e28c9282f3081c101804f07da05e22f8c6530cae081486181bd00f217f20cac003082619340ca84a526ca341a252c05119e906560018c87000613c49c640299a1e065437582c900521d6c2788cf500a201342528d6b19ae362a252c4a519ba171466944a58b8e17246b84195832a34621e2cc7500e61bd20cac003199617c40ca800b00e632ec1e2811902360b9465743c589e200a40018ccb102234842f88d87032a01ec6bd85db099a34a401781cf00ae46920cac4f10052000c66588111a4217c4694802f1b0e073c02b86530cae46046c88601094a0654427808b097613344ab8d7a832b17740e780572216217c43883c51af632848d082e305ee0e9465d91b9032912960018ccb0be2080c08c84a51976046c0918caf1b020b3c2a180e49023081c3298657040a01dc1e383b9215a17f40e146f5827e12922f8c28919ed00a600180290dea17c468246f5990a1bd46474029800632fc2788cf505920134024800b0052014484088110f8246cc63e8003197e33046858055194a361c6af8caf1ada13640ec80a70236022c863884f1af6217c8e48ca0994b0a446688d570b8e3572408ccbf0016420467d44f18006104c20e88111a0213c43758cf505920134125839d102632fc63a8ca4997f32fc6478c8104f63212652c659102213c467a800b0ca63292685cd610522363a660ccc505223302278cd011022000c32c86531a0e31d46858c850dea13c46474d0b9022000c6808d0718ea19643298d0b09e23412685c811000634046838c750cb2194c2f884f18b2613c42b74d079a1631fc640826d1909340640880031a0220646834d01882619343758d009a0f19643298ccb18ea3294329865921fe332a172c20304120b92680c2c90eb620ba67dc6530cb231d42b94cf9809e4dca665ccfb1996323a408ccf90b46344c68c8d070dd633d4164804d1022206440993929023082410390d11a023434664829119fa1d6c4084d079a32341c6888d189a2734640058cf51a25344640c8d10997733141448cba9a4333c41448ce09a33000c63e4cf9800631f43e08d130dd633d4164804d04960d7c1fb8413083a0e744098cfd0522343265fccbf19f1344e68388190a0634462c98d0b9a160a1413c8d189a1734d41378d209a0f33dc1448d0c9a0b357c1448d208be30a442f84cfb99f634fc1378d2899f709f41448d1899f3357c13e8d34999732041388c7e997f0a4413c8d3e8deb0a1c1488c7e8be3323c1428d288b271efc38688fc894b082410282f7022d0ef60f2809885cb0b3c06f414d8dd60b541264003894a17c4001806b040a1efc1de8235078e1c3437a88fd1a0214240a68d0b226e0b92001c5f1094a164c0018cbf077b0ef467c4cbf98ce010410384130406106420e806d0e1a46241e68807073606022c9c003083210742f883bd19f208d4036870d0dea46241e6880d197d12961de8cf900da000c67d80c1094a164a1dec00319fa09cc13683bc9933333c2e38d488be3000c67e8d0d050e0a341deccf718ce33ea001c00303e207d41de85f1046a1bd465f46a587e646222f8ccb90be10ef6034806d00de0ef42f8cc990d4a319c67b43bd8ca6196466540038cb2194c00185f1077a01a4036806f00d6338c67282771a090ef62f88003040e0814060803f013e46342528d0719be06ec0dc83bd0299341e69c90df19c233941418cf0894b0b542524d0599e2332e53b85769973) (q (ReplayFast.packedGroup 6 0x41e23a4c7610f311a9e3a586a70e91351633f89569a871cb42894d41a5f62d7269fc741057134f63b182da8fef0a943fb4d3b8afe4c5a3a8c5850cc61d4264fca77193e4be269cc41705bd34de3af847683df07bc29c4d35895215c2699c1a70962180a698c57f1a5f122c29945538c9219542a94d2d847233c2695c25b128d34a61508420848b10c412287ed0735349e0cf91ec99df01a404e488581ba33ba436c86d110934961ab87c88223044489d4d238892087a690c113237d34761038367210d042608781089a33090c0ba839e9a2705dc9884d119d4a4b447ee4cc381de11246614d0fa25e002c8964d0d80ee0992685c16f02ee009a0d0c1a10cb1341e83b846296e711042218b729a0b4cc429c4c938c46324a084c109004d34060b6802699f7144c29f85108fbb0da43ee4cf787360e74026824c99e721ec4664cf186ce009a677c66d042d338e1878ce3062533ae7bc8f1b04e23cc2673ce8b1d1209c474740f1a13203c42104ce580923ef2671c0732311338610a8213008e44b266ec369084132a624084830a150e8665483a0912b121444a4cdb994e43ba655ccab1fed336683b845c99af10c41c2911499a7012c24d4cd18cda3e042a18214999f02d40994ccd8cda08542a18f42999701b41304cc786b63d3a662c0af054d330e33b821e998310dc06e82dc997f03bc0c682189977231422e4cb988a6108265bc0491d9d32d60c98677043932c61f48464995f1b2c651825b079532a620d82de994b0b6c16f829d06b9328e3fe88010d951dde3bb877b0d95326e33f8572993310c41a38245053a0b6264bc5a10f89325605d932a992712a430147798ef21df43654c91889243c237cc4bd0df10f1e28383c6991f1c648cd4c8d80c246aa645c00d228529d63768a748ff3113c3fc44f18dee13c2644c3292731321e21792e2990b19dc99c4b8d823a2e32641c43924e1320637191cc987b01947cf4035806a30f21e8c15f07a12a6633d8a9890c319ec4304799886a1e623adc6650eb5194e037865298ff00f48ea4c7b80f24dc24a9c70b12a531e6035913698ef10dc91c42d180920b42273c07909cd246622791c285d31e3c38082e90e661dca468c20311a11966341891884a31bac128438b871619622f8c6ed0be131d62418ca898db01447704bef8a022fba4abc07b12ad3166028914097c7080c21d88330eca1d4c32d85bf0d952d26227932095cb19842c0868e953f085499980e2953314642cc857294ef109419a845c94eb124c33693129233115408a822c91f706343494871836a48a2430c6650b321a622f2c5e50439217e1ee846490ab087c9168130907719dc0c7821c9023184c34847f9869e11ca3f9c6830f5b041483c47998fd620b23bac42f089e4b8a3adc5190b3215423abc585025d1d46097886510ce41d44789245043d1cc602792868dff19b410a46f58ed211da355c59b23a1094602482d504a119660ad87d48ca713bc65642d38dd60b4c12645f1809e126a278c6cf23c10f4e3718604878f1c3476385b30e5d00ae103820900550eae03c85fb07550f1603c83ab8bde4d721c8c597228d0b963b180e0832b006c890417994ba05a4522402b8466012401340298da61232001cd0f0052000c68c8be302f20534060807b000634640bc814d01822f8c039802a82f305e46a782891a3905e614793568057346432c86530aee1cd4001841d0cae2f8c389817921be065414782811af633146788d2908f6016c09086eb029a0304657801b001600ac0539117049e09341c78391055233643ee81c702ae0eec17180f310c2218c42c883b11c2214c9ac86ab199a022c2918d6d0976433a0cac00302f22a7c6728d4b1a9e4dbc14486fb1a3a128c375814d11ce030447d8ca310aa002c015808b26da071c667417982f20a441478d4682f31e646a74003882619349c482e502f20534060800b0dbe093c0018c7d032a355414582751ac6350c53b870d07da0f1a172c00302f2053463e80c100ee0b9453b80c100f2196432980710aed06560018179029a31f406083ab19ca326c145827519ce338c53b870d00f601cc679819519d632dc67784cd0b1d0eae1d5841d08321c341e981790dbe0534060800b049e000c63e870d05ca1c1c20f8419061e1c2c40c872707ee4a1c9c88b48875705e40a680c100163ef436f824f0036000c63e82330ca6107432b81950c020f148f48a7707221f7436587510eae23f490283ed078e13c403a938104ea0eac6a585df186513c606084ad00f90f1e20f841900e60c4c13143c58dbe05e40a680c10016093c00d800318fa08cc20f8419083a195c1e682e500e6098c18987350d961f9c3ee42e585ca2a6469942e584ea09e46a341cb895a14320cac179029a03040058fbd0dbe093c00d881904661b7c209841d0cae204c3ee839d0d961d4447e862f26f50536024814c82f3000c0bc870d032a320c63f827f190a45f4001827f190a325c63d86530c9a195c40c8815101e18046468c93192a17740e587bd19161a643438c6e8397000c64685dd192e194c32688fd03960b9464541cb89f217146434195800605e438686530cae065468e939d22fa338440c8815101e18046938d2d1a5e17740e588fd078a13e42e28d22878b349c69886530c9a3c6c172c6990f5a1a1c63641cb9a4e34c4329864d0f7a) (ReplayFast.packedGroup 6 0x21ec15a81db053206140c68bfd100230d2123cc73067e28e451e91ab18421e8c9a08c5107c62d7421b86f5260231a43ef85850702091c5824381823208ac1ae8f3d26664bcc0b581e71e95091e33191ab184231441f18423040a020c0b4935117fa0a7422a842106c20e0445888b310d623dc43d8131260a076c075824718dd4d468d58c2102d2198c628842326a2117446388cb115a240c435829b260a04c41b18c6f01d621c461a53418f464b945ae47a398e60cfc8d58c2102322f5c11e8b5d26820d7c3d1534196ba04649c0822b06b10a5611e833f01060f9c14a52e599064e0291dc217072e0b5a5eac0ef10a9226611e8bd490974b9423847a7a4764af441647a3a60248ec78942958f460adc45088a51132212c14a87a726551e8e3ce87a3052a4d049955397847a3c4a400c42f07e2200449a825b079d4e56217939388964d8214dc423070102de14d80b705714e4607592c8a71f036c108538da66604229c5c1b50cb14e263fd85bf0bf93eae0888fab004d4e1e2bf8132a70b05a49825383888e30d241fc299084e20fa9c0c42d1cdd33063b18cc0a34714148d152c98cfe4b2464d537fa5e64ccc0bf537b8c4616e29bbc6830406426433688d10a3242443a546f588721bd2659c43919654dd61eb8cd8a6e710e421045658aca47429b8c01f0032045a9b7c7db0b820dba9b6c761262620b29b5c16706f90dfe1b1837ea3cb191c8f2536989de026a3abc32d0ead4d9e24585d48f8f1f342b287c6a6c7189c4018822a6c30fc4237535f86d60f329aec75f10554d6e21f8c34a6ab19ac9aa4ecf8ebe3b3a400c801126934fe44f8d3ea6af096c18b53558eca1fa441549358cd611dc41787530eca24d28bbc66b0ebe14648bb53538d06103483c5351888231429a7c447116e41d41d6821904a603ac1864305887e29da057c305015d4d2643d88b2a68f0dac21053438dca093a9a0c89910d14cfe40181a9233e32847474ecf8efe3b3a99ec43f08c1058e0b1836e996b111c65a4ef580a23bd299dc34b22454ce64578882a62f003c00b8098a6270b7416c80491fa94c4600f801101c143868708f58a61b09c4731530b8cd63532971c44d069642c2960c43525813aa62268c869cf339e4709811b1d514b3e21282b4a59315dc25485b8a4ff109415c527b801605ea8f0c0e923c149de1ce804d073549c600a800b01c549b68c6882ca473008400980dea45b03ac77b5229807e3b1a392c5a10e4a12ac28752278c5e1452906c35f1e7943f607590fd062d480e3bf930aa3f709ec6ff451d8546032c28e4d5b895219fc6ad5165a59e0c42420c1b11081091e0c2916482ef05dc123839ea3e30a8c966430f846e08d418751ed8b8206e28f5d27f075947861cc86ef0499350e3178d42a3ab0d943f687e7195d47363c087830d9543760d881ab004d37166e280770619371686e83129b2737546e382711b891aae335875f0d551cf6335882e87270e4c98040af815e1cf26c7cd8f1b26046c0918e749a2719b42198d12a393170432d474b8d0642343a551bf884a118a8dec88310f2077a8dcc5730ae2147c9364d6188a63582377c3990dde0e728d9c079037d32e61b28cb8a357353c5ae519b83be465e0b392f29d4b19dc3078ea4a31b0e6c3758cf6a30f186424585cd2307190c2974cbf997e30d23a8c0ef0ea1460603881b8a2ef47442a5913d809644f28b2c6810459458e317872d1049450e2938c7ea20716ec88151418d064c2a89dc4b30ad944de1438fe2a24311245cc51178b42350a6bdcdf31bc20a1c6fe4d739ae602720fbcd7b1b963cb413e8f58838707fc0fb8627038544560c281dea20f320c7a75103920617421c9c39325e54406478886b0a6a04bc28b930ca1ff16f42f2c6770bc943f68d085769f57067c7384de39bc63eac93b8e0a9bc7378c13e82891f3543c633790a1059e20ca870c2711e59437e12e8316a1bb1e0c8c4830ca1af0694420438988360e2416c50c188420b041cd50bf8fd64252859ce0d1fca09bc7d64e8988620e147444de39bc609c46f84d638862090c6b150ad889e11c23f7c4310fde1d9c4164ff78ca203240594f9f85160a3c13a8fe89e9704447384ef7895615c2770c72310453b3e2cd87c89d5716fc3fd87e70fb93a9e94a91869d4b16f42f24e8f8c4e180a746c4c11c493a26160842085cb0b9416b4e518a7201c483c4e43886205dc06c820e9b4b02646ca8041041d36767958e8d05d63d2a114c205045208926cac03f0131364e6d28e4302523a9a6c8c6470c9615da6c7cda51b3a047c7034d8b8952362633f856c9b0f00fc04d4d579aae37fa6c2ceab1c32360e0348099001a045a6c0c1911ded35fe8ac806b013135f66be828504f23c426becdc704da37126bdcd7b04f609e46ea4d7b9e6a0a446e34d79870e10826bbc58b026135d63138d589ae71cb479a4d719fd637fc1428fa49adf0a1c7884d6d80d606fa6b5c90310ed35a603691889acf171480e4d658c32078a6a5c347053a352a64cc455210d1d763ae8c989a9711546a54d6381b20b5a6b0c803036a0f326afc0772395357633691d09ab747cc2ff4d598e2e42dc13080770c05355e6f782711c81355621f83df08c1354e79d8ccb1bbd35461b3839a9a9f1fac9804d4d886a4a626a5c77f2181352621a8d369a8f1094590474b8222))))) (q (q (q (ReplayFast.packedGroup 6 0x4092821c01724f53f2e83585c520853f167e584bf1f895026217882ca80f197c3399305238a1a2a0c5c44f031550160c68447057543d631686a08b3f167c87a5403866e46fa9eac7eb27a950063d7884912494ffe19b845ea7fb10bc69b53fb847a3c6a9fcc7530a354fde03990daa7b34f642b850f1887243c2645c20319150d8621c83608443111c1105229828248a28f8c42d21591fe621587f88fef04348f847818f021fda20fc41f00061d0420982dc97c719bc5f1529b884e4a6a751c0611d45264e03889929feb0a0c1358ff4a7eb200c2fe53f38bde4f7a9f8c441087e2f829f7c39b23de0e629f6c1a923314fae30a860b14214fa6317862709710d9e0b68366a7cf381c1378fdea7cb19d43398b96a6c303bc9b053e38cea29b26cfc4431075348e0778d228243363c090811d024a367a9f0c457084117fe33f85fe9b2f04b40958d96a683193c9a053df80f212e29eec0150016037a9edcfe30d1d4f6664d84b899a7152466953bf8c2a4efa1d0c3a109293a9e36582a11d4d4e0e70f93831c694f5e35784b8a7ab10d441953d3863e2efa9e8c329066a2e9a9e7c415081a0e6a8cad1950aed4f36348863708c94f2e00e800f01c54f260ae817aa78f09ac1408df8a77308cc9dc53c58cde20ca9e1c62f0a25448e21491229e8f37247a3827d1e554f06255871a9973081465c53bf8c2e29329dec2d526054eee4b6857b12d544ee68582129bfb19fc89d4cf19bfa33c29dcc23705b14d469a88e1f270713047135351899e136c8164a65a7060cec5324d2d954615ec54e4b278866342c696935086cf17041b34b1b964e2c6c1948b14964f0cd418f8b26a76f433c249883d0dda0e7a9dac66f19c14ece30b8aba95db185c3058aeca76329ec541831d15250e8602883a0a75f11245f0438988620e227cfcfa91fc209bc7044dfd9f3e37f413b828d1be537f67cf8dfd04e6385a2a5c66b0a954eb62198d2d073a0e6c1198d0a9bf74eb46fd826b1bd54eb614082751f414eae336854a843719d4426821aa75303440134fc78dd6488a1b3c3671f8d2996532832f270543868708f14822f00340058116a74f240c2e64d01808e34029d2cf830df63dba9d1c6e90925334e3748cd2a7373d14799826b1e392d865b0939aa7433354060539f80de4e76021809c9fc721fc10e42bb8cea0aec10e4fb381762c42705c6730d1935ee7058fe31f6609c41448d7a9fc7382c148827b1af53ece6f2827d1f39382e7058fb304da0a146bd4fb39fd209bc70b4e0b9f663e8c13c8dec9be337c47058271051237ea705cdeb04fa3e826f8cfcd1c6a09bc7fc43a18862012c02783a099e333c47ee8fe3052237c2678ccf11c1609ec7004cf184fa09e48004a7d89721aec2e145f380ea1c5406084b90be615a2537c26d1e2529a65348a6e94e310cc101909919e21082537ca71173a0cc453e4a69867629ba533ca6706764e72533ca67064629a29cec32516dd1bfe06a86fea7372dbc18d8b64a733404c73b82b11f514e3e33a8443271b1a3c43f821ea7072d941988a68a6c311249a643af888a0eba9a8c217004e4d3e324816496c30c8c1978b60880719d42218402a68319542bb52eb92121a42537c323065e29ba95bc6730bc129c6192831b14e144860829322844319dc0c982209a3f114c3f94d1b88862e62176c31b05d922f66108b5d085a02e46398aa70f5a4ac45cc8c69248208045fe8449257644845fe8c3504aa0d8c1938bd7107208f421382990e8622f468f8d1b2142468493e92d1028a15c291dc6e70ed5460644f82b4a243034c1a7820f216a105c16b8e3185ba013493942ed85320bb26c2cc6d257a452c2a74d058c9a4bac0014ccf8966181a65fd2ad056928de05c8aa68f5b1a0c22787ac92bf1f7c4174885847a302242ac1a504b20f3a41cd14b246e083a0cad371032a1b2a41bc6332301200606c8171041d1e8e3ce8e308ea33f5412786eb105918ce00e8017022d06560ca8021022d0e061b7842086c31d9c3f4882c852b1f641b7424784be0f3a10cd2f302d64e3499241db8cda05c49c7418b8d02341205cd1ab184231cc19f8247173202e4628842308860f8c22e88c7119623c4435818b0dea31a42c28b5d03b64aa43aa874126021b9c33786f518d228e451e8cb30d964a8c099853300fe021c2448c5f0c5e12ac393851083b746ac6108c5107c6108c5cc844308ba232c4358b050106333c850418b867e46ac61083e30846117446388ad113e2f5c5ae930125521f7c3a092b6830f10dc44240b9848e2e64639833f16ba10b40ed92a90dea1d0463480b9247e42849178bfd016a4e0c3a840b98dea31a42c292a90e824c04337842d04062e6419f91ab18422c1404183e701720a741a1844d084248ec1b080b5026621940c393611869061e0c6934e817346ac6108b0507ce020c2c2845917320cfc51b8a3b02322ff489080ef052a2154098863d0c662194433907511e2086429785350316061c01b80b91072257c41b83f11b090a568d58c2107ce30d465f8363031a09548f541db96ba10b41238b9918e60cfc8d58c2117ae4aa43a081db160a4bcc850922f02ce02d49528c3483b746ac21687a718422f5c11e8f29235630841f3808325521d0498087df0cde08f4213842d067e28e451e8295016a02ec10b8c6902ce0e0c45888b31146) (ReplayFast.packedGroup 6 0x122c51450418d6a1af425d8483206212fc26b872f1c5128ae30a860d145540fe24184871d3140c62408dcc92eb02e44ba502d9c36135c71450298902120c26c8f5e9c5b120c2408f631ede130c6e94e27890612048148e1f1c4e12f471650298906120481484c909aa40b2814c483090240cc2619044989f120c2408c4ea03f120c240872d0c5e025c288501d8cea111c9ed50158e5a142a803c483090e4fd2802c45520f13fc6332932e912b19ec44a4fef8cf6196a7f2c48309023f947af84c71ec93f9625e84d31ee138967f2848309023892746c4db1d1938967128e1b098a3872712c4d1097e38927f2c4d91fc9313e80f901d0982409a518c9210d2128762148c4e932f120c2428683020a15ba4c7c42908e525be3058a310c2e16344c7809712dd26364cb8a1d144a184c2c6898d012e25b24cbc5810b0628c44bb8613012e265a7f2c4830902137c266902a80bf017c2698e9a876f0edc8e94fcf8e6a1ce41894fcb8d5e1ae43b54fc580da46ba7b3c67d0d3937fe66985f1042d177636b8dfe8bb3176477385dd1ee517662ed85d91dd93b067b38eb70b8a3b027b3c5c90b8e3d9a7dfd0cf01ae31b246ac4bd11aa450a7dac5010dc624726b8c6671ae131d60288c75266d3ebe0fa809e877b01ac1de4fad89de051c9cf46f980c2047c37c494f8772253a778c061238137fe01b8dfe800324cc49890af22160002654c72d19513b7e98b817e9cff205c2384e7d809a479a73dc147014138f63c58a429c571c1c90d4e238f7a1cba3a3c7330f121d1a44bc89704ad17b68d085ed12ad383609b912c9bff14b42464df7a21647026d0c7ff0bf935c6217882e9acf359c26084cb1cf9359e73d84d71cfd3396036939c989f0fdc99d44a3885a083a000c4bd0a4e1b5c251800109191e363c6873305621d1a621cd93051209f47884bcb8cca25325dbc42b06a211ca36dc4430cea43b2329c4350cce4a622fcc67d089e14e2120c18d21de0f6c8de403980721b6c120456b80d601048ce409389761ca4384880d0e5e024c009800b002215ac022865324f609948c485f919461ef43dc82a50a36438a329cbcb012615ac022880f00a217ca2fcc5f90ca6413426490568ca7133426f904a8bf338f471984c51c5517ce6b8827919c915ae049801100261ca438484bb0e5e2f2c403880d0ad6359c02080430be6485c93d87fb0bf21ddc75391b90d96194c09d87bf01421e0408b8b4906ad194e3298dff09a241b42e58ede8ca7403c13f8f1a8be7194c825903109a241322b5c0930e521c2425d872f179620343e18bb7008615ac93d85f304fe313a2b5c093176e00fc394870909761cbc3e187bd00860b6c406801100262f2c621856b0be5313e80a9007097e4012621c7290e121cbc3dc87c30f7a2f2c40792170ac21fec18885a90aae1b2c39f8417082211bc5348fe504da3eb25dbc7290e1212ec39787c3179620345db8da081271ca438484bb0e5e20340498c431ace1f0c5e58c4f1b4336846fb927b1bfe13647fd8275202937fe7f78273200937de81884d92099368639487090e5e1f0c5e58e2b1c1a09cc93d8dfe9acf359c7118e3d09a238ca6b3cd6709be136481c4d67a082135482b4ce584da37ba627c4bb09322ede5db8e3d098641025dbc4bf099a388a049c80d1886024c7c38829897e3daa329c653208212f482b4653893a13145db45f39f8a3f4a2b5c26d04fe37dc7f04093988620340498f750ca620a2049cc43100e20340499031209a171482740939ce61ca438484bb0e5e01bc2d4809f242e448440187fb0906203c40380930182313c083856b0146115c3e485f3265920a67c38f6b09a23e022f9c5f310524262627c0930e1212ec39785a9029d024e38484bb0e5e16a4049891d027647944154c438e5212ec24c4c1f858e31b2609c2c719c9303e2838ef098171c1488e4bcb901e3d7246cc52d006e236448d4bb7a07212fc8254b4f8916173a581cf151e5a09bc6e54899807a0902442d06b1c791ca65a788991f961b8c36f87290dca1cac4078807101a4aa43cc836126aa20ac3338885176e2c0c59c83e3181d2c0e19e8587106a18545819057202a3f4c83582b1231616e40a38da0976f2edc5e48bad106a18541f19024976f122c5db83e3175e20d45e0c61520812ede24590190c2a2f5a442c88517522eec5db8615091640fc80c83771f7522164428743188d2216442848b180a310c11e86151f9d221681e8fbf0c2a22125a7cfcb0dbe1cac5a792a916812d3e4068807101e1cac37286df0dc622645e583e3169e302c11e83611056199c5e04b4f87c620d45a79024981f08f46054bcb979620d43cc8c2d1825302e7da8faf0b8a3ec25e5c79906c24d545d58c0f0e862c0a44ccfcb0dc61b7c39486e50e56203c403880d11312d3e6b3902891334aa43cc836126aa20ac3338899189e31146058bbd187e122c11e86151f7522665a7889907c6308a44ccbcb183e185444c4c1f9f6a17147d74bcba0323ec460f823d09162f2a60fc48b182d226644c8c1e9f971b7c40394089bef3fc425f8fee9beb09b46fc4de99c1e12fc7084de79bee12fc6fa4c55847a0f9c7d34aa19bce12fc6f44a9b98aa2a6c2bd8aa098ab16242c18c5496073f2c8374af79606185457b4a958b0e163454a540b828e028a93dc95710064682835cfd3050a)) (q (ReplayFast.packedGroup 6 0x19fc0dd904d146941be83386bd0d861e142b18483090a12044be81072112153406a89bc9fe319ec3328ff10e82000c846506b912e239a512c5870af62892833d0670c8e41ac4de906d8d861ad421d926f0ed620c2835c6bd0d861e1483386470cf628f4835856312da3e02835c6c30d6a1ee491f8e868ac7158c833ce0313793ba624284810cda03742a649778906121434181150add1d16436821e8bb720a451e86c30d7a120c2408785045626f483289771c064bcc21d85630cfe143463c8a430bb625f4920874492ef1b0c35e8785045626f48328977105228f45218a290b0226f470185631f0125de2418485090219b42cb850d0a9a035470192f30cfe31e44be85db905228f42418a43146a16347b68f770bb63ba22a5c485090225dc3b4854a92ef121424092390cd615324b6c96d12ee160c5125065812628627dcc66d1f7141461a0813092db16044b6504f9b3e41dc9a24fe59fca120c2408f611eda13047bc45e58c6a1792826c18f1dd12a6e0c990fe952b2a6c2c08a94a08f120c2409047206a130470ec4cf1c39411e241848120563a348234fed887640c47f6504591ea2492820c61310fe367a7f6cd371fd940fe0758579271d18de31b8460a07b41d465a503b8f8635ea74cd31b0d1533c60b4824090ff21fc345439395420e4c81d4bd588922f521c9c6f525523a641ac926b19e20e4c012937e99e3006c9548e99002619bc98086f506b249ac04c86bd04ca10ec24180250902353c0bf82170a8633c447e88130a1940ee55092a90d861ad43b58c8324d62a8495486c30d6a1dac641802501460e4c9bf4aa1a6024aa43b093fd0cde10ec0108a9f06aa028c40b80931432120c2408aa09c4f1bfc9378e26a0671a0c70150318ec24aa2816c75f255140a6337843b25523fe669b8ff8a0434a6c463501988721d8441650158872494a809c44108b94026847845ca00f08f41978fa692eb19ac4ba5003a5523fe63b08a9e9fe710ec7f6c66f00422a7a30cc6190112078a7e6c8c714ed3ee606a854c9d331b0c35a92b124de1daa743c76b25ad39de2458f609c77009400981809c731d8496b4cf78fd633da71bc44f258138d60b38a969c5b19b406a82169c4f1dac9544e258cda4bba70fc7eb1c2b10d41ce4e0b89863752702c48509021da406b90a69c07080c337908c9bd340e42968e849bcf16a47c04db58e5a1f3250aca0d0b0228524b6c58d12d9359e6ef826f1e7528466be8b0292df024c508848309021a3434785790a1a4fac24184810af240544b74cad8cea273a508ca1127d6382a550c5b5202928ae03f8510940b16842854975890a120497b48298cf621144148093135920a6333859e901f0d0c852478f939e03bc4f342db850609ac7fc409385b61e3c04984bb0036004c41483fb101d20a600d8013013d116e227921885b7499c22d82db0c2a2812407d40b01391cf61fa91228b6f0d54935445b85b6024c25d84830036004c240878f013a051c39e85b71052203c25f8f5308b63d02407cf5108b63cfa2dbc4bb0126006c0098fc3013a0b6c35e86b509061cbc40785b70c0628aa414c2db090612044148f74927f19f4422c6690d391cf642284830e7a135c7b84845890212fc2658f648f1f0b6c3c78483097e13447b6478f8906120416d8f61098a3d7a352c64704250b6e25d86bd0d6a004c16d824f049a1a943a4872e8d4b12047b186a509823e0a352c4831edd0b6e2418f6f0026006c25d8093013a120435282db127e051c80884c120050b6e3528013003612ec049809d0d7a1ad424284810e5e21143c784bb0d6a1af439780130036024c04e8481195a051c71185b305b639dc8018aa12025211625d86b50d7a1cbc35280130036024c04e8845195a051c7119398908b024c25d86bd00361214240878f8f1e04ec3dd93d88f1f402425e90028d4b12ec35e86b50f1e211471186a4908b12047c184c11ec51e3e18c801b012612ec24284810f1e24fc65682db108a25d481d90651d0e14b485389d6908b120c24088450982359c157903c908b3f3415690648f1f1e3c25d86b51c561a96009801b012612ec04f86bd0906120435284bd1f7236d413583f323123fb2352c6bd00363c6c135827f1fe61a94810478f8f1e211418c87c89b6b3eec13f9018908b12ec3c78013003621140494aa18a5a275a3c7c48112ea0c6404984bb0d7a1ad400d872f127e1e3c65682da92eb13041418fba8f1f3f348329067055a1e3c4ed493f927e40cc2609050927f131c25e903a908b16a404e47b994861d1641a8a0a812738b404984cd20511cf624184811ebd024e049878712ea1ad4012801309022a8470f873d0f7a1f0c3dc92a90f3238dc7048e39049e060436b87331bd636d41568745127e211444c827f06f6385440a8e3a9543120c240809312ea1ad40098e250f7a1f0c6f38799049e20545508de91c0a12fc13f8e029c0b09fc7024e258906120481684bf099638826f3d2671456024c4ba86bd0d6a120c00d80130902121c3de87991056093c3238aa10bfa401c40791891bd209b46f349759c4a389a39ec48309024e0a049ce2d012640c49338483097e135c7148807207e28aa049d2670126175c5158e2c812728d424184871d32499c81890411c4e120424193511c6a4114049873d0b3a25d239eca43106a282c217873ca08b) (q (ReplayFast.packedGroup 6 0x28d44de860b04060aec2018671032603ac3c7892b13fa15c4467906f14860d04774846313be108c18189f4890b1b1c51e82410a96120c242867f1b1640fc2bb413592de25b43638135147925be4de9301004a25b44e78a190126189c51a86090d8e28f412084430cbe0aec0c989fd07e61fac40989f507c6313a4b6d0331379251e94f92f2912b040c9924829920a23ca315c025112a28f43158828912b004c7f687b88d8f260c01246c38b1a0d049e646718a96120c242868d0d2219c42bc856c8d7b163434846b5853a0d1418943ef88460f9423043938d024012012c02513b226f2120c013141504d6241854b0b4615c408380eb090a362c32f8cad0482247c83a8135139d0906346860912dd07be09d8570826b087c22489e68027004c09a8895147a38140f78947069e32b451489cf24d64e54330899b13fa185c43f90ee83df3c1c5218895147a160400981351c0a28a20cac1ef2159004e78381350856225451e854b0d861af435a84830d8e004c4a386f512da32b44cd83ef0726065432f8d910c2e492c6a6824087df0fbc09a4947826a4b944de43ef8686267a009c9bd026a152c00989470725008619f801b810604c2009c1350a961af4009844d06860a741f78ce28027009400d8013004232f24a3c44d0686251a4e9cf391f220bac74a49b781a60b5a4bbc5b512ed26b60c6901c933f04d421593930a961af4226829d19c504d609a89bc932f4c6434541c386924e5209ac6c30d6a2a843378e871c0622540e181350cfe18c483241358b2e04d24c6c617263925d66ab896b84de0a247fe48db9ace3ca21e8c3d10841212e750884b04fe0a0c1358fe89097267c13691368ac71cb441141c38eea070c35e86c30d8e1ad42b1926b0696065409a87c10a96120c6c892d68ac70fec0e1842f0903212c05141c3826a49ac0a281470d6a009400d842f214248bc1fd8c870eea10540e18cf71c7504d6241848112d604d42b180970c5e14322b1c563026a121e64383fb25cd04d6243854b0906120455f88db12d6121c09a897492ef1cb43e549758026008406f897512d504d6241854b0ae2120495881350a1e1cb44db48db890e1e1c46d896b137a3ee44bac483003612049808d950a1a204c287496b9432158c35e86b50e5e3f9246dc485090215344bb854e8ac74ff4243c895147a152c24184870ac61a8c4b588db085e20bc409906492d7289450a48db912a28f4243856312ea0d5454245638ac63dec24388db0d860bfc50c80931032028a46dc4870d861ad400d801311b61dac54283551542027482389ac91b7158c243854b09061204824905f206e4164260896b131a2a1446d900c931b1ad4012801b002600841a48cbd049a32aa4b5ca0d13a6004c01080e31d0625aa2b1c7410a96120c35192d6890f1ad4009898d090e093478d4487890e1b0c35a85630ed626342a592a913ae265c82f90590f2226da4cbc6c30d6a158c3b5898d13ae120424184870a1e265c3ce8a42932f152c82d89970f16276a4cbc01300420ac41568e81201605040714487912a28f44c6856319521204241850d24563c6c36186b50ed6152c24392d70f3250244eb8647100e17f44cb860b20a638f482a49d78026120401092a920c2039c6f489d71d0932a62b186c30d6a1dac40994088ac7158c1aa8ca891b31b5c46c498d890612042a585710d462634854915f0a1e3794396906c931b120c2a586a30d861ad4009802101ce3a1c6f2898d06aa2a1428481529bcb120c2a58571090a15b43418895147a1b0c35e86b50d8e25b40ca834b19531cb4542c54b0f95263624084830a1a142c9158895147a2634654896c931b152c24284830ae2362c240850d112a28f4012801b00260084083813b197a4e6c7f8898c93af0ac44eb48958a9620a42418485112a1a5c54249ef898e138470d48958a9622546b8842f10521a5484684191cfd27ae78d93c727cd152e2a58a3d137a19a4101908d0a9619ec51e49bf8cce24b24d3cf9d1f4e09d46f2499f9fba09c480049838c5a20a2120c68b123e41d44c18241137e43bc4f5424182d2267c12089a693b3353c9bf43ef87de427a4cbc9ef047a27624bad3bb0b06162450645638906006c009848119521cb4178850e8a97419c73a854b12ea28a42b187b320ee265c847d0a714161984847867509061204285862f0c46266c8208a34932f152c83b8a0b0ec2277c21287b31cea25d45148563090612042bd8a190efe265c285862f0c4642944f389cf133628d422083e9223b33646cf50778a963c1e55089bc9ceb152c4ba8a290cc2158c4be858320ce1edc3d98e7508b2120c012801b090226f483b842d270219d49c9926b13fa06e44cd818d21de3c1c7818f0920ea130448f8a190d1618242854e75945225f42c180130042282c3b089df01c60cd405d8e74a14f265c4e750a58a961dfc19189e6a11f3f9450c5077941626f49c089cea0df168450c5067a55226f24bac54b0b3625d42a55005820640127f8c60919513ee624284811f713ba6221940292ef1b0c35a866b0ed5176e22084628a97290c83385631fe241bc08c90670d7a1b0c3c285630bb618243b68485090228f42c689770a964eac774874113be0ce482692db0f714136a00869092ef28f435e86c30f0a158c4bb906f0232163483380250036273c4cd854b1c06) (ReplayFast.packedGroup 6 0x3bc4364db9846a08cc79b8f2304e23e226d6c1eb03ea18026d5c3f3267d0abe30582ba855b3c8473282af1ca60ab472b4da78cea43ba6c9c31d08b9269630b8d6692ff26944bf4d7d8cde08424f9cd7d13e6103411c823307ee4b0a4f9cd7d089a112c4f989dd13f6279411a82330636095411e8f9a9b1f19d46914d7d846e08e42178d05084126264c48fa09ae738041378fdc9acb08142278f3c9887199479242e58856004411b8233003e0d4417293b8960718b44304a719886364c79a826f1e3d26ae92c89aa934b05a44d249f78cee063c73f49aba4ce18a4011862d26fe26ac933862d00464dfc31480110032026c35f861f09721adc24c817f12fe08cc4d2816913ee3ae42618eb693ef36c46d78dab098236dc40c88131b5a0ddc6dc49af810a35924d0c9a1017626ba06fc011003e037c37a931093e30f641f189f68e7f06a48cf446b847208dc101843b0841038e4ee846b1e5a0464008801f06621b2406f82030796391407143cb8e7e363a071c011003e037c071866d046a006411c823306ae0d7c2289139079627c478a8d7d1c06027478f85ab0aaa1efc95349f186be004400f80df046a0064119823d13e235f413682871ae527c611a8011046e0064119801f21c22c0c538918b125207b47aa86a11eba3d5c34389f08d9308d41198e531caa09b472c446b9e5a046435f86b7046a004400c82330d92394c72a8c9d0662369c138826f08d60d7c7318d9b1ce6155460787bf1cba396c72f88d51cc91b2608c8011003e037c21d81190022007c06f83f104061afc35b86c904720cc46d3835708a203c279ec42f21313c861578f2105563d22157c2b1055e3c4a796d2a313713916225842d213111ae225846b2131369e11a8f2b04663c4c11a9109002200641378dc922aa02642aa8f4503e2365e79f85c71d65363e11a823314df3c54796826b1e791cfe11a823314de3caa189c64b0e7d0306228829d0626080c21b842106d60db406080c901b2009a093c423067a0f8c22e41219b1e04846cb8da7024e3912757c0bb16493946038807921112afe55f8dc11dfe074c7574abf957e36cc0e68ed2957f07240e38e1292330c4c55f830c861f0c4c18781088bf319fc254839087a3113c33e8e510bf22464102842f25b242c423882f307a1329e653821c9fdb14c47f4c6430b9d16c633e85b09a0f110c1948d071a453f9622a91c2854b0a949fc4fe38b3a47427dcc6610b061b6a7d5c18f0c260aea7d3c1051ce13e7622a810304493dee33191869e970c7488745258a4a22fa098d31902613d1e309868c9e4b19ec2cc869e9d4f10b433492311d4e084a783c6731acd3b8e2e081ad0c0133be00e801719dd3a9e2fc801312313a9622793769c774c1471d883a8bff12a42ff4ea18c1616f43458e87a38a1742060c29d01811ad614e86b5068a0306186909701820b5a086c29d019204349664e8587f207ea741c1e319e61182740c66f25524c04387923a9cff110c73ad1bd043938f60c78ea49c77241444147d98772332a384c7090fb21b2a047c095011e009a711d1f322a5386e40181a91d1d381637d86d309821c82701c27b240137a615780be802702a402380129bcb41e420682149b8f10d43f5926c950b1ae41f683650d761abc542470f887232cc1b088310eaa1b2a0c1c70f10621cd40c14d958e6a1c443654d879efe3a540918ddc98b3316478d4d678cbe1a322a6c49101b61532398c59923ea080c28c867b0cca18a430f862d0e62196c8e191471ce2058422991b29a4f16f433985e28b6319942d8869e9a4319d47f1868a9a171b7c71142f98e260be41db82629a03012c669849b0dda20ca009c01320f5062e009818a99ef004c89d4cef80264eb2671c0131d4d2c9e0098b2694e3004c5384cbd80263402657c0131a1532b600990dc9957004c7d54ca98026349a651c0131e9524d600989348433004c10c4c8d80264752627c0132399312600991b88eef004c3bb4be380263482088c01302210426009810881e3004c0784abf80264de2550c01325292a160098cae9487004c5f1477980261de251ec013194528d600993309453004c97f4a2580264cb23a7c0130e9d1fd600987f4819f004c06749938026264a50cc0132249060e00981828d97004c36540278026009a50ac34d062104f609e8cee941b0134792422380ee088c1e190c29417010c127437983d20de24fec045092927d63c9805e93cf0f5c99e49df80da46c24edc70d1ad1275e0a09172939f20fc46341438286361a398c0130b32146433482030cf6196c39880db022226f60ae9091081a084a398c6690aa2153439891b4933f0f94827499b8aa21cc487d498386821634876497d8966472a4b7c0a7191925b611e82b6818f004c06393a88f73004c06691e28f1f3b8c6e581c71d6919c657686708183004c37593788057004c01580c08d8f003c8ab46ad8f7a20b2338cc490c1e2bba315c6171599152e7a3854b1baa09d479a454b851e09dc6e3448587c60cbc232448387d63f42201c33b08c9090619e885e826b1fac981403d845e1b7401e86ac812707ac4114025866a46fa009c9bd0d8e28f400981350f7210ec98090311a6e28a40128a19012615ec7f988130b52423a012c025203e18aa09ac96f097609044b689cf08861b1c51e854b090604d44be865f090a)))) (q (q (ReplayFast.packedGroup 6 0x13f46ee84c904ea3ce42ca88190e030a2c7ad459580b2048c2bc81511bba3d3474a81251d8634547c281d50502293479381f900a245b227ec49d1a2a12ec28084fd1bba3e14016827503aa3ce4045884f221612842ec807722fa47e47ad827f1e4d048e02c86e30b2a13f438081231bba0f4c90741239d8601642ca87011efe3a54016812310a63dcc264921309fa1b8c40c872f1eb61eec74e88c1a18e3e42429cd150e1620647ad8279050a3ce49048f268e0320647ad87011bba3204386884384f23ce2380c6e32225165602c8e950dc63b0c7c285951bba0f4c022850117de24747b98f9108f6018438087c3128a0f1c0a38e671e72027401980a7046201ac77685d902ae210a3e1c3d30dc6140490745959f0a0164761802d03aa282c266ce950dc616543e1894509f238ac4a98e671f223dcc26691048b2b3a5402a807f1efe361c26f808b10a623046058f7312a61e1c2ca86871f31302e02a808b109e442c88f90c71e7245d47c84a0b9d863e140ea802d00b23a5402a807f14163bb403c80771ee63ce42668c0b1b0e45e2605c6e3128a13e47158e67220a3e42505cec31f0a0754016805900fe06140fc8f8500fa3c9c09488dd84de3ce2094ce9500aa01fc386807b19023dcc2ec8d87099a469203ec07f1f0a3a546098e67023613a403e86030bb21c345288c81029501667618129001601c4034807500e63bb46ee8f731e72071c0168e971e4e09d47a68fbd2686282c7c28e53099a016446e8c0a82533b8c79381291f0a282e27e85ea832f3ebc7ad41299a2a3b8c79384e91ee647e479c80511d86282c6ee802d03aa133477a8f4d1f7a4d0c0cb80599826399c02c8d1504f2022c7ad81190252335c8668f7e89d313a42f54ef59dc63c9c5058ddd1a2a47e413a8f38941734548fc8f3900a214042aa809f14163d341fc8ef184e63d6a771ce971e723bc48c78f4d1dc60a046ee804501393b8e8c78f4d0a023b8a778c10727ed3b8e1408ddc9d1b3a347ad4e9784d63d342aa8e969d3b07640e98f8522f63b0a2aac0690276155274bc26f1bb93a4e40c8f5a9d1b20647c24e8b90263e52636c5610621307e1488ddc8e8f487c7c886f71eb60a1c7938c671f1e1e243a384ff09e614147b48f731efe00060008e048e8f0a1c7938c671f1e12ec90f8f9109de13ec60f8c6d09e23dfc73382a9126614ac49d874689df3e1438e84bb1ed213bc7b9850b0df6051c73b8f39243e3e447458f5b050e3c9c6338f8f09e224c488585c7126e3b0c1de8eec9d173a2c0208e7e9d173a740f88e7f8b8e3b0a399c06d008645aa277c4bb09de3dfc3998f391cef09c413d8f271eb611d43b9c5c51f291cce03786d3243e32847c882e30f261bdc02f87211cce24c449489410b8e1dcc761873303e23e3c7ad814d1cb70a1c7934e5380e201d42ec47fd8ffa0db41e64e45868e425a713c43b278937ce007800b037d35962288345266a35922a7cef50a9d362e65686589acb114414e830d04b210e46b280cf040e4d1a6b2c43908a20a7420f86b5a1b21ad2646c3ed19191e5e18c87969a4f182c693454d8cda15324cfc423133d32661028c988e8f1b3c3a34d3d89a63a32648c675192127a61a989e88e1308e4384473f87e61cfa1dec041077934ee3408ee299df003c6774cf78a12277a671c4c71de1226636e889880730dec01c4a0b8dca282a3a5c2050e9532362288c8c989319fc62443a1a7460e82668c43319ed33063bb8ce2994b02ec69d4c9d87e64d8a5f2c5190b3a326a0c3c43b212a1da406e8187072e329251fc67f240528e621d8cd125510096221802494430a746604a07863e21b231bc6370d1927ee21c876924a10bf621c82fc93d3035c69e49b7886e26da173c2351e7608cc79482e705d63d3c74b813b04de377a4e5c09713961b240088023047208cc0bd8ec517ca25fa4f2c6c9046a08cc79d8f2904d63d3a3cbc2350466269c13582811be51e4611a8f3a8d9328fc36480e10d8a1afc35b8235046627a42179249249627943c289fb064e341412a90991e6e3cac3c8879708d23cd47988a110a0e1cba4fcc44326ea32d24e5c0e10d8a1adc71340e38afa39da070c97901bf007c08c89ab01c226e485080e301be396c21d866f1ff1271e2bc8d8a81c703840718a0685370f5c1b1829a81c71b240718341147e0c644dc843b01c2391417ec7612771038e07189b9205a26e421d866f0232007c80142fba1263ce2071c9b9220e27740718a39137211ac21e843b01c204648df88c520ea3d3c6b289cb05f60bf42c68a21138e32d44fc4a39937211ac070811908aa272e7a7910706b5268632f86da8d9326ac51c42e5847a394a070c119002208dc11c801f085e272c9fe8d9d05ca03844f989a1193a108423486c89cab08d41198e53261a39526ced3fd085e19bc71c8a9e939726e4235844d139627926b2d0a102321b1435b80df220e33443b549cb9aca26e42358119089a4dc436286bf0f0a10bc11a89cb01de3a2c74982e71b3a11a4641848081bf4aa406f4e638cc2108c4c14e5d865221b272dc9e90171396632f868e93e318544ff49e9947e20d450343dd93e227b41ee89e89c8b0cec19889d09c4712a47114e03862e0d6a3dac7b50f820c424d5c653135528b62118fb894431634510867f145928862bc91930b061634510486d9b1e) (ReplayFast.packedGroup 6 0x47a450683971eb601cc7ca81cd1b0e1b640458851215e123429385291f1e0534733407d850a00bc7ad40618e1a0182035c02d0e1a01ac6ee80990a0613b403e8f84813301ac6ee870d01323e140528f2723d233a40948f5a814b0a14749409980d6377401685d712ae1c3403ec5d900c345f40308d0c80d700b42eb8cf70a0e485c7c2856b0bb1016e40a8f94805b00b4017c0071ed2206440a87731f0900b63868f5b005a37740358e9500b63dfc6c3802f000e3da426a8055006232846868f731dda07348d2405b80b600b46ee8f5b0e1a0a141458f2719d23d32035c02d1bba3d6c01793f680b700b46ee8f5b00b63dcc0178ca080b712ec0038f69005a37740188f5b0e1a127402d806b27ee436c68682631d2a3bb498f81cd00fa361c8d2407d8a0607f43018ad3158603bc2d18a5080d700b46ee80619eb600be68a828505163c9c7a6804d1f7a4d0c17a8387210d00b611a806d0082436c171802d0ad605641de84bb09ea009c08c80f91ee6029474a8061230a1282016c06d21b60b8c3868d6908a234547e08f2719ee3e140208f5b046a3bb47e883cd03a20dac01380a5005a12ec28384f51efe3dcc032802f1d2a463c019c27f1e9900be0038f690942237c47088e3215e218c48b8c7f01e6160c30e402d808208d4036870d1ad20dac013841b21b6114468a8ec70fea4a2a003cd15000e013c0178ddd00fa3dcc0168f8b0dc645ec2808bef1f0a47bc7ca80331e721c347e083c71f8a01b41328d691e4e3dfc7ad809f0ad6120c70d8377098a17646084033800e00b47c5917b1f0a00bc6ee850100fa3dcc12980670e0a15ac77685d900663d342aa8fb50f86274c73d81f1094e3d6c47383a7112d00ce003802d1f1609ac79391e91de100b60178ddd006613ec03e806b005a3c9c1418f4d01323b4479c4099805a424a035c02d1e4e00bc6ee803305063d34003804f00d209c409d8f39013207c43a3402d800e00b41cb8f94805b00cc25d807d1ee61bec0178ddd09fe3e140168eed126e239449c84fb1efe270443987ab1f1e12947a6402d8de200bc6ee8033097601f47b986fb000e013c68a815900d6079486880a5005a3ce404c824d049e451408c8a19070e10841e1822319963a54171937c805b001c13d802d1eb501f60178ddd07a613ac0198f8a805f001c1188f8b005e3c9c8f48f5b1a2a013c03e8eed22da210a03ec00704623e2c8bd8f85005e3c9c8f48f5b03b201fc68a818503fa09e479c8a0d00e601f4094c28b1e9900be46e800704623e2c8bd8f85050a3d6c017917d1dda073c1408f4d231e04a4266423184620a249028f26846300cc003848f05123c9c73e82e880b30a3c8408f4c8067001c02c8f5b005a3c9c14482711bba3f1479c402d8de239f2003c0331f1600b47ad800700b30a1c27e4007805a3d6c00380331f1613fc60f40518df608c47b9402d800e01647a680331f163b0c68a84e91e7213c46ee84f9005a3c9c02886f1058a4cdc8b58cb7049a3dcc03980771cce0af42678e951dda0be408d81c7118113e62748f39000e13c46ee803305123e2a278c04509fe07d485144e980663e2c84986f1000e00cc7c5827d2226377226ec2891bb908c637e86f71e723e4403d9080800f001c6ee80331f1608c4174c2911eb508c60198f8b1d863e140038ddd05123c9c0288ced023b17247ca40079f0a047479380071ee600cc7c586fb04621b5402c8f4d050e3d6c17488e512721c841388f39243e3e443c984f11efe09a47c742e980663e2c37d804500b23d3449b8eed1f863b3427d813b02473dfc6718e94800f047479380331f1601647a6804509d6048c00382871eb5001e037809d0276027c1388f39243e35144ab80071b5908c602280591e9a00cc7c584bb099613747b98f7f024701bc0a3809c823b3e1402c8f4d00663e2c08e84cb09ba3dcc7d68f7e823b3e1408e84e91ee5047602c8f4d18ce3e3c3788cb71cce0474022824d055200cc7c581231efe1e7c37d86cf0e4224cc49d86a6824700cc7c586fb0de201647a68cb71cce011476184fb028e04f4672809d1d2a3ce403582311d463bb208ec5230a56433c27d8f7e80b300cc7c582e91e4e016427c8f730df604742eb81231f0a132c2ca84fb1efe1eac302849e8247048c74a805900d20ba4793805100661b447c5411d80663e2c1748f2700a201640918e9500d20474368c4ff032f0a340cb460591ca24e44e08f9508ea181208ec0331f1601642ca84fb1efe1eac27c8f731f0a132c37d81231d2a0ba4793805110a611d47ca86d10e4224c48858c3d1dda3b340f5894f0239214e7c58605851a3d6a2cac2e909fb17ac79344f980b20ba479384e98de2181202cc0591bb90ba601982831f15048e0198f8b024604961418f2682471bc402880eb063200cc7c58d1500b23774091806d18ea3c647b9871300c23e4409284bb2382163c4708e67128605341748f8e824b433c6728fbf2569048e0198f8b023b09dc79c405980660a3c7c5403382463d340198f7307a6377427484fc8067048c7a680591d2a3b0c0928f7f128a13e47338033023a2fbc8678ddd09fb0a04793411d928a399c053811d09f21b8c291853f1f1e37a442b89411c560ba47c8412580b23a5403081231e9a1b8c761812509fa1654427c0450931165676181231e9a016474a8061024a)) (q (ReplayFast.packedGroup 6 0xb400a802f1e4e0a246ee84ef00da487c0fa89290a0a3e447338f7f0f12017a00ac029005a001c7b480051f161b4c68a801521023e4437b878922d601247338e9b0bb900b60028f8b1eb61d1c60f4015800a3e2c0038f691a2a0054005807300da01ec74a8ddd1ee60a447ad82c5005a0b1c15e8e6705f2016c2ee402d858a092412683850d5e1ac48658263054e0eda014c0071ed200147c586d31a2a00b46ee8031051e0a4413e82891e9a3d6c79c8f27005e00cc7bf80371f1e01443908933215e00a42ee85231cce0124163814524e245aa028cd15000a3e2c1478f4d05223d6c13e8f3905123c9c01b8f8f0f3a3e6201bc6eb059233d4125800d00160e341c291c721961ae415383b704c100ce0028f8b05123c9c13e8f39051e3d3401987930f3e3e447c78059001633d2019c0371ee600147c5828f1e9a00bc0038f6900621b4c02f8e051cce24cc01990af12b63e3a01bc0051f160a447ad828f1e9a00bc1448f2704fa3ce40038f690da6345403d8c8f00b20b447c889f51ccd00ce0028f8b05120534793402f800a01447c5402d805e3dcc0168f39000a3e2c0038f6900ae3c9c14182871e9a3d6c90f92291f22399c0198f8503ea477c73d8036806700b479c80051f16015c79382871eb63f140194057805e3dcc0168f3900da00147c580070086015c7a6828d032e3d6c7c284751f8a3b0202bcce5008600147c580071ed2487c914892f028e3e4473380379d2a3dfc3c986f8805f00b479c806d000a3e2c0178f4d006e0156141819700863c9a01bc02f1e9a3e1401b802d1e72255c6a2806d046a001c7b48d1523423284228809f013a06a424186010b82171c0138ec30fea1fda01bc0051f16010c092402f805a3ce44ab8d4500da08d40038f69245232843fb80091f0a39fc020856b004e05743004009a45232843fb82f505c6468438c82e11d2a255c0368235000a3e2c4ef85ef1d863bb40ab805d00123d6c2f6836b004e010c72d4009a452399c05380071ed200dc23c8d150e6645cc7938119045e0022016c0051f16001c7b4802d1e4e010c13d8f5b08ea3e540178f7300de027c0fa803b8b8a3e12017c0071ed200b479380051f1609dc7a68c671f1e00bc73385dd11a6442c021827b1eb63f0c77686fd126e3e148b991df028e048a017c0051f1609ec7ad82771e9a001c7b489d71cee3e12016c00504e23e2a002c0071ed2001479c802f1bba015402b8f2704d63d340168ec3007607c403091af014239ec03781411efe3dcc733911f22e200d2030c0051e72015c793826b1e9a00bc6ee802d1d8600ec0f88055000e3da428384f51efe3dcc88f88df11aa42bc7c78c7f006a148c73381411cd900ee02b803b1e4d00b60028f3900ae3c9c016826d1eb5016e1e08f9080af016c7c2806100ae3b0a030c02f1bba016c7c28fdb1dda14249158055000a3ce48f481f31eb60f3c05083a715c60fa41398c25069e3d3202dc06100b63b0a030c0070b8e3da202dc0071ed20e5c3b94055805e37740038f69097601547c284d1097e3dfc7b9870b00b63c9c372939f0b521cba02dc02f1bba001c7b480551f0a12fc7b984d11efe1c2c0028f3904d63d340a38c0f1ce61b840208ec080ab12ec0178ddd00aa3c9c021805b1ee601bc38593e9013d016e0028f3910323d6c0178ddd00aa3c9c7ed8eed074e018c91582a900861b9425d80071ed212f43828f7f1c5604f47c889d304ae224c49d82731e9a304c6338e671f323e3c29686d70f16464202ac81900773d6c002826d1e7100ce0038e7f1ed100be019802f1eb6001479c80071ed209bc79391e91cfd00ce746802f800a210a016c819102a04747c24005806600146ee80071ed200b4761870d007600bc7ad82851e4e33a4281806080773d340028ddd005e1c02019c0051bba016c7ad8129005a3b0c0038f69000a37747bf84d500d6016c7ad82851e4e00cc01d918f18263a547338055014e14a4045885110b202f2035cf7f1bba04b46c3918f1e99016e0038f69005a3b0c2e5805a806700146ee802d1d86074c0e38f5b22fa3bb2002c0071ed200b4761803b0e1a34547e0806d1e4e436c17180331cce001474a80a700d63dfc294811f00fa3d3490f8f91013202fc1588f8f0b2612ec27a896f1ee5026629486dd10ba216c49e88d70f1a00d47c784bb0b2501f674a8e671efe001c7b4852906320aac9ac814f10b609fc46b8f5b006a45542688f8480d7001c7b4803b0a0e342c7c7852d056201ac7a6935900fa21747b9893d0abe246c7c8406b800e3da460786e100d501f615880071ed214b401d8b8d26b212fc42e8f85111e204c01c8f94800b00cc73380071ed234547e08f2700da436c386802d1d86463c1858f4d1f2200147bf85070ac2342c7b98f8f11b212fc7c2881300d7172c7ca40058556001c7b4812b0f3600147b984f5235a171c7c281f504fe3d6a019c03f0066001c7b4806d005a3b0c2e38f850a123ebc04f802d1d8607ec02bc0571d1500ce0038f691a2a3f04793806d005a3b0c8be8f5b006607b4030c5c71f0900ce494803280af001c2e58f68805b1c3411a8d15005a175c02b8ddd19ee01b46b48041242e3e1486d84510bb205640f283bd18f20efc013899320f20a8c32884210166082c074405780d63dfc0038f691a2a01fc01884d500c23bb402b807d1e4e) (q (ReplayFast.packedGroup 6 0x4a047c011011d07460088d94830700440c1419780221c3a0c5c0111d01030600880c082af0044542415380221cc20a6c0111d4d050600887b8818f0044063413d8022062a096c01119a104ae0088cc0825300445934125802232f2091c011195d047e0088cac823b00446554111802232a2084c011194503ce008893481cf004410c40e18022323206fc011189d033e0088c48817f00443bb40bd80221d2a059c01117c5029e0088110814b0044084409980222a82045c011148501f6008877880e7004451e406d802228d2035c0111451018e0088a2480c300443a740318022033a017c0110d95009e008802680471cb424c401f841e084420680198c8e14e2008c01100462792008c01f00460bf44f982350022006411c8233005e027c02e803103ea07b4425880d079e0f745374031805e008c17e89f3006226ac5018019003e004404f89f10d6e12644e8823900ba27b411e89ff01be259c11a82331f523e847dd827309163ec40358a008063008c01882fd00c6008c1e5403180460bf4031801f0d6e004403081f103ea4bcc018809700d6125c6cb8f4480d719ac3af85b30f9a2054415406180c2007a031c32f13b9018600c8011013e00be3968023046a08cc884401f80460bf44f980df046a08cc035801f12ce258403183e91bc600bc4d5872d103225c44b4861b00d9007e035802305fa27cc4d589dd00c2280c4c38073003e0c6c4f0807d1a9e26a203ec3fd08a211ac4d44073804627cc11c8dc7005e0f9c4f6406180460bf403589ab13ba08d4119832f1bc61cb4030801f1322284c0448dc880c3008c11c8dc7005e0fa41f18984803f08cc11a80231bc642cc17e89dd0022007c40a8819260201b434389eb0b661ef4073806080db008c11a82331f3d01ae01182fd13ba037c4bc8233046a008c0358de300e601b403e87bd00c101f6011807300da054a03dc66b26b901ce1198235004601ac6f19301102a0f2a036c011046608d4011806b1bc61cb435b849905fa007c073866b0ebe16cc953406b80460bf44d589dd065e008c17e89f3046a08e41198a0300ba27b411e806d04e609d413b879700d637b2036c23504663784145828f0f2e3e8c035c8190e5a27c46fd4063804627cc4b3832f12c9018601182330559017e3df92a880bb0fe46e34035884627e2011c0e1006a017401186b7046a004411986ab028212643968a70806b008c35b80110935008e01192a91371008e01180e1006a16a4364403581c200d41a9805c806b038401a8141046a08cc02e87bf14e101763648022806b038436286b700ba04ec01a876b05fe1e1c1a687b7046a08cc6738e551b7233ac030852900be2752030c23504663c5c79782711ec9017e11a823313c60bac7888f351e5e08fc37b805e80bb00d4362823504660bfc538405b81aa19b434181051bc901662ce80d51ab900d633590fa8047038411a823300d6008c0a082cb059e016401d88151059008e0358023059a016c35f86b7046a08cc02e872f006a236a01dc5f31fd63edc1378e18806b272c070402380d600d4119823705be10c401d80e100b608d4119802300c63ca2011c6bf0d6e0044011872f012e0182035c05b01c21b1435f86b70022008c01d81470276050402e872f012e13d4280908921f61dac850879900c305ec4bf8ec480bb017403040639f1a09c479d406184663ca202dc0e100c2018c0a0805b2551018e850806181c20d3403089a280bb01743c8406181c208d41198f3b1e520b9c1388f930f763e3202ec2711f19016e11a82330f7e01664ba8d571f4a09f47ec4057a0ea363a02ac60b21d50146314859e808717a432d403b846a08cc46d40378cfa16bc34f4035846e08cc21b82de806711549b9403181be258a017c2350466269c3cb8d72805b10bc49a40098cd620ca003c3c3077e1082002c233004e0a8c50c8fc904c900060038f69000a3e2c00084bb0982134c26d84d71ee63dfc6ee8f85005a3d340048fad05f500b60028f8b000e3da400084db1bba13047b9806f09ae3e1425d805480534f2c9bf40158d4a14e2000c029000a3e2c00380011f1e00547c8802d1bba00bc3ca87931e9a3dfc28284ee805b00b479c80051f163454147829105123d347ad80371e4d00be0008f8f005a3ce401480051f16001c7b4806d005e3c9c14182871e9a3d6c27784f30a0a07d47b98f7f1252399c01a86f911a63a5488582f723821f640328eec805f00047c7802d1e7201b401480151f2200147c58d1518ce053437580431f8e3d34733824f1e320b4c160828d0e323d6c7b98e89076e163c66583071d2900b60028f8b04fa09c413b8ddd1e4e319c7a64015800a3e2c00a8f4d005a3ce413e82711bba319c793402d802a3d340028f8b1a2a00b401b921f09ba3c9a00ac0051f163454147827705060a346ee8f391e4e3d6c02182d304cd00060028f8b000e3da400a8f4d051e09dc141828d0f42377479c8f271eb600047338b8d11b23a541858f90800311d47ca8029000e3da468a82d104ce3e440008f7309e600ea000c029000e3da40008f7f0a0a00ea000c0051f161bdc00380011ed1005601480071ed200147c580151e7209f4138827b1bba3c9c7ad84ef008611d40fa84f30a0a249c7ca8f731efe3a543cf86f91cce0b1c8a585cb071e3b0a00ac029000e3da40028f8b0da6) (ReplayFast.packedGroup 6 0x12fe22690b4894f0d0c1fb9122894b0d449c9449788721bd424993a30dda20b21dfc76d077d123e3918062877f03ac0c287f1077d0b8e22782e2891b189c75587990fd60fe4031847f8ffe207a23ec7ff0ff600ba23dc683020a16748c944798ece20ca23ac4a90a32165c6c4446b8cda16b410185190cfe17e42a6865b01f604042e0802685f302d417c41538d02080c2cb85190bf2196c2a685c1014d004e22786810026116a09ec153147604f44dd43bfa61e326a09ec13d08f211ec30a860b142e28cc25483bf12f64bd41858f5e877f428423c847b077e3db47af85410615103e816872d0b420c2c28543bf8b1a160c520902d144d0b4e21d83bf14ea0b4c6be4407834e42841eec0cb01b6009a1e9c14121410f2e37086df1c4d0f1e025912a878705cc1b392cb0282069c04681f8803f007c991817102d603da1e0d3890a16123c05f401f83464c84991801f082a103407e8213269e05021dfc04f23de4a1c71343a3a6464bcc999816b014d0e5e340828c871f01ac31387ff1dc10bee3ef930085a7334c71342c58d02116c22790a125e6004e0098538851b19bc08282271bca4ccc061806c827b26ec14682c502a611e423f92a926021f7c51d8a271466197c3af85cd1482240c49082fb14124ac44bd858d027a0b4c4e6413d9692322c999813c85f7054c51d82ab25ea25ea169c6750d150b161698153147629042c0866108f211f4162847908fe23cc482894685a7148c0a9847908fe11f4954930100d61d0418583a30fbe173448388f50a5e28ec2bc857b1466285c3119314851b0a344dd42ab906a1af2146c2d3051a0aac17d92f30ce611e423f847b02ce05c40b583a30616173c480890d0bc6061423c847f08fa04244e28201071d0bee1cb897b0ce611e423e85830cc20bec85043a78c5e158a0d2c19b034a05021cbc28d05560e5c1d192f32142059c05a847908fe11f42e7890711ea0ef41d389c4877b4bcc85080c3076f4ccc16643a382a6197c3318a1e872f0aac1cb865f05560e8c480847908fe251a1d3c2330a6d0e8e33b820108fe11f445f830b08f2340a1cbc6770402054c23c847f08fa287c979830b0cc6059c2e78901071f340c45f42aba5ea0aaa07bc0fd01ee009a174c455014a089201ac33500690aae0a9902d055619cc954847925e642840b3854919fe340c23c847f08fa197c174438da5e6428499980cb05990a361468998870f03f498f4385924621e414542f3a702113c216820325524b946ce82f306b210840ad80a4861710ec3378d011afa013c2f8849b0dd2389a17fc817105d0bf61f682648033113c00c8a9685f702d429888f123ad0be60b38d7c85c70d5485842c5a54614c2146c28d058a26ea170c35521690b1623c847f0cde10ec16986730cbe27341628907120623d4490868d25521d041708a27205a290441a823714110b8623c847d254614da169c15314750a360a9847f08fa080433b818f051a24544238889043a101c322865f14750aae05c897282a70aac1718153137619a49198a97016a059c170847908fe11f416942ab85560be49328a3285f3183450b42eb92060a02171c579137d054e0a98a0885c3310c51342db8cd224b2169c66305a314c441485ce85971d043ef82e0857b19e4422422f82d20baa0a9c153045e18b41d189ba845f054c2d3822f057a199434d82cb24c60bec4ce42cb8b620af611782cb13610ab63e487e500f908be165822f25ea262a117c66924c619a42d3869b059608bc97a8a1b05a62712117c6690b4e0bdc89441538596054c1179255136108be5e5815382a6218417e415385a2266430482bd0556054c4e182d30c3e283a0a9c97b0c120af40a983410cf60b44155858b010a0be417188e911de02d483a886f20a203ac1568599219208bc16d8dd0855b0b2c4e2861f08860ab215ec2bd05fb0b2c51342bd8b320af44dd42d18c5a19ec42289ba82a70b2c5118b030596288c4ca82d11392054c4da42d18596288c43086090c3e0b4c51742cb937619a41658a4124f2182430f8a3305fa273416982d085fb0bdc4dd42fb93660b4c4c042f988f211ec04284e485ef19a433e862d21424bcc9998653244205fc15e92250ab608e217ac4950926002c9eb42eb810a3a0a174cfd70b9d0b9e85093cb13b10b8e042847908f604cc27288eb10d10b6e022806f01350b2e4dd82db05964c0495487df0e8219a4171924314650b8e23c847f08fa198c30682e18a5e20a42e642db8556285a165c2ab05950b4e33b828d21ce367a168c62d13310b360b5811c859715f450b42c792222332162d29f04250b061b28d60857b19f4334869e856314842858513008a01b2156c98b1076286a155c66700a10a3e04b814a851b11fc23d818f0bc50a2e04183e703c50a0e214911a8503174c31a85d484ff0b6c4c442758d2209ce98c932a84d7409c72082791ff9099e14e840f06d60b647228049004d09961b28e1484c70a741a3931284af16644ae424f80ea2552126c16b0281092629f93a2847f10949ff4239840626f432d4237885a3a9211ac43b276908ce3a092a884631d843e4422f8b32451a111c3f702f9086621b82148417105484e41f5a4de4bd47e592a883e718b47b341f180ce41ac88f41ed9d6a07965998169156d00b63738737005d0046008802c83b300446c540138022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c0237dc6251a651be605486f7a0622e6a379c3f525821fac3cc926b05924f3a378c25507591b9669986d58ffe065a28ac57b21d112c60ce8026859b15e454a8625011e12c4286411d9c8605cc1b392cb0192009c0d386271d0902a62f6810a80eb189c2f6932303463a3c69d915100ea192401380a90431042e99084152646068c085811d059a4ba2281c675109a363a174cb5b04a319bc09682e92152420c96b8251085e48bc999926b07f6321c641844d0a064ff403587c10f6e1efc11a927104c23bdc04e8d7a8a070ba409684d7a4d6320c24342e98cde04b417493fd1c720b9a174d2f30cde04b4854842f154a353c96b930126fe1b7c66982e92796150c6d2848105fe2054350851501721b547bc8f610a063ddc26b8af485d304b4217924b0cde42a496b8d4f04a24bcc36f9301154a48fc16780a3102a369417482611bc51b7e00b800b02fd1b760ad93728daf010476f46d58b1a162462d46d3803a056c8ff46d1a5fa094471342f3a66619bc54b8d4f05e64dfc0ac87a4817b1a0c8d380bc8d8b44f4953412d825a4bc436246cf8ea601ca365d07508460f9465d46c982d20a6a362cc71154a04b46268b5b068219ec333865305ee0f4402892df183a317458086bf88460f940b4845d19e626ba2cfc0170971098e21c876104c64062096cc6f025a167c8168b5a8b3f04b42cf8b5a8d7b1c8c64b459f954a19bc9549301202a1d043ef8c4d0d7a4aa43a0866f202a167c3bf8c6517a64f941e88b970b060cd405d806b0e8a14cc3028c5c8a67198430a848b0d164114299459f8cde40542cf46bd954a31942c1806b1a9e0c2c60e8c65154a2f4c05d83350d6e2c041f281692536219c099854900fe1c9462e46b78cde080c979868302e20b3485082351ce202b44a893008d63185c87546a78fca02fa302c5a1245904b60968c6e89fb0364013412d867e04b45ad433f8c0a3132096cc71154a04b4626858d067e13f45e98425134113f627e86a584562e5a096cc7109fa04b462685f30cbe2a9400a83d127ca260c2118c1c8be719bc0b987eb07f24f549de8d7c89fb04b455284fd18e217cc2c6865f0d4917ce62685f317a615641c68c6489fb2a9427e812d09d61a9c2338c648d4f1984352d3e50d1e247c83a8b971b1e2fea275d2f302e213ac850469b86de4f2c6be412d825a31ba284c1690ba104b65ad8aa50d3604b4626850907a24f943028aa5067e2f4c212865f21d9142655285090d371634638450998e22c04552812d189a1a6c30286a50cde080c34186590a32254430b86c307ca0f7c60e850918651a96552833f17a618141ad8521237e233448482ab0c3642ec62e469b98e2181419f8bd318ca1566212858d0cc202ec3a1869b15ca18f429a88f9119e229c2ac469b884a2484495889f119e15662ac8405280519e60b481de82c305848d9455981761d0c15c45078fae12b60b085c2825b2a940968c4d068231c20dfc3ed1fa104b65ad8aa5017204b40c38aa509fa06fc85080b5189a18140298507095a2b0c57d8a2d15b5141e5ca8c63145a306a256c3d127ca31943308ae51306247c492892b084641d443588cf16fa1a4c09981cd08c9014e85080c925e619bc15483710fd64f5409190f105aa0c2c0298f431e263cfc2dc8899097612b444592111e8106fe6268b010cde080c28381bf079710e422a8203053a436408681150cb2076400380d9062e0c2c6be80df009a0f2c3f487670de506fe27e8203053a11549b9866f0d06045432c815f037e35b43ea836f00ee389c3ed830d062e196c167855907fa0fa473c450788aa0a7421c93d519ba1d9c3aa802f08aa0a7408a865901be437c2834651810618d61f381e08c3b1d9c3aa802e825b31bc6268605154a13f41ae866f055218d47a190a108ce16e405a80c909761874096837127aa014c25682d506163d047898f3f0942443444c4635989a31c42908aa50c6a30742118463119a242415586458c2e2c0231ac66f040610e43f593d5160218d4619845307da0d948604635954a0f7c30b86c28c3b13f4626861d17e62dc45168bda8c3b21b45cb460d86d64dfa302c83518e113f623384fc867f183430242e9864a0cfc5fc401588aa0a7421b85ed002a0ba405281111fee41e200ac19902d60052306c3350672312a302cbb906822f422f9c5f317ce0d045fc45f386520cb462545ed886e20022eec3fb213d17661ec8f148ba70fec99d45c986861cf22d8c22b171116be14891fa8b3f2e5c5fd8c6519222f4a2cacb5301762c7a2c9c43f18650f462218b96827b0f4424c403d827a00f20ddd1dd0375163e0428d768ad71d6c94390c8894b10ac25245558fce1fb405f4549810a4e1a29fc0ef025e2194433907511e249146914537868e2882298c617055514862208bfa80f3145c03c8576861f0d1c14e843708aa08143ae8cdd1ac601f468e830e8a13344c219836507da4a244208cef0246029428e45079a3a0c0c0df45038106374227fc33118a913f62c6858318c513ee1ef8cda89f3160c34544f5831a3482279c32506622e82278c66703e513be0518d71102e4a02276c09904cd13ae06482cc89d319bc71c43d1801e170a17bc2f7127d065633e844f085e0f440ca92d289bb115485e44d1889e1a0c11b823520f11336979816b21424ccc17480cb02211316195844121d9) (ReplayFast.packedGroup 6 0x3102053c6d50c46324c8a9812701c501b60038b470cfe1a1433786d5032e12cc10c806d01b2181c64986550b8216e4053856e843319bc10c4007807220d400381d79a9e2d7a003c039106a001c5af407799b2363a003c4370406075c01c8835173631ac33a85830cde1b541b092a9032e32cc3a084b3042a02d41618e5d0a662ffc63080df0c46324c39391530e36049c03b800723d9075e01c883516be0814611866f0daa0d8498092a909d632cc3aa8b070c2e075c5ff83cb08aa196406f84dd104e06b41b741d782d20f94211832908821afc22e8c611192324c43c9114807300e43a481d68c67185c57845db984e122c61245658eda4e42241cf791eaa09ec798439d8a16011428941d780723aac85f8d4d097615940eb86490ffe454a059c181016503a61b2880308a20fb424191bb073a49dc07445c580ee181a2b2c62303ad12ee30e87988743124c37683a0894310fc5c244799626363c59843c18b1a160c5ab43b38652176a1aec31921d500ce14e803286030ca4875403980720d7468b81b98cfe098c80a843906c2406432487e5017e04ac3ff87230966368438d8d910c0e189c03b83010c66001c0dc40938c4e024c747435d836a00e20f8c62303e106d66a5867f202a0d8480c86490fca04ac05f87ff0e4612cc38d860700ee06d4130430782fa05e4762421b9716311c5f681fb8b06140a0f8c59b0cfe12a439683c108e9014e342874a807300e40298a62814b185454e4039814a189c01c41eb83d607c42608e0a83e33dc426d8dce83d73d7c7b284cf1b9900e637a80388303081c8e440658cd615a201cc0a503ae12a49f681d70952029402982a90bae07ac2ff8c930b8212ec7c38f751dde019425088df00723e5c40581fd03f602540c04039807217147628f6b009e06020f5c1d7095219fc9c480a5033a068c1b78d1703d61ffc21c83610c3a11f43c084571a5107ae05281d7034612a40d3819d0cfe4e2432f915303d6160c2c68c6a83d73dd400087030c92345c1b78185097607c414e81eb2682065c9b98727060e4f020f5c0df0f061cac8c488231f1a3cec0f5827d1bbd07c6130835d1e763d3c533901d043603bc0f8426988721fa423c41d78d0a16e454a8f8082e31fa401740a582e2014c0bc817d014a188c39e8ebc82e302943118170807322342e580391ed648147944171814a09a423a85f903ae4ca4254867f10064e248cc9153036e19240b843a58c2e2b120b8c769212a05c43f480de84d3014c0eb83a5014a12a425d817d0bae200c8cc800122a6192413483b31d7109a67c385651f02171c21c8831032e3dac393920504d2208c7948ddf077225aa1d9c7030766127a0ebc439014a12a433f8053271205f47c38ec50e9e1ffc30e882d1016075c7ae474fa2a619240cb872707fa208a0ebc72103ae2bca2b2c5830b1a185c57e40a58aca1bd43048685152a02922b2c0530dea05f43428a950b723ddc75d861503c905c68978564823b10dc013811d02e2085a0a9c66d02a51d2e2dc8a951eed0b5633a938c824f069c0ce874e81830ca41a08ad480eb16342c18c4480a7014c2338aa30cc22a4c18581270c121cf43a5861520621b5403a8a89153a2aa49f18a6d084634cc2c08ae5271e1b6c262892b01d60c6454188cf01824d141eb8a8e824f014c2338aa30cc22a4c8188aa90b021a4449588cf0eba29b422182d5024e2a2216aca6d0cde10dc9ea87eb0be62954a028219151e0b541f68c3a8ebb014c2338aa320622aa42c086911256233c36a8a9300ea29543ae8a8907ca0cf4232475d8daa01d452a903115520b04547833d20e51d3e08e90a08dab19bc36a474b8c1219bc9ea87eb0be63aac3b38755277e187423e8727095e20842f6c5110c0617b4766474787ae18da160c3ed05811cf630b8a548e67126c28845af8b5e09aa098c1310d211cc681a8d3d1c3a40aa036c0c900d91c86372870f95ce0f5c56f470d8b12160c62b47058e4e1cac01746f789661ffc30146e587be0f9460146dd8ff61872036c0d900d917b606c80411af914de19d885e890706a424141878a6e061a27ec583271d12c621189e686d7069c25842398b1a305a08ec0c909f9026e1b5937280a7014c04d811d1a9e08e2166c7ff0ef625f211cc4430cea119c979903126fe056c11c89a5088619d421b8203123e24ac83a88cf1b1e43bc1f78c0317be114487c423995fe2b7c7318b06823b19d4233820315e6311c2c186610d1e247c83a8d8f21de2fb4615829d08a20c0c10192f30dba4dfa071c4370c92170410c821301b205fa054c06f26d1026e23386850bda189c054866f25e642846419031061605ac064802701360b342dc8f771e860d0430a8c60815304742f680530cea119c342865f188e160c347891f20ea363c5f682630cde4bcc850830b18a605ac064809b188216e4071409b804e189c37240538152175c04d82390dee2b1c1a0858d0f0e119c34286170d860f940298b7e8def02a404d86f6847302a404d8b8a814b3e049bd8f868137026c2c686810cde428499980c900da089c05382390ab63e0204dc68108ce026c8509333206202d406480a5160e2ffc635806d0652160c11380eb13191c061f286f98c2e18da04dd03118a501a604d909b00d2089a052c68108aa41e429c81ad014902a637c80a917160d0488346fd9016)) (q (ReplayFast.packedGroup 6 0x4ce4909101124901b65f68c4715e60a6405d806d10ce227c5a38d4f255230343a08427057101b6099854900fe01b4620441f80a62efa1ddc05327a24fc41dd841f0176125c24180e508d1120e9f88d4f25524c0424187210e821f7c5ef8a7702d2408224bc0bb27e22b5c55d84839a9e4aa43908741193d107e9f88acd176a107c592446986ae395a20fc3df1a9e4c045d987df084605a4804829a87772f346188aff084a0f7c22e88c7115a2d646a7930118321f7c36443a18742014c3428b4725524c0421d866f1f961f940c5802d0e6a338496443a180a64fc41d08835160e2f646358bff186e02ec1ef8a77118e2d7c44f92a90e824be21d0c05303a2331a16bc22317d60ce45ce4223865a0c7c5de41f7a7a62fb20e8c34119120cd45d24123824635f208bcd831ab5036689a81d0805300a485040cf8fca1fa40674053800e48fc029402b853a00aa001c0030446107a052ca5514da5014547405380a6001c1a8924f00a6001c04acbb7082e0d44215936c80a7001c2158117245e137406c83fb0c4e1bd43798053012a1c9c0cb81830c92201c8a94095904a07dc04a85ae80a7029402942799b5635d208bc0070856045c06c86f5000e10ac92583a105ae09e21dcc61709e909e634280a1152a16e413c43a181b21bd4003842b24960e8416bc62305ad0e8634280a1277e014c54a85b91ba22064798827d1ef10e1665083bb0772180a13bc2771e350db6022849a85bf12bc393829485af2a0c39e8a8f04aa3cca150c87710f2240c49192970d150a46254857505210a563ff871a852312a433f8d3501c647cc1d042899552160455142779fea3f7c138900a843315e46ad8a948057096410c802b0841088e3a08cd484330db412d84ec81c712a484440d9800e48fc00380e30c460d8410c80a306a2088c9a58685000e036407186270446328431186f50432028c1a88a950b72028424b83610e6209dc050817d03ca3b6c76982911b65088e07186230dea001c3428627085608640518351152a16e40508223102620b4164826e84ef1e643f5875508fa2072111c0e30c46189c10c80a103ed086607186270c461a1400380d901421bd421583f105fe205c14a88190c92191c80c882d0b722a5410c8223194217141304223952a1a142dc80a104ee020c0438ab684330b247bc8dd105123c6a08bd24b09b9038e003811701c6028a0d6c61516a1038e003842b052a0fec1b086f5022e4e4c06c80e3035a088c2549153192619249b2821884ff09fc7d48fe104e2404214ac7fb0541025604a8fd483730c4c41241ad800e10ac08b8e6e830720b436e881e824319243238da0822f1bd4090800706a210ac342867f022e16e4254938903720a5400381210d0a0d4437a81170b7206e42548361085606b441188250306200c3f586491ab217fc10c82d7012a1d442d742d783fe17c428842199afe456439941b98cfe12a49c4842b07e20fdc23482a1043206e2150c7ff10160a820dcc3fb08d20fdc1f8867f0dea0d44215881b22a606e432486571a52209c96b41178cfe1bd4090800706a203642158513249611c46ac8417070a1bcc24182d70e4e12a40cb93892112187408b91270ea20b7a241c6f5104a120c2548312870b17f416b8727070a065a2fec0070856492c6ac86f5035a208c0c1838509072a5424145138cfe1bd4003835108560fec11184a9070a4e2496b882f06261d5438243138a160c4c289422387f6088a16bc5c705ad09be78d85fd1c2609bc7f345fd850a37d22e3c7ff0e521cba16bc81f05ae1b8432a872f09661c1c6c442198e561c9c8a98657043116be87085af04f635ba2d7cf1f04da3cd2189c045225509ae13585af1c3209f47f542a18c3a20b214ac727032e1874324882d100e0b5a090c007089e10ac0908470835b0d8441187d10ffe11f430e819705420c4a090c007089e1a04102842b07e20fdc29c81ad0b8e0d840909153089e08142158649052a0afc96b45c7800e03641a88b4904471a1437a8223092e16e454a80531ec2171c75d45ed839a36a21b7c6b30d761cba13ccf551ba209e4798415f840e224206cc6f5260219bc18592a90daa1f940cb875501b2188c38284af0bda208a06cc0070bfa4c0406c881701450366003842b0bfa4e4c93593010fca1b5495486f51a9e40c4162820301b20a742269373052a0dbc33f815f0c0103660508a950d0a16e46ac80d924e627aa2fed28d000d137685b92d124fa098438b8d5e897719d443f8d8e87974a1c87d42779c0e37e413b8e2e87431cec3c242d7903e208c37082d6870b192425485ff22a64224401883685bb11f441142d78cfe208c2fe915309661cba161c2dd0dd60b5a0dbc259036e467a14ad36f084108662df936f1a5200ba090c47d052a34a206cc0d9022e04820dcd36f0bfa180425a90c4824f233c22e4007800e038e80a864d0e9206d40dc40a782d2185c1c2868a80ef186c6904039888600e203ac61702d21a2c1be88b5125501b62548623222d00e61948076800f00e40038067952620d455440078dea01b41b8800700ea19fc3428eab0fd61e646a687ef09761d54324847d096617f431183a10b7200047be8f6d1ec21a8c3e786d90e261c1c3f18f311ef2252c03384c11bed01b60038b4700da001c03a8437261219bc9548741042a02d40538c470a66) (q (ReplayFast.packedGroup 6 0x1a9e2bd858314e508c680c83610d4e08c203aca5d14be109c1b183db047a01d2364c23d1c91018e3f58eab0f320fdc92780630f7e1ffc40e41178952188c2d091171afe045a057c0af20e23312158c5a10561158e40185628d8720e4884456387e2158a35fc0bb161113762d18d5a852b2cfca028aba84bf10548c640b1858a4aa4035877b0e4619fc259829509ba4e5412f87c10161171602980e50b89195e30b861515f1190e342861715ed181e2458af881c7168407146018c2e2c1a2eac583051117162978e688adf296c05d8b148a5f3abc531450b97c250145ba445b8b02160c529413f88e604fc22d4007892e001a272c70d1a590bce3ba82f287fb20d436142d78ce60ff20e8c1d105ad088e194822283a304640e840d9a2de03621c2c3851ab10e561ca8d788093012436844d18c163c1a203c7ad09a106760ce84068507112c14140378cca00da09ac3f90269128622184a084c71d2413142e980a60ba20abc45102ad0ff632f8ea0873b110c65343978c26501a0c5c06b03150b3633b90408243315c2c38c6a800f2d64003857b0242125c5a841218242001c34385810af615e42eb84a90c460e5c396839d0a16126c36682cc872f001c191c581092e2d7a189c5790c460ac41fe412182420e5c003831308d20dcc330857b0af20b2c1918af8893f061437b4323971e185c60a867506450e5e18980070b0615ec696839716a111a62c0857b18c10c4e00381210af211a424f80e38c4612a4396850b073a126c3748313222e20ac3e6892701c5127e33085810af22c1c311829101d60dcc5cd8617269911a631185790562160c2bc83fd8522041414443738882110c5ba436d88822a0a191c3e5084618da166cf6f274a3e0c888849e8563188c254872d222e0ac4285839d124e0db437487c68243311c003857b02423102165ceab0f3235343ac80630c9602fc6fe4121800e15e409084a90c461cb40dc81b50626206c40183fc85631a0425486230e5a15bc1588d5a836b1fac755879910361ffc0314121988e001c2c08c5280db1e646a68121227e1a8a003c007059620d40da806d16ea2fdc56b8bff0cea198430b868b1242248c478890310f22cc498092a900d6353c18587df0e821c8c5ef8f7b07ca05a45f881e30c4612bc51542cb97da06d6003806d036a20d416584e50c2e0b2c191865f0cea1104690868b030a247c83a821f01d60dcc166806a86e70b2c191865f088234840c686750d16247c83a821f01d6061425d82010cbe1a2c490890308822d6459f8a63100616a42f88c9308d2342459285c502fa2cf441f83731d75139641a83230cbe110419386090c2a2be4254840f15750c9e33a84bb0d16295448f9075043e03ac2d4832715750c8e5838c6b0cc219d42208b5f0c2e19bc3458d4d1256308c46783e508460c8c22e42cb97262b1c5cd86610c2e1394345863d0c7614bc589930105964aa2297c48909162e3c311872d09522812272c4411256233c5898d4f20622dfc5b683e50846364a146c3db211506d6579828d03690c9e980806b0ef6033a146c4490cea311c3308b4726024aa43ef87410c2e34843458185031a248461588f11206200c7bd8c931881087630b868a836b01b45c54129a3964a2c25a8128800f06d4003821d051a197c56b84430cea1a3c49588cf07de353c5ef4293867a32c2146c00716610876003806d16e906d65f68007836a001c30b8691043724ac46785fc836b197c03693090d1e249442488ed1136248448188f1123e41d40038b8b04362a4c22482d521de08740758c2b100606146498c41188e06d42d48b4709160c2c81c41b5900606146498c410c36311c62981b5177e1d0c20f876d2396127424584e50a5e071c7f441b59882186c24581b5181a2d1c0b485d50b9e1f7c32192471c4d06d621c83ed0fd60d948cf839b04a608ec193871f01120a4a003c06d15e6197c56386750d1e24ac46785c10a0606d40038de7148d001e6f38006836b110433a868f123e41d410e81851256233c2e08acd000e2bfc347892b119e17045668921120623c45838abb098a19bc36a80d30846324c6be8adf15f2059c245861527aa173c3a09182824f168c69a406d80da049c3038a82824f1a041468b3080db180422081b50cae4ca4029806d151e29ec9d88aa314aa0f7c212866108ba298c39e88c71a9e4c044818a89024e1f7c0b492968caf20d43408105051a21c45af85a908d205f43908abb0caa0ff47694607a65201b20dad329036a01b4029860114f6170446689090e7a1a420dac6010d020a340da86068cab05a459e4607964a19542e041b58c02181c08288710d020a340da8b3f16be0cac8398655919a24249d986908c0f1a041468aba8c031804340828d168d1806994806d152517fe2128d548bfb0c8c658412795121cf41f2868b024e24aa2f8c66115762d7c1a990190ec21d2428987df0c2e1a2c49089030b8b2cf45a8816926cd1706220831d237d16e615c857592261a2a20fc743083d144e2da8db489eb10947a544eda306173a24bc67f0cde4bcc99992a9260235340bf91330dce1f942e081810a3e00b423e8cce89074f2c0bf429185221ffc71144698f323aac6a68759017e479220fc3210f5d0eee30d854907431984433886b11e2249429a863d0d1501b61dd805303ee0eec1d0806d083d) (ReplayFast.packedGroup 6 0x4fc345412782f205f472340758cea00fc32a8289007e014c53d8007085e1134926807504064aa49808d4f1f961fa43f280f1243a1a6a03ac661258201d2014c44d258200a2091c0bb0e860ce429a812f0f5e145c2b2404d809a00fc15840b188a2446a026c5c5007f013401f83270cc2001c05886cd013e19d498087e9024620d430083230d15048e330821c8163013401f8327123e24ac83a88cf0162027c3378d4d0246110c41a8c2307ca108c937845d065e2f62091c67521de30ac95493010fca1fa421d866f1a9a080c003845124de3f2c30680f081632484456803f064e001c1a680b10272353c035930125521df439187df0e8225dc3e5857925e6059c0918b8505362dfa091c90311e23dec5c340b1923e41d400386750162110c349821f030a03ac035877d0ffe25f2058c91f20ea19d48778007069a248448181391a9e01ac9808c010efa1f7c30b816912ee176c140404d800e04a40588643024e04a401f80070dba01342c08b9a809b24ac46784a107de248448188f1009a048ca018b6c824730dc2ff8b6a809b041c21b80d3068a425c08682c3009a3aac09180df0c3a0974188404d868a1c5c0698d7d009a1b5433091330c2e13b4649848b16f50b0e21b829d01a60b0a38bc29d136d1b76093800706271dfc1894643864e04a45c544ed8876034c1a290971afa1d040b384ec86270d340838312824f04a40038127016302c430b8b9b0b021a42058c6430af602c2321c6910c3602c2093c92b119e049c1498129007e001c200cb9b027310ec337834d00d61df4391825b06221f2c09c821481330d342288203086e0a7406990970586436404c807d1a550ec69b58d7c81f303e407f802682530c9c33080070cea1b3436e81290d1a1a3c5728579186e43bc0c68447110622ec62983df09f610041d887f10c8504a636e86cd0cea00fc3308007123e24ac83a88cf21de30dc2c0871708861a4c774938f07de2ed40758185086e0a740698345136e0b0c36a8d7d009a1c6c75580df02511c6e33a891f20ea43bc60147178dba19d448f907521de0c9c61546dd8d9a19d433080070dba1a343478ae50af2200c321c609020e388c32146dd8dba110c3668675007e001c48f892b20ea233c349821f07de061407586b5100606fc383829317611c1e19791be8d6b11441018437053a034c35a46dd8d9a19d41938717024f001c01f926f064e1b34492884918a62efc2c0874306661ebc3d8876d0e3e049c62046cd807e001c319c34d00d61df439185a90f95027e5c58835173500fe01f8327013e2d1c176c83516bd0876176858104390bb633086330d1615ec61f867f0c46049c254938901bd05460758d64807f001c19386cd162619d401f8b470e0e110c33a891f125641d446790ef0d260fbc0c281510dba0bb47748b188dbb200c36e8fd08e2f2b9462947138efe25da36ec3d507da4d142128b168d9b2c4c3668327000e19d436e870795ca2d7a36ec675123e41d48778b470886087c0758d65167d1b36131800682a3110c1f7814f962e3ba459d409f800e00fe1a681070efe16a40a8814f024e4c1c01f809e824f041c0934655a5c6001a1ddc6750da10c9e9248006862716a48b242ed923e41d48778c36827f247c83a90ef167d045e0838d6481632e3c03bc1070efe049a031c58100c62294955406d888a095417640638cc2242446192b8800f018c0038ad70c2e10bc59882c51a9e2dd45ef924b17c219d467840638cbe01b4003806315462bfc03b8c6b0b1a02c203bc06d00c62bfc551800700ee02c630b84bb0625018e036800700c602c408b8c910e0e02c4003806d00c6014c2ea811701763244342813f0dba4aa498087431f961f9430b818b005a0e8439a93910ead04fe003806300da1754058811701762d7c9d987430742325208bc0530baa04fa058c06d00c61754029800714aa298c101866f058a4aa49808d4f27c63f2c3ef87e50e7a2a2433f868b005a05a449091030cb5018e0368053000e0c9c058858319220c7c05d870700c60b1495487410776045a031c0630e0e10bc0728b3d02fa19543664707958e0b1455d40b1800e01b40588a628d9b1e9c364432780a629ec2c1813f8c5612ec5b682c51649045e08b8b8e80ef001c08b84e480db01dc0038aff027e01b4189cb93058a2d62036c617085e11240368d21031a492c618406d8cea185c2bc81210c4612a4036924d183233c4618413f80ee2bfc003835505c62e4c33a8449027e2d64170844b25e6028c618816707aa063473a413f95fe186c0718c5680ef01dc08c8007064e0c4c36e813f1a9e38dc589413f8d9a10bc383813f15751c1e21782c52552492c97990a116fe2e145b6874102ce02d4381c321254904fe589817d089e04fc32a8eba8dbb2d7c1628b9a8d9b1fe49378b1286271604234831317350c9e03b800706460c9c24b8aba864f11241938d21092e4eca193c42f031a492c3814077800e0b8c1aa80e300c61b3403b8b6d0dba2c4a03bc657089201dc193857b15f101de22486750cae018c383818d00ee33c460a470786aa4e54381c497167d1ba62d480bf0f911b86294868a8dbb10b49c08b7f10721b6618d93968da3185c67846cd86aa158e2d4823080ef15ec03b42b180a60b9a08bc6230ac60ac408b44a3885a034c4db8e310945152630d89970a91)))) (q (q (ReplayFast.packedGroup 6 0xc3499e8253257d086e33986130435099e330826706ca2d6c33986130d1a247c83a8d9f04362c4c64c8b308437086c346411f86ca114c1029373053e10c4694811e84cf2d6c13386610ce6184c3468b31123e41d46cf892b119e2c4c1498d4b16bd099e330844116b619cc309868d1256233c1f78b3c821f0fa4201407988460cbc11e92cf003310241be40058cc2001c03c8019025a4c9c3098a930b061a2c492886b021e0b6413382030cc204b430993271526160c345892310f200141ca8c2a800b0c0c00282ca85b300645a3410f80f20064003810f1819099e64a8bbe821f4c9c54986610b06029a064ca19197100ae1a3829d08a610dc1018e4505b203240158421061a043c13342fd8fd60bf2002c45307da0d941228431040a34a403991bb035606c40c290d5010607740b383990486001465c401980f200620f0c191031e2e1205ec66f266602f49794019800e0784128839b1a9e184c33086730d1a248c43c92bb01060e541ff801907ce300a1ffc083072a2e14601818f0c690e6e330800703c2094433986130d1a2484481839b1a9e2a221d8c3e10de10e6e309866126021f7c2de850883c3001c531858303c214bc5ad8b250c2609d20f0ca630b06198417486730c261a2c491887903c22cfc1cac191043907860f08a6305d219cc19983f106ca129c225866105d2184c2c186730d16248c43c892510d6247c83a808316be11e401080eb044a06140ee81671c3d0cce2c18661052b029c59e41e18cc2298c17486130b0619cc345892310f20d4425280a307aa020c0f08191167d03860b483968033078c0f08167030a006203cc661000e038414a8395264e313462986130b021a24490892511e221241998683020a08ac7d38bed24de2efc3a1841f0eda428497980b523ee01e429a4333800e038414a8395264e3134309866118a616043448921113e247c83a82cb17163eaca028c85080a0ffc61580eb0d6a2efc3a190a1016a0ccc15c43958f5a001c92493e50cc24aec1ca85810736184c3448921113e142c01f926f16da42843a18299064202d415c84271a9e2dfa1cdcb97135a30ca1cacc3718e22e6c30994048727109c19983e7047a0c9c15a80b508120ec2193c33312d90b7e8428a96823f0fb43f5824524ee01cc08f91ba852b0b7c0038b5b168e0c9c0de8295170a064477742958cc2184c14a43279626198401f81c3166105062299079044a191c0a043238b5201ac39182118ef61f2a0d7c1031b8a3e72070c007035e03841a683270726040c8028f9d0c8e0c8c0a0c387035605044a48149008208421c9c613039e19845c59405027230aa193c1cf0b62073c3308685027230a43389404839f0d3425f40e1835e001c07081cf1a3e3e9c191cdf305d7353c89992f2839f198416540e18cc2001c1aa842d249e42d49c09393082e10f40de84a31dde20e479480e11f5606445b1823d16ed03861aa842d27024e4c33080e106aa493c85a8417094610b49c993810c36073c07a8ddf0e5a332c36141af800e06bc16fc7ad168d06be3308b4716b6184c15881ae85972e2c5f6803f18990ac61aa9394837f2fb401f8b8a835f0a5458940e1986650145cb403f88923eaa003c03f15fe00fc00382eb01c20b2c41a8c6b0cde098c9808d4d179a1f7c32f8c1907ca05a40df81af18620a6c1dd88ad1726231c1c98a77154506fe30b806b0efa04e412d8aa305be139462b82a1135d06be21f8c3082ef185c1fe40e185d60ac4191800705d60e4c165803f02ee03845e68425035d03861c9815701c20c445c98bcd18d6197c33a83370d6106de2c3869082ef00fc165800705d60e4c19181771a9e0c440d7c157172630c433a84fa82ef001c09c82ea82af110c5c940e190061144101843307da055c1b28eab037e06dc8bf802f035e03843778177004e0e6c1518394864749bc1754311884a108c5d642eb807e2d62165c03f0382311a161c5871871070601f81c115fd087604183e103c10706003822b03821954003844d007e2a8c5c98c6b0b1a19d4960865f014e30620e0c007089a00fc1a48b93131e4e5460c81b5877630c2094c333272d049e11e82b482472c1c41a8af2822b0f6c33c40778d020454259857680eb0d2c9c0403f800e08ac03a803f158d01d601f807500a60b9c55d407580ee00fc0038075160e20d4579844d069242d455d40758cea1984003834d00ea2aec980806b0fbe1df44bb86070cae4bcc345816705d6248203bc675007e198403b8123024e014c22d868f1256233c5798a55004a2b32093c12300ee19d401f8661000e2bcc583858115ca4e3c49580eb119e3ba45668d6504822b9a091c0770cea00fc3308685064e014c22d868f124224945838a55159a23c44358849024503a60c0937e81c70cd42128fb880ef00fc32a807700a603a42bd858301c62932074c6750cc21a3c173892b119e2ab45228025156901de32a8675007e19840038af3088601d4347892b119e098c3838acc80eb15ec03b8af8809b0cc44b6403f809a00fc02982e71625019e5df883517b1013601f804d00ce160c05d805305ce039472f80830662366c03a8e7b0a0a185c73040759b92070472b406780a60b9c592404d809a00fc03a806700a6001c17380e50a5e049c3f5843501d204a42bc82ca825310d43f586750cc2397c35681b50c12) (ReplayFast.packedGroup 6 0xffc5a84231a0ea2314118839b167e04545924231a0ea23145928b3d045b0f9401041cf82b615e480c830f02f71d243ef837306a608c20adc007003619845ad82cd162504561ef8021884a11046c9401b800a001c08a801b004219bc980833f1a9a1f7c0e78c5280432d1c00dc127040a0454227842f00364e048f892e525524c0497990a126661b9c706876b044a1ce421083b50715006e00381150c2e049c330801b16be16043d68b5b0a5e298c339868b04e62c9200dc007022a185c093844f040a19843fc82e90ce6006c2c0868b124a21ac14a811f07ee35343f58799131e191c15f82c926e60e7c0ad817b1be608b4075802114c50a561998a6280371fe417486730c2e113c1028661052a129c08f83f71a9a1fac3cc898f0c8e0afc164831926e60e7c0ad817b001637cc130822d01d60bac2c1868b124a21ac00d42eb95022a341f082551b010a5633986611552160c0538b3a827f10b49204127822a0014003813f0cde4c043ef82eb0802049c6298d4d039f16042044127800e001420093010fbe19bc33081270b02160c1448b9b152e49240b3829517fd049e003800508024aa498086e70ed61f7c30b93e50cc21a2c48f8921124a41d4481886b1a9e100c330883b190a10f422480eb061a3f3c1a48127270a073a200c43b067e353c92583d085d7045409f866f000e185c9f2866105d610042c18c770511107e481938488034c043ef866f08023534204c0e11819100698087df0d16247c4909075120610046a78403a70a2dfa200d2a926021b9c3ef883b190a10f422480eb1a9e1f941868343053a2462186d38517bd0bae63b8250827f001c08a861727ca0bac330868b168e2c4c217924b027d0bae2c08b5e85c710a492541e18b0612ea08ac30d03c20b9c0f0811505c34ccc1758fa681a70a641b18427047a034c18d91811171050603586b90876114c101814125e61b4c4ec414182060d340a0420f889e0b8417341cf992a2a22093cbb3014e29ea08ac1e11a9e0c340f082e7061a07840e780070cc2083c309812726021f7c08a8c0d077630aa08acb8116f2064408a8d6b2709049e003830d03c2073c107866125524c0409c87410fbe049c6068bed02d20a562248e3a824f2d945bc8b6f084e4e1414c890711462d84093420fa7ca2e245dc8c0700d64aa498084270e461d043ef8aed19e205a4614813917ce0a642d4877b0f960c6411e83e7197d073e6a792bb0cde01ac39182e7085a073c1aa8a970dbe098436141e1861a07845a3842f1c6e1e9c17180e50cc2083c339852f0802160c14a440182fa05e453d86c91511083e17180e5000e2a942c18595010638dc0be820f1c96366405085050c2e39320f0c30d03c22d1a1ffc34d0e250e6e21a87eb0f320fb41b2918c872b1cb43e585130eb202fa0f0c42f000e4f941ca852f01ca4b8c92581bd1c9e07841cd439585620e545898b3f07762cf21e8d3e5172e30cc3688c1c8763097c3cc439b81ca198455285830b2a13cc7278e5f0a92168407a439586aa493a1c3d3010fbe0df68cb82d6861b0c348188b4720321f7c3a490310ff20ba41b9c3730b06298a1b9c0e116790c36003830d061d0db620b936c861b1d849548661168e184c131876125524f94252836d0af21a2c48f9075061a2c4a1b6c35104610c3e3b090190fca0d8417483530dd10c3687793af10750c0e3398f468597160419b86da826f04dc85041d183a22a42133c32b1645094e22083ee841f05a459b40d3888a0ec2058c21b27a241ca052c2a3016100ae1078bdf174e0f9419a8464800b0014015800708b2099a04cc37307dd00ae12980050cc2001c01580a5013219cc309868d123e24ac83a88cf1b3e034c1158b6d0bfe2e12069c6730c261a3449588cf27e2086c1ef80d284372ed42e08be081a719cc309868d124621e431b8425176a06448cd4099954a164c6198bd307be10940698461013223249f2887925e63e9c0b381850c2e077a069c59318661184462907511f61a92064c42508462eca052c4590cc20324069926f025a19cc309868d014a24ac18788cf0619034e22c926f025a086c54140c981a61b9406440d3887a10fc9f884a1151e0a741a281ae8193198406486730c2618dc211926f151103269378aa48057094c6a78007000a094c0158661019219cc309868d123e24ac83a88cf1b3e034c544848514f5034e06982cb05b33e740d5937e8597034c5b68b7f07ca119419b840081a7347c069420f888217041f78bb281a72db42e08b74819300ac5528bd3183a032468f83d081930b2c1f2809907de23344848ae5027231c204cc4250cc2148437c402b8cc2026433986130d1a247c4959075119e367c01580c914da17f41498a83061e2aa2064c20301920c0c16c40c981a610dc721820f070e05bc06442d98bfa2dd2015c0990cc219cc309868d123e41d46cf892b119e0b649378a6d00560c361498aa880571d8401542d98132198433986130d1a24ac467926f15120db41f74099954a0b2c4d2892b119e17f41498bfb013231c2165cd1f27c9094e0028459000e094c133c1190b0604b4408892b119e043a129c007000a094c3308b5b0ce6184c346892b119e2c941978cb084a719841338b5b0ce6184c346891f125641d445b88cf1b3e086c5318b1316622cfc14e845502060d141ef843f0322)) (q (ReplayFast.packedGroup 6 0xbba0afc0c723a1012621d86ff009231a2099c0d50a321674235899a809331cc5eb8b5d0cde057c22c8523009235343a1935b066e308409988c7113e22b41c9415f96ba0cdc3a184590a4601240e2843b0466114c6a782d926fe4bcc85081ab02be08940aa81371e9108ce11984590a4601240e284968467346c337833708b2148c0248d4d1732308463786cb1075084e21d8838829300c40488148834b00a402481a516ba03fe337843b04264284035824d0efa03fc12e8a14834b2ff401481a51a8230820d2cbd7034a08ca123c5a90cde10ec10990a100d64a74126423388462d7461a866f0876084c8508167016a08cc17d829a84670a6418e88b1114608cc15c41a5805201241238029034a0e6c59c424785022c840d2c66f0876084c85081a5049a4aa43a6875900d60fcc123428196ba19bc21d8213214209340d280b502ce108c95493010e821f7c97c88a1115e0a0411e838285031d643a683d500d6091e03982468093012463441af868a0a740d742738202009a018c7f31f4e105c0cc819f022200c4945425f87e606940fe41499f4e04140cc819f006205220c1c439030501260248c50835f225422a81ae80930124116d26f16b9060e313847f03050126639822d00522d745eb866f21424bcc84183370e8602d40b3824d1842012404692a5186a0fcc0d2825910aa35ec40681fc845b00a45ae8bfd17ae4284979830b0e8602d412692f9011a2294461822d18be08c62d181cb8c5e072a116c57d1a5d05b60b68175004d08762d1828e841f0a7c94541ef8c4a13720f5c669248502ae9198d7125b21b9c333842f153e3f2c3b580ab015a1b0439a81ea839f090c01341b59f4e041472891e5241642220a6c66703dd003600682a6818325b41f1889f1f9900a658292f10051014622083d706c6273c0104029960a030455d92d9005248cc16784ee80532c1c014814d15fe496456681b50cce014411692d90e822abc1078a450642073a0a6c02925b235c4373876b0e6e1cd43608667029900a60148aba841f199c55581efa4860652014d249005107ae0f5814d829a48cc101867b24d2196c42293cb1a1e4b1c2e141eb84061134920847308e249c467091c7062d03060608abb24d20b9a060cb0715fe199c0f7805101822be42458c8308720c2c333882f24b6204c10740c1a4ea03046419275045a10e43338197105e19ec3c181eb201e1a6483188130f2a41720f5c4390616199c0cb865324ea20bc11892f32666441c92d86df043a204c17881ea84631e0c38c8c6c81830304883422d8afa1614526409b853a114404d421d95d20d0452641ef8cce014492c84390ca6199c418882f0dce124c92d82ff102607bc16480a1229d07be0f78af90916083e79f87a91ec907be0be8ec51ed6122c0f241cf8cc614fa060c1cf159e030452441cf86560cb452541b5948a02ec556411582d22cd202bc00500ae001c632811518d6311c41a865f060624ac4678292822b001c0028c650c26015c9268c31032210bc0da8b93022a19bc8f88d4f152e0bfc99991331dd506d62de865f0322184c33990ef088e0eec4418d211c7a3064423857902421fc46a6879907ee1fac2f186490c8e207424e87dd22ce1c1205ec44f017905ee2c68a6a80af197c00281150cde40545e6843b10621d0441787df000e319402b815b1a9a311c60c83e502d24e14483890b114622d403c4057822a19bc21d882f0fbe001c0028c651726015c6238d9f1a9a05ec4404057800a2e4c08a866f000e31946a6805718320ac40da4057954610b430986731726063c02b8c19143a0fdc5fb84bb0892363c2bc84e511061cb442390ff1a4e1fc424e881d0fbe155471d86a30f9615c40b3821706a2343a02bcaa3039e30c49c9834b0ca22fdc02b8874839f2a8c877888310f208720bdc903270a30620adc4e9041d04560028b5880371e643f584350e920fdc12f92c0800b001c002801b022a20d422c8661067e184c176866f260235343ef8c2307ca05a49c2839713ee242c2ea809f116a347c14d8c3682670f94211845c822b006c22c8661000e056c08a866f25524c0480a87df00d6353c185868305c204b430981330b0613941f48a89039e1c940b4890b00fe21f40f141338c2619cc3bd87410cc21a2c4908925113e23c4481886b02f6073c19a80bb025e04cc29a92f901d61c6428b830d0f6a15ca0e7d385151105ee9c28bb2822b056c00d8661000e2d6c3398613022a15e42c1817b0456073c6a687eb0f320e6c3ac93f1164a2cc45318b3f084a0c7408283df03de0b1c22e41ef8c92479484480bf093a1f743f885bd0bc1073e1f48b2516622cf401088c7113e240c2de81690b9e149c29492f882f704542bc800716b605ec80c4115800e006c0ad8b5b0c2619cc330868b1256233c0e7822b03de0e6c5928b3f022a2cc20f7cb3d166208b459241cf800e001400d8b5b0ce620d480c85f10e921f7c1b9415b8036198400393e502b619bc9549301202a1d043ef806b1a9e1f9418581cf0c2608c42bc857b0b060fa41398b8f14da12ac1ca87250ef607ba139d19713ed08c6309868b059a248420f8b7e839f353c9f2866104a22f4c60e83d107ca185c0b4813917f60c7401088c7119a240c94d89090dc20a020adc0070036056c2bd8583039e2d6c1188d9f162508c61188a631662) (q (ReplayFast.packedGroup 6 0x36605780d917bd057e9fe8056800b2b740028c16815f02bc3d6815e83a302b499185c3226102be057877502bd058e2c1823882bf057c0158c0c82b744cc36f8228815f057c05786f5020902be0ad802b02be30342278205085e086c10e80110cd61aec0e886830a32165c255865b072202bc1ac8421272a058a0e8c15f02b62b7c54481d100563034217821b043a19ac2278c150c3602141ac846f01420bfc704421d80ae2ac210dc2f3003a4dfa0e8c32d063e2ec20adc02b02be30349fe805702b62ac20e0c62305b900ee01d923504d506de2c68a3082bf0364015877502bd06669d3890e82bf4bec5a340d9805603640158e3715e62d1c02b8a930cd610d46a490bf27aa314c1ad81d10b1a3332009c1c10cda2a5c009821481b3057c06c805682bf1eb4579414992be1742018c319029100ae015815f006206620cfc835184506667d38199033e0f4c59e415f80620414018802b25ea2cf2082c05715bd03363358681020a14642ce9147030212d40af80c70d5500c6018802b036e086c0668b308437015c56b41f9812e350a0dbc02b01b3352406c41a38c2a06da07ec31d04cd00c6018802a80c7015c091403180c649bc85f80310123015c55d406380c64bec07e82ed25f62d7c592832b05321fac1fc809116b619cc305865f01ee2d642c087430d12248444f823a82eb0a0446640fd80c601e624687eb1a9a0fe48b1807880c7116403180fd044e048a031c0fd01b2015c0038aff159a2aec5838b01084a1d0c85080b50c16018a07ecd4900ae08b2018c4310fe600c420a817504860fe41cc40f7a24204143418fa70332067c10d40918c4e0242066d0832596033406180fc812303dc0ba80f7034602440fc421b8b3a451c0639193043a482a08fc58d0b062bf2015c02b0442047c54485f314c5047e110802b05d219cc14a811f09d62cf208fc8350be642fc08f8b3f04362d6214ac2e905360a542758b3a85371d242f98b5e844300ac14d845904421e1c0e8802b053e20d459e8bb3071a156460c429fa5f620d4592855926162d62110c22100560a6e5448273a5f6298a110c02b08b20884139812d18460a5659e92f3205a4c040b38c190fbe160c16b428192121342139c27307462cea139cb3d205a08d4991422188b20fe497d87eb1a9a1e643358741044204b43398b5f16b209cc8b18583017614cc5a84221a5f60882139cbd9179a458c2c1852f0a662f12110c48d16bd02c6268812c805700ac56b802b14aa02c4015822115be0ba43398835217e047c57f8ae704372b9449588cf0a6d02c6110802b14aa1164058821b0ce604b210dc441106a2b34212865f130502c641a8007159a17044668abb1212054c32b82aa805700ac541802b04422a24220832b106a015c22c90bf016204b4339861314f6109432f90ea816320d402b878708b242fc1ad832b05822a3c39e9073119a4bac2c38a9d0c463d12015c057005642fc2338b3c80570884058883500562334484853081630d042c6883500ae19ac22c8685086a1fac9ea87410eca1d4c058812d0c2620441fe904d124a24ac1ea83df0eda212446787b104361c7465c807310421a0c66290b90c6102c641a80570cd64f543a083410b1a0b0405888cb119a212448487af05561db423a86568443088456f822d9a9e2aea110c2211846089e6a6866b00ad08861108057205a2cf2110cd4900ad08462d980d70ec6153c4f441b5888644720d2c5b31b09066e0c991eb044105960cd935e829716749458273029504ce336813282b3056488c400d845a0032092c36d08e504461a9856281ef4c8c1b380f681fb044432486470a72089c20a80fd01ee04940b240d181ae1da414040798b5206d2006d1ab001901261c588fe80471d7c335882b0fca4d542d986ab254e02fc06880230f890036024800d205a2d72006c00d009216dc0e281a518a100365ae800d00920d54051930100d62054108400d96ba012431982e100924aa43a693010876080c03c845725e60e2c3698421001a05fa149d2f3266644cc7d3407980920ac403c8293168901e603c8bd6851f0d34335875f0b664d54156882a80f33084024807905262c141a6832f051d0a4e024813900f301e45a280791776302411e8be906362bbc1f38299084e4aa498087410fbe0ad40b492ac82833b2440b8eca80f32f5c0a08b0507d2308403c802117f901e603c9355049605f41494079865e012411e88c910f2231c456889f1a8e05f40b48b2d16aa01e414c861905662d34295852d0b6a316476a429382d208f47584141809240b40a0802907d201240358723052608462d482108527012468d93010fbe4aa43a0902d026e1f043db8293175e2da45e481690cc638ec0678bce85270c64212845d118e227c97990a102ce02d497c929b17b90a3e0be81691d650a063358fe2844b0fdc21792c10fd60ec20b0cbfd04aa30d206cc66b01b1040e22a8103040a1a0c32c85190b3a08940b04049a35622f40248c5083b304cc71641b18cb616fc06f40d9a7aa0414341859d232603648a341ab820621c434186590a3216742b981b10356451c063920b0fee43ec24881d884774b3c11d93cf0fe5097628c825c844b196c2fa914682c31a0c1028519020a08942ce865b02c247ca12ec18102bf19fc2ce8be5228e036425a815e809301245ae42339156) (ReplayFast.packedGroup 6 0x1ff428e83970fbe1fa416b80df02ce0a946be807301b605921cbc4511242227c713837f0eca1d4c14b80df26ae00ba1cac05101622e2a1bfce270e82076e95182b881e702c402c8a928163014407981db06fe2db433a80af05d640b40589075118a0d4c2118bb10b1a3962058c0af00a2016407981db06fe2db422186751a46087c07580b10cda189c2fc817105a61d4c95387810af243a45cf437f83b603cc028892b119e2db4057902d01e60bac06483538886118c1a08bd883b703cc02c8a7a81e7076c02c80af08760d4c01288c520ea1a4c0c28175025a189c079417582ea00921a9c0af087601641a9812d0c4e06760ce80f38dee03ca1a9c0af205a076c02c81751dd22aa2196c90303f7465c2e841db80b202bc028902d14da076c2c68b9a82e3146433682030cfe067437b865b011616fc0b841db80a202bc1758b7f0426076c5c7859727f5076e02880af205a01645368b9b05d62dfc30a814b87c60ff2047c3d906fd016605786ff082238940b581db01aa1674945814b011e01620f7c44917d9053e33081fa820f166c8bb40af968e07bc0758051015e041c0a786750886087c83a88c5065a296458e866109f9053e072839714ad041e0f780eb06a619d4221821f20ea2314083814f08460cca057c1ef01d602bc1a986750886087c83a88c5164a0cb60128a628537166c335875f1a6e20ac3e293551d9e10443f2829a815f0d4c01180ae829f0bac1968b16815f19d40f780eb0886087c83a88c505d6053c2118463020e02ba0f7c1ef168d0e4e0288a6c83df07bc0288395072603941cb8b25084a0cd47dc8b58872f0b647344395964a0d4c0f78393004a23344848675084a341c1ca8b31147e02c21cacb2507260d4c32f8425088619d44c18b5e872707bc5314391847a2cf21c5c05117250dce5728b5886db01445b641ef968e07bc1a9436785d62eca1adc3e3200d0b3e1eb82ce865b170412141ef964a197c19681ef118a12120f7c67506b61a3430a811909a207ba1adc35b06590cf619e86da83df41d4349818503dd0d6e49588cf09090d4e0288b12869b0f8c31b433387c64d12196c2eb16790c761758b7e863719ac40493550d9e20aa0b2c3f310aa11440b28026862f29ec2c18bcc8547298c2c18b5883f30f647ae41f18a5e2a8a073c4cd08aa0814979866f01ce10ec0b58a9f054610843ea930080a301440f881f9046a4c8c35b41f9871a01420f8c3bd00a103f696e812c80a301443ba8b4680a31a0c83f822b005603f431f8641164a2cfc0288b3081fb08ac01583150846116407e8a631636118c466890903f204b432f898321da08ec2c18b5116be07c45ac41f98cbe19cc30581f8862b110459841f988461164875863716360f5c52f40fd8f5a08ac32f80f72242347c5ad83151f4e0614305867316b22c9459f8b4716620f5c27a88c5119a24344848d270d12145424e85790b022d440fc8b5e815f03f40574315845600aa0d8c67f03620c52175c21725f6197c1b882eb01f608a41128b250c1619cc346892b119e17045a342839a9a193498587990fd6207c412872905061efc92742839f961dac360873905062012157cc2b088e064c15742eb842e4bec175430fa5f6085a186c60b17a50bae1758b2485fb14bc5e642eb85d608ac58942eb886a085c17583f90fd612341cd82f1105a197c133874d05fa19d4346891f16b640f459f42fd8c122094384918c85e310d43f5882f0c9220b440e87dd091d0bae175821716be197c22184250cea0cdca01898322922314305861520ea1a4c10f818501d607be5318b5b03de2d42177c3f9086a0b3417e42eb842e3aa45a342e79a8a4a82170c4a108c50b7619a914885b31afc7d98b66859f064c1ce42cd86ca435c0b680a584120292143d0251fa60a1c136906913b63fea164c193203a160458342c78c161912161c61722910b06157844715cd0afe02b8afe85634424911854a845b111c11640b38bf219fc28c80b2855b204c1cf42ab839217b20d5c4af19f5047e22d811f149d040e0d5810285230fdc14842678d661abc40242179a9e089c55d4127a0ea32d457340fb805603ec0c182ab04ce116410b8523024d085e17480d1042d0aae11280fa824f049c58042a784722a72148c0a3069e08920c1c0fb03060a4214fd3fd000d060e1fa87eb0306089214dc7230f761efc28d802e85234c2c00340618e46018207dc0fb1a9e2d6a10bc05715f503ee10b80fb091a001a116c65f07710166336805901aa0f2a10bcd4901f703ec0eb8835026b1fac9808b4681f703ec63880fb026a2d6c97d817380ae2c0209ac0fb048600ac5cb8c4d217e2d6c97d86450cbe0cac8a4842517a503ee01580fb261604d45af40fb848600ac9858173026a001c31383f90fd6197c14a8a6301f64edc5a8829116b104d60038685026905ee3478ae502f505ce0038685162604d63f58435045a17cc09a866f02e6389c37582171f961dac687913f0a3e4b22148c48b0c2a3d8a07dc4a90b460a4404b850d020203ec902816d073d0a562c6850284bb19fc335825c85031604161426b8cfe16749704267a5260ba2121c22917bd08ee30a85890d1508e62bd8532845b189c1e142299a9e2cc20ecc66d08760762110c749073508760c9901c81b3197c8a440af962a0cdc597402b815e00ac06c877517d9))))) (q (q (q (ReplayFast.packedGroup 6 0x45e00c8675068a0a744fd811716b22b9449588cf09622cfa018c03101af19840fc4031813a035c211831503f21604018867316b644845894031803203cc87680311615035e00c81af1625027604e8b5e818b035c2ce81f6813b2cf404e867503f22b9449588cf03fa090c195846507aa247c83a89211206006406880fb196a19843f58b3f1a320994062836502ce05b4122849b0162182c2de8b4f16a107f604e81f90cc2160433a8ae51256233c00c938f01d635941208b3e83f300640688b58813b006404e8b1283ef0d148ed410387d60b3207bc0f70205066e223819a83df197c11d412188d204820e0d3d103ed057e0e2815e823f047c0144013885a004a0d2c211034901de3c180768373110c0f741a78cbe00a20c1c5d703050406080826a8137081c04d4033840a00ca0cec1c5044d03ee1b880fa818b03141074057838a015a053c65f014d03ce41a84c481c7197c15040cb89ee1262057c835130502760d7802a80a32d640a78b30803301441b3801907f610bc92581f91769024e1bb837505ad0146028801901c6024c95493fd07f60e9c317872d00d649ac38a87c10371024e07180af012600649fe80e51cd202ec5ac4093815e298a02fc42f00224d5423b87530e4e0702028c0af00a2182c02f8251003210b41fd838f0901017e0d68051815e014400c842d26664284643926b24961134065902d00be49c4130809d0125032e00c842d0195014607180af00320fec217933b00a2189c00c83fb085e0bac3d38dab01e5014600c83fb085e4ff499d80510cbe4f94346892510d60674531936116563294594419d924a21ac5878b11194a295a0b8d2371d3e07fa079c2871109038e05784870031032e1fd8480815f00641fd82eb085e492c23687a71eba3ca413682851aa5024e6ef8f8d04fa3cea02cc23d06620d7c7d4401980322efc071801900b202bc02880f3019604b41858171255201ac98487410e46428405a809302eb08e462040938ffe189c25780930a2105c600c80e302e21d0c629417180a2006405780f32612038c33092a305d62a4c2c1868f1242227c606832718a5032e07180af26021f7c33080ca81e7038c05792f3214209340b38059061602d400c80b101e505961578c4c81e705c4620408f884e08f404740e380320164623401981e6038c33a8019015e059421181750cc2067409681a700d60e3c3ff83d5073a4d140c288cd1d1e242425786a70d1d069e0ba80f301c619d400c81a70cc22b94347858314f106760b280e302ea03cc00c819d0c5e059421180e30cea05d433082eb015e084c22182010c1613442de8637123e248448193011fa636343ef83750a4a0b5a0d3c92b119e059421180f301c600641a98a7a833b108c33a86610d4e1a3c49588cf066505d600c80591799059600c836681e702bc07186750032016497990a102ce093405a808d01e6189c0d381fd07aa05945e68661033a108c9a288cd12121a3c5728174833b0bac0b88baa81e702bc85092f3049a016418580b101e505d62bd8247178503ce057801901e6428405a92f302ce05c45e240f385d6038c2218675003201641888bad178e197c305834c81c700641b640db82ca07f2058c08d0461006606d801901e602c402c80af05d6189c0718661084a0b2c33a819d02ea189c33084430cea121446288cd20ea2424349821f0d1e06140758218833b189c33a842502ea2a1a00cc0f300a2299405780b1033a0f8c97990a102ce02d400c83f3047d00662508018847f0e3c9064019884a299411e83e308be231c44f88ad00320aca0cec051063903ce05780db016203cc3308425059619d497990a1049a023499980c306d6189c0fe83d502ca4d1446689090d1e15ec1238c6081e702bc97990a1049a023405880c301b6016402882eb01e505c6330857b091618540b889210d1218f431d82d082e323c44818fec81e74ccc1b592f302ce0c2c212862703fa0f541f984a102ca118446388ad16fe05c40798b8282e3122c5e041658dfa1bea06dc2eb015e016405880db02ca10940b886270cea05d6035838f07aa127c1ce417198d6109432f84430cea260c55141658c4e109497993332142030c126836b011a07f41ea83f3268a231c4568c1918624bcc0b3842501e70d8c96a40db80b20e2a065c5bd0c1613441968920816302c408c812d00a2016405781750cbe0464096833527ca10945c980bb0b06134487689212552101469f40b1816204b41c9865f01b502c605782470162109402c80cb0cbe31941658c708197032c33080db884a182c19791488197134449588cf1dd231aa058c0af048e01445cb82eb015e016402893e50196197c9f28b9b01622b92065c65f084a055c5c8833700a902c697990a1016a059c5cb83371256233c4908903113e10942de860b0ba21f7c713874105720adc202823f06ee2dfa02cc0b1177e02bc816805101624c2402c80af0876032c2688d67025a18240ce40cb8162314c1ca80f3016201640578051019604b4984891f20ea348c5f6862702e21d4c3c040cb81e60e5402880b1261202bc175891f20ea32d419c858d1a46248444f8c0d17da30ac305842707e60a94202837f0fbe0b5c0b38d7d016a036c06582b302ca0dd418d9024854b247c83a8d2317da32d4615845107e6182c32f83390b1a348410f818501d6) (ReplayFast.packedGroup 6 0x9e45ac858317aa01fc81d826e80f32d642c1809700f1040633985890c221a2a07cc371000a040407c80570222036c035866f087640c497986bb19c240a410a816b264602b42e186830419007600e89d882030dc400293e301f2015c080811101b6080c035843b255240c435d86af0d721c8c09a813708ae42849e58155070104de1f98073104504d6954874100ae0444002862f214202d4090c2a7154504460028a54820303e402b8371000a036c274821314aa03fe0358723018f0fec06340f9a05a036e0028a6281a7001454740cf9b1e03bc22482328187111c0c985e51a41025e32f808d8c1612ea03cc595140e2c7a016c42307c60cec22e401f88460f8c8094005803e01e40518079003e00b40468007012e00141a7834901f600ac21780110cd6017c3d3882f0186204c063d24d019d030e1a4924d018d01e600f802d011a001c1fb842f0dea19ac3d3882f05fe205403c80c324920e1203cc079003e0fdc217802d011a001c335882f102a0bfc37a87a706920e14538813b04b9023603c802d003e001493583fb0c4e0d3c1a480fb04f205c404640c3805a001c13f868704ee16b432b4097803e10bc01680c3000e19ac41786f526aa492404b80a3102a205c1c282b0812f007c9269249085e00b406180070cd620bc1b886f526aa092c008809708e2017c22780c71026033e8a78ccb0b5d031e3ff8d5910462844385860322b2458204bc01f249210bc01680c3000e19ac41783710dea4d541258815102e0e145388147012e33ac3438f1d04e23e0a061c01f005a49ac924842f245e189c6ac83fb069e0dc40b880790119025e79886871e6502363138a110b5e025c0a3813b0b8e207c3f4891d019d01e600f802d0b6e0a7a016c01f000a00b4580805725622d6a036c427047a0f9c1c1402d803e0014217926b07f648bc148834f0f4e2f4c60e823d1e2a0f646194023816a08e2010c1d7033d007e011801f106a008497a8b5e8047007c41a80230042018c635802d013e19d45af862725524ccc85092f30e8202d4061824d04720dac04680db18c1007e00f8049826a303200fc02300420dc400f80630cd6167428c81010cfe060406390fb21a635f45a3401f803e2d1a016d1210045007e01080230c4e080c337930125524ccc85092f303ea1fa43f2802d02d60934046825f003e03e40d840238042001419f402180420a3c0248023000d0126010828f00ae001458080ff16b5008e1898627193a1cfc0d48e1b10061cb498782e68043008403c8023000d008608880791b56001407d801f167a01e46d5801f166201e46d5801f164a012403c8dab0c4e007c89093f107c6008446288b7115241d45898b3f0cea1a4c10f836300da0ebc2d483be809301e46d58b47003f080c00f843b26024aa485092f308ae012203cc023000a015c580824716b50016002924900f100160908217000a2cf403c842f2496048403c8005085e2aec5988b3f00ae064437a8477164a1d04069412180f24b7403c800502420a4459e412180f249ac1a783fb000a0dc421787a706e2069c2ec8b3e81a320d45a3407980f2001417680d080f3001403c85b727fa0242058c23d161101e605887eb044200146a4865f00ae19cc55d8b59167e182c1fc916316a215ec345891f20ea32d403c8b128163034400280b10c1605f459e8abb07ca05a402b866b0dea1d7c592882b072206940a040b1800a16a459e80230b7a182c32f867316b204845a8872d012e18bc05893c3244e0fcc8d092051be1048632f857b09161a2c49089030b9e17341bd8f1b240a3d82068c005168d02c62de860b0e5a025c31791632786208c91387df093a1fc42448199256d0016068866f25521d0409b8121256249bc8548a9700ae02d40b380b1042e4934573800515ae2b7c3818acc800b085c0028acb25da2b52090c13701624bd403140b1826e4c043ef92f521424bcc1e38167049a02c409082d6826f19bc80a902d25524c0437385d70d0a015c123821704262bfc5668adf00d61f9418582c70b520c8c05f81371dee08f431886071f75034609f8673035e034441a930125521f7c3a0863302464bd485092f318d60c2c05a8167049a08e416b808d18c215e40e540d18c664aa498087df087619bc0d7813f02464bd485092f31bfe059c12680b101a20b5a0d7d2f500ad069e1c88b24833708140b685d7027219ac28c868304563e9c23d865b22de12b20b9c6130ce61a3449588cf013206fa0b6c0230271054697a813982a206bc02b803102da069c09c82bf05922b9a0b6c00702e504e6926813882a300c40038057160204e41aa939502720d540d7803100ae0afc33082c103260c8c5594139835e19d4018800700ae085c0b68aff16022bcc56f86610886108c1678ae702722c1c2c082cb05aa054456641398062015c0d78675000e2c0410b8adf08460b3c573803100ae04e455d416d82da06bc0dc8031042e19d402b8aff15ae2bcc56f8661084607e40cd8b0683f3015c018800715fe198410b8adf084606bc33a8323058e0d720d7c031035e07de02b8ac6835f045c0b6419b8b0203ca0b6c0310121045e01882170525035e10b802b157903461408c450af630fa04ec36307b2066a018c03102220062018c019252600649378b4716be027401880d7003219d4211811701a22d642c080f31661)) (q (ReplayFast.packedGroup 6 0x8c002805f024600e441a8a930b1a2d1c98087df01c500e6036801f0046017c031866b26aa048c1548371000a0d7c12580390876185c15484ff05fe016202fc023003e017c04f807f011b19bc980808f25e501fe03f808c811f4ccc850816b040a1a0c08483b7021602b44a8408d803e008c02f809f05520dc4002835f16be039c10986d917fd017e02f800500460dc4154801f011a084c1af8128811b017c03fc02301a1017e00f802300724aa43a0806d18a60cd422192a3018100e600f8b5e8047001401c807f00be023402b86f501fa2db433a808d00be015c37a8023003e2f642c680a6811b017c03f8039003e00140888acd0cbe014c37a92e5160201e408f81f7011a182c56b868b213e247c1f8812680bf01fc058805f26021f7c047858d01c7020c1f381690c2e038c0f1408f800a00e403f80b100ae03f402f842726021f7c00f808f074a08f404183e702d2078c9a48382811f02c403f93010fbe007c08083f1186e369c99c808e82030aa4217801f000a1202046c65f003e0014003811f03ee023458040b18072197c02f807f25521d0498087df003e00140588007023e2c0403c860b05ae1a2c0b389211afa227c05a804c816300e411e805f06e201fc154821326021f7c9548005002202c42c68f1b0a8635f40b386d705ae094408087270c4606aa080c039047a0dc403f82a90426017c980865715f2021c38f8deb102637b207ecc8b05e502c600f8039160d01b6002801f1551017e01c811100ae05a432f807f26021f7c002806d07ce22cc47b887b270a2a941628a6d077618645478a9d07e2017a03fc0db085e007c03f80b100ae05a437a866b105e185c3ef828b01c61634591407f816205a41b8803902fa10bc03f40b180722aea03fc371055208f43d38eb08073007c00284d71d5200e400f80050eea01fc1e080918cbe2cc45898b590976324430582e9164901fe00f865f0eea0fec01c8b5f16622c4c2c684bb035a182c02f8b5a8073007c00284d701b5008e0028a7a803b0074814401f803e008c01c807f00fa015a03fc263159900e60118039003e001403f902d26024aa402b80070fbe1d043a6811100f2062c3be8091066a2bfc1638583017608e41d08af90c0a04ba048c007025a02c4575407f8046007c03e80908047007c1b8800504c601fc07e902d26024aa403580e70fd21d043a6877d01f204049f28bcd178a008c85040fd803e098c03f8b24818f001417e407f803e098c01c8371000a01fc8169301255201ac07387e90e821d343be80c7254603e408080fd27ca0cd40838239171e110c0604107866a055c06040fda61203f2080c06b0c4e19fc23e84b3046a465207ec175188d03e6083806a818f4aa43a0902d000a4f8c09a90a1016a048407e806a80ff007c1318039000a01fc07280db0cbe2d6405d80cf0c5e031a067c0bb000a2d440d680cf025a189c73040cf820224944358ca4818f168473086871cbd01fe00f807d80f64d543f2807d053501e63398b0080734b8c00fc039003e40c4598401f800a00e4174867301f201e41948761202a1bd4954865d0546182c345892b119e007a03cc00500720ba4339807901f240643b090150dea1f7c954865d06c21f9430585bd168613e449089030b9a122c09580bf0d7a2d0201cc07901f2001401c8ba700fe4f44598902d26024aa402b8bf70fbe1d0456b80bb016204b46d593f1018102c62c1837c80ff01e45f6803980fe02c48168057159a01fc05893010fca40b407c8371000a031c211865f062e033c5b6803909760f541c7830c819f4bcc3419029266642840b580ad02164982063c079177e02c603f807901f2001418f82990162031c81692a90cbe015c0038aff0e8204b41638583017619cc2ba927e818f02c414c80f9063e109c03f8079205a4aa432f8057000e2bac3a0932715da160c05d85b881630a6407c831f00fe080c00280b1205a19bc98092a900d61fa43f287410e9a1c8c06380cf00d62e4c05d927f114a230c6988b8f020f18bc07ec4ab081d031e21386751b1e324401c907507ae247c61881ef026e18bc62b40b181f201fc03c8005205a4c043ef80c70161033e9799029214208d40b581d08163311c5c5858325e608d40b393230161031e954874105320c7c2138d8f1102227c0ed40b185ae04b203fcb25016201fc04840b1964a03e403c81c106e20014213829900fe2d1c1518b590cc202ec6488b1301622cfc1eb8305118e227c0d382b2816300146d5932501fa03ac339860b1d3101fe07c80790382001403d93550fca00bc5898107017e4502017c07b0fca34dc20893550ebe19d46c780cf20ea1db448f93f9005e1c8c0f787c50b562d4203cc371012a01e49fe805701f2001403f866f26021f7c063800715a202c412840c7a7fa01fc954874d03161c8c1b88213018d01fe03c93fd000a039421783710f4e2cac2b782e5174d01e6217837100f20d440924079885e4ff407c8371000a1e9c03c866f26024aa43ef874101fe001c128807f0163160c71a82d680ff015c5648427063e0a6411e82b5113a41d42038d8f158101e69fe8057157600149fe80e5085e0dc43d380f90eea0fec926807905b202c458683d91cd501e692683fb27fa03e4077807916b2324458c832504aa0f64688407981f219d41fd842f06e21e9c9fe831900f2) (q (ReplayFast.packedGroup 6 0x16c1c6802f14aa1104211902d0cbe0ecc58388cd0b1a01b4484869100f2054c32b4039800a04e400382510ce6197c00d802b005e108c01c8441000a29541638300805f02f4002803915e5006e01f865f162600fc002802f0062085c5bf8ac70272006c0ec8173172d00fe017803f166200140188ad7048604e400d81d917da267c5fd403f80be00bc0028031042e2cf455d84490cea04e432f93b3007e4d340288b5b01d62d1c0af825c80a3108c028405f805e017c002816c80bf00bc0028031042e017c09c80d500ea01ec03f8073183901fe0028675013201f64668909134901ee002813901aa00c40398b0080eb001409c80d500363134039c1331af9017e002801b00620014039807500be2b7a03ac60b000a267c2118b0706560362039c00515e6017e32f803e805f017c0178b1280bf00bc0398ac700ea015a028c0050e0100be02f805100f601f49fe86f503822cc400280190cbe4d84017862a80fb014403d80050dea0bac00c830680f7014403ad02d00bd014603a807b000a014203dca6300eb01cc002805715fe2b5c0a78a5480e7017c031c0052062006202fc05f1736001403982e9003203ec031858d00be2dfc5b68ac70c2e109c0b486911626248449588ad119e02645c5924d26022e143ef828c80e701cc03a805f00c601cc2c68b7f1626008456382fb01c101ce02f80630cbe001c9f2800502f624ac46780730b1a0c3c048407396fe001402b8b75158e0064589928f1716108c1d9406394da017e02f822901f6018c0028d8f20ea247c26840639552017c114800500c601ca03ac005217e0baa039c273042d019e33f80e880bf019c02f8bff048619d4002865f00e601d4174801915ae185c678807a80eb00142c686750cbe01d4347407ba49a2f82033c05f00ce197c0029361000a180400c860b05d1019e02f800500c5017e541805f15122aa42248067154a0ba453d83210cbe19fc28c8a7b084e001400c8a550cd619d403d842f0cea001430b8169134a248453189030406196c2dd814880f7001400c8a550d622a4a033c449000a019c52a865f1f55019e002801908ce298a02fc05f00ce001c002867517ee2ffc5fd866115ca01d648f9075196a2f849268073848619d40dc8bed00db108c0574067800a053c63580638cbe0a5202fca83000e2a94224805f1526197c002860b0576064c9268a8e80bf2a8c33a866115120a24554842301e5017621883eb014a040c1b2830921ae073a02cc65f000a13442de860b1d0d0126002803989d60062010c005004100ce00284d0804700140a8402188ce0062003c005000e014c00c401f800a02040768130803700149588138800b007c00d80050042353c0cf8c0c80430014176801b168d001600d80050072352402480210066016410b87eb0f320fe4246874122c604b43398023018e2f3411c8bc48047001402c80391a92008c10b87eb07f2458c00d8049004200cc072865f019e2d6202ccd4f007100ce80c876100660d1c1c44021807200846a78b12809300e46a480230042007c002802b1726353c2c180908073007c00280490056098c01c80e7205a0412024c02100b1008e00d800500461d246a48d4f0fd61e6402b874102220fe42469163025a19cc0f881208043007c02e8049106a0082024c01b003e012202ec05f0af201742c18063042e0fe46a487eb22c61c32031c01b003e001460c86f50ebe01ec9aa807d0fca02fc692405d80be1a1c00d80050046088410b80d3091a0fe409682f10fe2017202fc01b000a017c10b82211a9e12341fc812d05e21fc430580c3167d017e0318675003e017c131806700da015c01c92a90e82306456f80bb047203e460a406d80fa017a033c01f1765017e00f8063000a090c02f809705d1017e00f824300ce018c02f8e5d25462cf2033c01f0dea2ecc031902d063e00ba031c0231a9e036a02fc01b003e30146488ba880bb111c54d401b80be006c985805d1c6e07da02ec05f0de6089402f401b80be006c1fb8d4d0f321fac985864b042e019c2e482ef1f9601b43138825235223f44e3801b00be1e649858063042e019c2e487eb07ee0bbc0368627104a46a4214844d08de0c6402e841b1a9e353432586470cea2c9459f8b590176111c87e874480db01741b4879926163f2c3f583f70506201431788fd1039019e02f8063042e007c0c182430de6353432e930b1a9e0fdc1418b590c120782031c00500be353c531405f80be001402c8775043600e202fc01b003e0014011805f0dea0ba43058163003e197c25d923f0485017e0118675003e017c033803926024aa43f480630b1a2ecc56f822d0cbe015c30b8083180600443a9868b07e201cc12d892512460f3c4358879030a4cac17c81dc80cf017c226801f25662cf202fc023003e090c02f80630b1a2b7c32f86170975018e00d801f1845017e00d800506b249aa01cc01f1679006e00d803927fa015c00f805f157a035c03a8ab080bf1dd401c8059803e2dfa01cc01b27fa015c00f8adf012a10bc2e98039042603fa01cc023003e10bc2e9824327fa2c5c6488b348047007c0028a88803f007c0118059106a001401c806700a60cfc54986f5188e160c1c38b4680b3008c00f80050072019c029833f0ce61bd4036865f0c1616f463585830d162d7c490930112061f7c0fd4039803e) (ReplayFast.packedGroup 6 0x30200cc00500460044009845906e229fc85092f32552055400c4023804649540084023802600840028b990882330c83a88c5005900860028aa6803f001405c401b8fa6170a00cd2a90e9a4c04373843b040618b403587e50e4604dc90e93e080270044009842d245e49540028aa717322ff40b08c3501de0272009c00525e23142008c66f24ba001e51b8005803608ac0088217003e19cc00282eb000e006c5898013167e32d483a891f0e9242fc1b98b5e8027026c02e40118022001c59e40118022001c9d9860b003d004600c8011000a04e433580070026006a00cc0190022006c0028139018a19d41008031000e2aec59f8b2506c60f6ca028da7088e063421386391106221c205839d11760a5c5a383ad089a0d249484019800e006c008801903862d1a00cc0070cbe006c0028139018a2c94213866b051e2d7c19b9149002703dc58940118cbe004c211801100420ba4003801b04560062010c4230cbe00143398021087e1d1a008c01308461164003865f00220ba40969329003300145318b2505ba2c4a008c013000e197c002867314c61a3449588cf0022043c55d4011800e298c0098011000a006421c8d37000e052c5af40138022004c00f8007000a2d1c9fe8a6316be06dc0038a6315762d7c02d858d0c76029a009c007168e016401f4011800e197c002805700362aec00c801f0ce61a3449588cf00222d1c258802104c6004a010c007167d004e00380571576007c531865f0ce62d1c0098b130342006a009c44300da2d7a008c00700ae2aec0088775162500460028057000e2aec00c801b0686197c00f86730d1a247c83a8cb5272a2cfa003c007035e00940198013000e015c0ce801108ce00145448b7f184603241a0865f058500460098007033a015c0e2801b000a2a245bf8c0d1846163401c8617045a2ecc6018275016a00441f88d7d04b61b5c01d4013800e01440118021000e004c1f2803d0092006c02b819d005501265cd817714d900ae9c5802a807b0014003867500260f94211807d268900ce028800680571a0422a843b0cda080c28c81530cb201dc0c0865b05a606cc04587d507ba16fc2a986e701e1004e00380510026046400380570cda006c01585790b1a162428c8c610a9a02cc010c02104a100ae0038057000a28e2009c00700ae40b401180130af2001c02b866d00362aa42c38519153a153401080b31549008600393010fbe00f2009c00700ae4bd4010800715262a3c1ed802b154a004c1dd8a6c8057001c02b866d000a184c0c88691124621e416f40218046493454940078042001c56380258456006a003c0070cda008410b802b0232006c0028039159a01245798025119a242428c803300ce0942024c02b0042006c08c800700722b3410b821327fa2c1c2c68005042e2b7c08c823d1e36165c57c80a1010e37ba01cc0dd030e1da44074007804200ac08c800704a22bfc33080050cea160c347891f20ea32d4573892b119e248444f8217003610ec0248acd004a2bcc0268039160d013610b8adf01761d0c026404981364dfa010c0210036001400c80150092119c5c94049800a006481880210036001400c8015003e1984339802b0b061a3c0298b8b1256233c5cd8341061e2dfc211805505c10086010802b0cbe018c0028049003e006400d805500be17cc0028163043a300a02fc4430ce60014211806d059e30da02ac66f000a0064017c269005d014e00285dd0031012608c866f000a0064029801b0bba09a401781648057008c015403986964e4a015ca55000a006401585f3151100ae00d800500320054131928f030e00aa017c10d0cde0a7421b820308a2026c86c9373023a037c12c8113041500ae0028a9314da2aa41448aa30846198419e401f800a006401882e88037006c00f8b308037006c02b902d0055006e00d8049003e2b5a015c01b003e2ffc598802b005e01245418ad700ae08dc5f683e502ed004e5a48012805f001408b401f803e00bc02b93fd007200bc00f80570cd6006c0158371038a046402a816902fa081434185190cb616ec02d892100be16345af405f800a1a4476e85970cad016e21780570cd605a432f81c512064ecc0a4405980ae19ac217895f00790156227866d085a42ac54b88d102b5007e00f802f038a006c015837102fa05a402a401f803e00bc028d02d00ad00f60b48058803f00e401780570cda046400d802b040a0014341851908ce196c11185bb003e04b40a98617007a314c630844108460f94117403d805e185c00d802b000a16343488925124624ac4358879119e094c6208169135e163c1ed80eb10e230aa00fc65f0c26088c002830312422494491892b113e240c4248879119e094c6298bbf02d201642e7858d0532109c3ef87e1003e389c3a080b7056a1ebc049876f0ee2077c0c4803c8073006c01c80510f5a298a028c039005e015c11b801a807300e40288a63005e015c00d80cd16b5014601780570036016c01c802f00ae006c015800515262a9422083ef02a623348168a9d1212068c5544039805e006c01580050ce6066c54984410cbe0142017c02f007200fe01f8aba80ab0014762403f800a1bd400c4039805e006c015800502722aec00c82e90072108c22086730cbe001409c8a630652015201cc02f15762d1c3ba801a805f00e400d802b000a)))) (q (q (ReplayFast.packedGroup 6 0x7c025920709321acc2f480c900fa151c062809e80fb081404f401f80e6439400e85ef22ba17a44ab85fb078a01f40068039003d027e05581bc80a302a4028809f010a3c0a07bce131c22023470b40f18d8e0314060407b8f6601ea066cebb03a63d52065c0bd019e20f402785410a76032c32d86b301e2057406685c281eb1b8c061849281e702f4067865b0bd21acc24940f1809e05744a493c881df02cc06192a681db026c03e804b09321acc357859f0b8503ae05e80cf22ba155c0214087810e36ca074c07322e5024e049808d1b6502fe059920681133afc75c80891d6d01260248004815337046de80971b8501e60548143001e01e202ac0c7017202fa023c04700a9039e92b8054815b02b402a405980b2015203cc07900a9019e033805481cb4a0c02a407d80fa015203dc07b00a9014e029805480bb017402a405b80b60152031c06300a900ae015805481c715ac02a40e184ae015206fcc2d00a900de01b805481bb310c02a40db9fca015206cd23d00a9035e6b8805481ab2a6402a40d3a50a0152068d0c900a9033e34a8054819b188402a40c98c3e0152063c67b00a9031633e80548187166402a40c18d3e015205fc69d00a902f634b8054817719a402a40b98cce0152059c66500a902ae316805481371d6c02a40998c520152048c5a500a901de496805480770b6c02a4033806601da01cc09100722a8a009c119001a004c003c03b000d004e337842d105e004c64192af014500e601c8091155102066e588191ba5015600680808043008491e816f00a900ce1f48032812b3ffc70080932001024604d809d18d5011e91980470b4e166424140879b6e02346d8405f9d763afc0428da880af017c02b8099012e385a02fd0171c26027c81140579c1e021480d40519e120264782403190320ab200fc0b31ba100460e2817d022a4e8c4fe84930d5e00c400f8011001a017a008c03900221e8c71940118022071c04980510f3a3c3482b93f320950146829904927e63c2a00fc03113fa481c9d190e3022a007c043403193fa438c02b8dd509261bb40e2803100a24e8c34b882a80a3015c4fe92072746071401885a70b4a05e402f80910abe158402887891bb102464fe8dd30122373a02bc1c50062015c2d38178810f02ac71f401183aa004404380951daa438c76d40b79ea63d440448f58807b43cc40e4023804600f205acf531eaa023c6e5403380ee2b8401940b39ef2027c7b040b1816237346ea80891b9d02be8ec80ae816302c47b2808b1ee102c6049809f1ebd02be4ab83ce807f157401f40ad8c524a1a055ce2f0a56368a053c6c727ba06ea052c71127bd004626c8010813f136c008409d8afe004204dc58b0021026626a8010812f134c008409589be0042049c4cf002102462658010811f1324008408d898e0042045c4c3002102262608010810f138c008408589c20042017c365005d020e0f4815880ff17dc28340298dc600a2012c653004901e633491b500822522033c6970d2a47f202cc0bd03d64aec0de4057810a004201dcc430155008e6218004803715a4011801a807315f4008402f87da4fba00fc089002100762878067002100662458011805e499400e801115f23174307802f05ee194c5c78c150cee015c6788c41257630ba008c01109e200ba008c0111882007c017862d171e2a74350802f003216946304019805e166400c401198ba00bc87a926b003a00440a29232806b1e3c155804c80670f846004031807605a4019400d8f0e4bc400640198062001400c801c806300bc1a084590232199c3298c1508460f940da92430259007601a86670ca62ccc0188a61003a2c3c33e814d03e61a745a08ab702fa0f940f68817185a4a1402c401d806a199c92e801c8063496401a401d956e00d433392431696194c599801d00ae2d0200ec0350ca605f455b8667248649340ca807e801b00c4006801d000a40b401d40198232006200ec0790232006401c400d801a00c40e2801d00710206006800680ff06f40f280f51d5901f633285191fdd01ee2d286a3129901e6006802080ef1c3c5708ad880eb103469c406780ce1cc469e89ee809331ec0244073a4b20032036c3e907c2309a035c5a70019019e398806709aa12f471440679c4213248174009a50e12548b4800880c7192c779405f82d2308a02ec67d24ad016e329817e80af183c02b405981424af4041914c80af0f940b489f680ab194c92f937e80a7166433286c50eb501466eb8e6502363a42026c78f1b76074c7564049999231f40e38cde807f155c32d40298a02213a002c005005100f60028b048077001455c4039800a2d7201ac005169900ce0028b3880630014639402f800a317a016c3e907c22a2a015c667032d009600291aa8047159c2f3400d800a003200fc00521ee003200cc01104a2189c15e801104a24bcc00f8627071e01ac0f386f6802b15049034013800a0092008d2fb24be004c00a8ea90021005600c8011004600540734023800a0044553866f1a362e640118c35006a2f5c012d0150171008e0028aa700462f5c1098335004a40b49548c690e8202ec0604025800a008c5eb83f306be0d6a011c66f005d00660028c508023497c00892fb002700146104011811a004492a80050032008c008801316e640b4954903117ea1d045d180bb066a) (ReplayFast.packedGroup 5 0x126424a86b30a76010a008c00d017a033c004809901920044229853912b2004c00a853b00fd00562ad80f28027026407a4011801a026407a80ab0132003403580cf0022002406580151afa092400985eb000e032400d80211be614e401a807500a60012010c099019212648b482671039006e83c8e7126a6036c20a80751be64784534835700660252008c04500d10036006809905a5003600980990bd6001c055801b00c60034409880d00524854871917b006202d402580b3006603042a8864f236e0182006c0ab01320034022804f01ba004200dc0ab00e602640068045009e027a006c09901ba1252004c00d0826081404c80c90156006c36380088037104c20c841d079a202407240138132032405589570026107420c8c7b07920032009c0c901320bd4009800b250e03b2009c0c901320bd405984b924161aec35780d5027a15a2006c0990bd602ac67c8413083a0e64003803319f9001e04c80c9005e001c06b82f5016641f48b4920b001e0354682801a800f003403980590042004c04c800700a10036017800d00e601640108013015603240118099049e255401c803b208500e603980d9157e019401c4007814601cc02c8021002602ac011809901ae00944098057039207340038abf1b5e025c6db4007801a05f46418006805f01cc02c8013005e01c400e402f805e01c640980d6805f02642f5807300b2008400980ab0192008c017804f23de126440e80712576099a038c17d223210a46a840658016485403980e301aa03bc9ee909f0d51016604c80ab014100860558099004201cc05040218156016400980990192018c006802100e605f404180b3018203140de924b0856029c06880930aa1011e75b8eb9011636a2009c42f0026032405584712496113c0de4021819202ac71b82e30379004e03580ab013202840558023014601ac01a806500260084641804680cb02ac0118035004a05f201bcc7b01d500be0178037157e071c0e9808f1df900de01780f7157e07246e1808d1b7d007e064801e805f021c0428ed9011e3b6a00fc0ab003e024c017881701bd00be03280a5003e00bc90380bf018e0384038809a805f02ac00f807d005e473c6be8011006e02a202fc0c701cd004600293b70022017a01bc063016600dc2a886c7015902a600f91cf00e601f401780ab013f0374041409b809614f424c85910d66010a041c005007203346e84065803e01940318082812702b42a280f08107031c2b6402f8bd6020c1bc8433005d01fe32d895100fe2072042c0870126021476b406589ce457417a83ab01aa17a4032407d819201f400f80ab1be61254943809a80fb)) (q (ReplayFast.packedGroup 4 0x2400080ab000a00d4009801599fa073463e400d813202ac000803722b6007a004c0010156001404c80c90012485c4aa800d002a080c821804c801b0264064800112ae20341e78955242e02ac0028007017602f482180730f1e003455f40158012031c06080118002026406492170156001401a855701220dbc0334009800202ac002800901320044028803519be004e05e80cf0192155c01f806702ba4b1401e4011813202ac00980990002032405791d90022255c00a8eff012e3c0200ac099002a025c77d8f0f0752006461840159e1209ec77c401180123b92000c05f00d602ac00280090132004400080b1016e072404491a30082005c02d4001800e0324035812d015600140088813101a00042ef8f530392005475c401180d60044004809901563b94773808b014236ea008c01d00120264008801b0162204c00a401d803a02ac04c8009000a004400d80b11026011c0e98ddb0b96373200ec0990012004400d80b10c123d447a9808b0101006e0558099002701ac050401181560264064801100e6426c02e86c6802301cc00880990012007440980ab0026020c00ac0ab004a4c040be4013801201ec00e40118012007440980de801b01b404e802c8013002404c80c90156003406580110026030c00289fd0069004e05e80cf0d8e) (q (ReplayFast.packedGroup 3 0x244002855f0ac202640648957017a01ac000881705fe035c20684111c05000e04880c3000a000440b80990192000c00b84b901a63f2c06f4003813202f400280ab0192000407480c3019e000c003803f14fa12dc01580c90132033c05e80050006030c055800101d2001c01f85c30d821acc04888170ed6037a003c2090406081c0249043004d000e0488557018601ac007800b14fa12e432d86af0d724e84001876a800b01ac04c80011032016405888170492037a000c0dd017200340048001015600140038099019201dc00c80150022004a00cc00500d604b40c8818f00de02bc03c85611ce22c32009c077001a) (ReplayFast.packedGroup 0 0x5500be000440b80d30006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34440 : (runProg 6 (evenMask 217) (s34440,get4 s34440 0) p34440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h42 h63 h80 h103 h106 h124 h126 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3034 124),Z7637,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4518,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),Z5587,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2238,Z6818,Z2238,Z2238⟩⟩,⟨⟨Z146,Z3462,Z146,Z146⟩,⟨(R u20 Z1001 20),Z4822,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5978,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2421 109),Z7010,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3707,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1186,(R (R Z5046 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1860,(R (R Z6310 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u49 Z2587 49),Z7347,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4051 u14 14),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1330,Z5247,Z1330,Z1330⟩,⟨Z2044,Z6606,Z2044,Z2044⟩,⟨(R u103 Z2829 103),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3102 124),Z7705,(R u65 Z30 65)⟩,⟨Z750,Z4606,Z750,Z750⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5646 u63 63) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2275,Z6842,Z2275,Z2275⟩⟩,⟨⟨(R Z192 u84 84),Z3530,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1077 93),Z4872,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1787 u39 39),Z6050,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2486 u80 80) u128 128),Z7086,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z359,Z3759,Z359,Z359⟩,⟨Z1205,(R Z5097 u14 14),Z1205,Z1205⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6358,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2649 u60 60),(R (R Z7406 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z544,(R Z4130 u14 14),Z544,Z544⟩,⟨Z1358,Z5425,Z1358,Z1358⟩,⟨(R u103 Z2062 103),Z6724,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2853,Z7494,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,(R Z7753 u128 128),(R u65 Z63 65)⟩,⟨Z908,(R (R Z4719 u63 63) u127 127),Z908,Z908⟩,⟨(R u29 Z1555 29),(R (R Z5716 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2305 45),(R Z6873 u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3595,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1128,Z4928,Z1128,Z1128⟩,⟨Z1821,Z6126,Z1821,Z1821⟩,⟨(R u113 Z2515 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z391,Z3818,Z391,Z391⟩,⟨Z1221,(R Z5138 u14 14),Z1221,Z1221⟩,⟨Z1963,Z6434,Z1963,Z1963⟩,⟨Z2734,(R (R Z7425 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z563,Z4213,Z563,Z563⟩,⟨Z1401,Z5468,Z1401,Z1401⟩,⟨(R u109 Z2122 109),Z6771,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2882,Z7527,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3384,(R Z7811 u128 128),(R u1 Z101 1)⟩,⟨(R Z983 u84 84),(R Z4758 u14 14),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1629 u16 16),(R (R Z5785 u63 63) u127 127),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 Z2331 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z295,Z3645,Z295,Z295⟩,⟨Z1147,Z4991,Z1147,Z1147⟩,⟨Z1837,Z6238,Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3974,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,Z5208,Z1254,Z1254⟩,⟨(R u103 Z2010 103),Z6518,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u126 Z2775 126),(R (R Z7445 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4378,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u20 Z1421 20),(R (R Z5531 u63 63) u127 127),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2210,Z6793,Z2210,Z2210⟩,⟨(R u42 Z2956 42),Z7571,(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3081 124),Z7660,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4551 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),Z5603,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2242,Z6822,Z2242,Z2242⟩⟩,⟨⟨(R u20 Z161 20),Z3467,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1005 20),(R (R Z4837 u63 63) u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨Z2456,(R (R Z7068 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨Z340,Z3713,Z340,Z340⟩,⟨Z1192,(R Z5058 u14 14),Z1192,Z1192⟩,⟨Z1864,(R (R Z6319 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z7371,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z516,Z4083,Z516,Z516⟩,⟨Z1342,Z5262,Z1342,Z1342⟩,⟨Z2048,Z6638,Z2048,Z2048⟩,⟨Z2841,(R (R Z7475 u16 16) u80 80),Z2841,Z2841⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z3204 126),(R Z7731 u128 128),Z35⟩,⟨(R Z773 u80 80),(R (R Z4620 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1527 93),Z5657,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u124 Z2285 124),Z6850,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3536,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,(R (R Z4900 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u103 Z1796 103),Z6066,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2496 49),Z7120,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z366,Z3763,Z366,Z366⟩,⟨Z1209,(R Z5105 u14 14),Z1209,Z1209⟩,⟨Z1937,Z6378,Z1937,Z1937⟩,⟨(R u124 Z2665 124),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z548,(R Z4146 u14 14),Z548,Z548⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨(R u103 Z2066 103),(R (R Z6749 u16 16) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2858,Z7505,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,Z7771,(R u65 Z67 65)⟩,⟨(R Z930 u84 84),Z4737,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1567 29),Z5738,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2314 109),Z6903,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z281,Z3616,Z281,Z281⟩,⟨Z1134,Z4957,Z1134,Z1134⟩,⟨Z1825,(R (R Z6174 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u113 Z2519 113),Z7204,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3830,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1235,(R Z5148 u14 14),Z1235,Z1235⟩,⟨Z1969,Z6454,Z1969,Z1969⟩,⟨(R Z2758 u62 62),(R (R Z7429 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z568,Z4239,Z568,Z568⟩,⟨Z1407,Z5476,Z1407,Z1407⟩,⟨(R u42 Z2152 42),(R (R Z6781 u16 16) u80 80),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R Z2890 u128 128),Z7533,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3394,(R Z7822 u128 128),(R u65 Z115 65)⟩,⟨Z988,Z4773,Z988,Z988⟩,⟨Z1637,(R (R Z5810 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u109 Z2359 109),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z299,Z3652,Z299,Z299⟩,⟨Z1158,Z5002,Z1158,Z1158⟩,⟨Z1847,Z6254,Z1847,Z1847⟩,⟨(R u113 Z2554 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u42 Z475 42),Z4010,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u93 Z1287 93),Z5217,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2021 103),Z6538,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u126 Z2780 126),(R (R Z7451 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z595,Z4422,Z595,Z595⟩,⟨(R u20 Z1430 20),Z5537,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2219,Z6797,Z2219,Z2219⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7582,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3088 124),Z7667,(R u65 Z22 65)⟩,⟨(R Z719 u80 80),Z4568,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1486 93),Z5611,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2247,Z6830,Z2247,Z2247⟩⟩,⟨⟨Z178,Z3496,Z178,Z178⟩,⟨(R u20 Z1009 20),Z4855,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1751,Z6014,Z1751,Z1751⟩,⟨(R Z2460 u16 16),(R (R Z7077 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u103 Z344 103),Z3719,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1197,(R Z5064 u14 14),Z1197,Z1197⟩,⟨Z1868,(R (R Z6334 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u113 Z2613 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z522,Z4102,Z522,Z522⟩,⟨Z1348,Z5281,Z1348,Z1348⟩,⟨(R Z2052 u39 39),Z6666,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2845,(R (R Z7484 u16 16) u80 80),Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7740 u128 128),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4680,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2290 u106 106),Z6858,(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨(R u65 Z233 65),Z3568,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R Z4908 u14 14),Z1114,Z1114⟩,⟨Z1800,Z6086,Z1800,Z1800⟩,⟨(R u113 Z2507 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3793,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u20 Z1213 20),(R (R (R Z5114 u14 14) u63 63) u127 127),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1946,(R Z6398 u128 128),Z1946,Z1946⟩,⟨Z2681,(R (R Z7415 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z555,(R Z4155 u14 14),Z555,Z555⟩,⟨Z1383,Z5439,Z1383,Z1383⟩,⟨Z2071,Z6755,Z2071,Z2071⟩,⟨Z2866,Z7515,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,Z7797,(R u65 Z71 65)⟩,⟨Z934,Z4745,Z934,Z934⟩,⟨(R u93 Z1590 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2319 109),Z6918,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z286,Z3620,Z286,Z286⟩,⟨Z1138,Z4970,Z1138,Z1138⟩,⟨Z1829,Z6190,Z1829,Z1829⟩,⟨(R u49 Z2524 49),Z7213,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3855,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1242,(R (R (R Z5156 u14 14) u63 63) u127 127),Z1242,Z1242⟩,⟨Z1974,Z6478,Z1974,Z1974⟩,⟨Z2764,(R (R Z7434 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z575,Z4326,Z575,Z575⟩,⟨Z1411,Z5495,Z1411,Z1411⟩,⟨(R u42 Z2159 42),(R (R Z6785 u16 16) u80 80),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u113 Z2921 113),Z7550,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3422,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z993 20),Z4802,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5859 u63 63) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2382,Z6953,Z2382,Z2382⟩⟩,⟨⟨(R Z322 u39 39),Z3672,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1175,Z5008,Z1175,Z1175⟩,⟨Z1852,Z6270,Z1852,Z1852⟩,⟨(R u113 Z2558 113),Z7310,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z496,Z4030,Z496,Z496⟩,⟨Z1307,Z5229,Z1307,Z1307⟩,⟨(R u103 Z2026 103),Z6558,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2794,(R (R Z7455 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z605,Z4450,Z605,Z605⟩,⟨(R u124 Z1446 124),(R (R Z5550 u63 63) u127 127),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2225,Z6806,Z2225,Z2225⟩,⟨Z2999,(R Z7604 u128 128),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3098 124),Z7690,(R u65 Z26 65)⟩,⟨(R Z745 u16 16),(R (R Z4588 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u42 Z2257 42),(R Z6838 u128 128),(R u42 Z2257 42),(R u42 Z2257 42)⟩⟩,⟨⟨(R Z188 u84 84),Z3510,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u29 Z1044 29),Z4863,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1762 u106 106),Z6034,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2482 u128 128),Z7082,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z353,Z3733,Z353,Z353⟩,⟨Z1201,(R Z5090 u14 14),Z1201,Z1201⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6350,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2617 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z539,(R (R Z4119 u63 63) u127 127),Z539,Z539⟩,⟨Z1354,(R (R Z5306 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u103 Z2058 103),Z6714,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2849,(R (R (R Z7488 u16 16) u80 80) u128 128),Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,(R Z7747 u128 128),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4706 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5708,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2300 45),Z6865,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z251,Z3574,Z251,Z251⟩,⟨Z1119,(R Z4916 u14 14),Z1119,Z1119⟩,⟨Z1815,(R (R Z6110 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u113 Z2511 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z383,Z3799,Z383,Z383⟩,⟨Z1217,(R Z5122 u14 14),Z1217,Z1217⟩,⟨Z1950,Z6414,Z1950,Z1950⟩,⟨(R u113 Z2714 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z559,(R (R (R Z4186 u14 14) u63 63) u127 127),Z559,Z559⟩,⟨Z1394,Z5458,Z1394,Z1394⟩,⟨Z2082,Z6761,Z2082,Z2082⟩,⟨Z2872,Z7522,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3373,Z7803,(R u1 Z91 1)⟩,⟨Z979,(R Z4753 u14 14),Z979,Z979⟩,⟨Z1606,Z5774,Z1606,Z1606⟩,⟨(R u109 Z2326 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z290,Z3639,Z290,Z290⟩,⟨Z1143,Z4980,Z1143,Z1143⟩,⟨Z1833,Z6210,Z1833,Z1833⟩,⟨(R u49 Z2530 49),Z7259,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1250 u84 84),(R (R (R Z5164 u14 14) u63 63) u127 127),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u103 Z2006 103),Z6498,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u126 Z2771 126),(R (R Z7438 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z585,Z4348,Z585,Z585⟩,⟨(R u20 Z1415 20),(R (R Z5505 u63 63) u127 127),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2197,(R (R Z6789 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R Z7556 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3434,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z997 20),Z4809,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5962,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),Z6984,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z329,Z3679,Z329,Z329⟩,⟨Z1181,(R (R Z5020 u63 63) u127 127),Z1181,Z1181⟩,⟨Z1856,(R (R Z6298 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u49 Z2577 49),Z7324,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z506,(R (R Z4046 u63 63) u127 127),Z506,Z506⟩,⟨Z1323,Z5236,Z1323,Z1323⟩,⟨Z2030,Z6574,Z2030,Z2030⟩,⟨Z2817,(R (R Z7462 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R Z613 u80 80),Z4498,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 Z1455 124),Z5573,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2232,Z6810,Z2232,Z2232⟩,⟨(R Z3025 u63 63),Z7612,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3035 124),Z7645,(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4534,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1470 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2239,Z6819,Z2239,Z2239⟩⟩,⟨⟨(R u20 Z158 20),Z3463,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1002 20),(R (R Z4825 u63 63) u127 127),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5982,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7011,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z334,Z3708,Z334,Z334⟩,⟨Z1187,Z5047,Z1187,Z1187⟩,⟨Z1861,(R (R Z6311 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u49 Z2589 49),Z7354,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4052 u14 14),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1333,Z5248,Z1333,Z1333⟩,⟨Z2045,Z6622,Z2045,Z2045⟩,⟨(R u103 Z2832 103),(R (R Z7468 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u124 Z3103 124) u128 128),Z7706,(R u65 Z31 65)⟩,⟨Z767,Z4607,Z767,Z767⟩,⟨(R u29 Z1501 29),(R (R Z5649 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2276 124),(R Z6847 u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R Z193 u84 84),Z3531,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1082 93),(R (R Z4875 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z6054,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2487 u80 80) u128 128),Z7089,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z360,Z3760,Z360,Z360⟩,⟨(R u20 Z1206 20),(R Z5098 u14 14),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1924,Z6362,Z1924,Z1924⟩,⟨(R u124 Z2659 124),(R (R Z7407 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z545,(R Z4134 u14 14),Z545,Z545⟩,⟨Z1359,Z5426,Z1359,Z1359⟩,⟨(R u103 Z2063 103),Z6725,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2854,Z7495,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,(R Z7762 u128 128),(R u65 Z64 65)⟩,⟨Z926,(R (R Z4720 u63 63) u127 127),Z926,Z926⟩,⟨(R u29 Z1556 29),Z5720,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2306 45),Z6889,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z275,Z3613,Z275,Z275⟩,⟨Z1131,Z4931,Z1131,Z1131⟩,⟨Z1822,Z6130,Z1822,Z1822⟩,⟨(R u113 Z2516 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z392,Z3821,Z392,Z392⟩,⟨Z1229,(R Z5139 u14 14),Z1229,Z1229⟩,⟨Z1966,Z6442,Z1966,Z1966⟩,⟨Z2750,(R (R Z7426 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z564,Z4215,Z564,Z564⟩,⟨Z1403,Z5469,Z1403,Z1403⟩,⟨(R Z2133 u106 106),Z6773,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2885,Z7529,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3385,(R Z7814 u128 128),(R u1 Z102 1)⟩,⟨(R Z984 u84 84),(R (R (R Z4767 u14 14) u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1630 u16 16),Z5803,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z6940 u16 16) u80 80),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩⟩,⟨⟨Z296,Z3647,Z296,Z296⟩,⟨Z1148,Z4992,Z1148,Z1148⟩,⟨Z1838,Z6242,Z1838,Z1838⟩,⟨(R u113 Z2551 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3978 u14 14),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1255 29),Z5210,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2011 103),Z6526,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2776,(R (R Z7446 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R Z591 u16 16),Z4386,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u20 Z1424 20),Z5532,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2211,Z6794,Z2211,Z2211⟩,⟨(R (R Z2968 u60 60) u62 62),Z7572,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3082 124),Z7661,(R u65 Z19 65)⟩,⟨Z714,(R (R Z4552 u63 63) u127 127),Z714,Z714⟩,⟨(R u29 Z1483 29),Z5604,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u42 Z2243 42),Z6823,(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩,⟨⟨Z163,Z3488,Z163,Z163⟩,⟨(R u20 Z1006 20),Z4838,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u42 Z1723 42),Z5998,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2457 u16 16),(R (R Z7069 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u103 Z341 103),Z3715,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1193,(R Z5059 u14 14),Z1193,Z1193⟩,⟨Z1865,(R (R Z6322 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2604 113),Z7372,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z517,Z4087,Z517,Z517⟩,⟨Z1343,(R (R Z5267 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2049,Z6642,Z2049,Z2049⟩,⟨Z2842,(R (R Z7477 u16 16) u80 80),Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7733,(R u1 Z36 1)⟩,⟨(R Z774 u80 80),Z4676,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2286,(R Z6855 u128 128),Z2286,Z2286⟩⟩,⟨⟨(R u65 Z226 65),Z3542,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,(R Z4904 u14 14),Z1107,Z1107⟩,⟨(R u103 Z1797 103),Z6070,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2498 49),(R Z7127 u128 128),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z369,Z3764,Z369,Z369⟩,⟨Z1210,(R Z5106 u14 14),Z1210,Z1210⟩,⟨Z1940,Z6386,Z1940,Z1940⟩,⟨(R u124 Z2668 124),(R (R Z7411 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z550,(R Z4150 u14 14),Z550,Z550⟩,⟨Z1380,Z5433,Z1380,Z1380⟩,⟨Z2068,Z6750,Z2068,Z2068⟩,⟨Z2859,Z7506,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,(R Z7775 u128 128),(R u65 Z68 65)⟩,⟨(R Z931 u84 84),Z4740,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1580 93),Z5739,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2315 109),Z6909,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z282,Z3617,Z282,Z282⟩,⟨Z1135,Z4962,Z1135,Z1135⟩,⟨Z1826,Z6178,Z1826,Z1826⟩,⟨(R u113 Z2521 113),Z7208,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3842,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1236,(R Z5151 u14 14),Z1236,Z1236⟩,⟨Z1971,Z6458,Z1971,Z1971⟩,⟨(R Z2760 u62 62),(R (R Z7430 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z569,(R (R Z4250 u63 63) u127 127),Z569,Z569⟩,⟨Z1408,Z5477,Z1408,Z1408⟩,⟨(R u42 Z2156 42),(R (R Z6782 u16 16) u80 80),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z2891 u128 128),(R Z7538 u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,(R Z7826 u128 128),(R u65 Z116 65)⟩,⟨(R u20 Z990 20),Z4775,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1643,(R (R Z5813 u63 63) u127 127),Z1643,Z1643⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6948,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z300,Z3654,Z300,Z300⟩,⟨Z1167,Z5003,Z1167,Z1167⟩,⟨Z1848,Z6258,Z1848,Z1848⟩,⟨(R u113 Z2555 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z486,Z4012,Z486,Z486⟩,⟨(R u93 Z1292 93),Z5218,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2022 103),Z6542,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2783,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z599,Z4424,Z599,Z599⟩,⟨Z1442,Z5538,Z1442,Z1442⟩,⟨Z2220,Z6799,Z2220,Z2220⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7587 u128 128),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3092 124),Z7668,(R u65 Z23 65)⟩,⟨(R Z720 u80 80),Z4570,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1487 93),Z5612,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2249,Z6831,Z2249,Z2249⟩⟩,⟨⟨Z180,Z3500,Z180,Z180⟩,⟨(R u20 Z1012 20),(R (R Z4858 u63 63) u127 127),(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨(R Z1759 u106 106),Z6018,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2461 u16 16),(R (R Z7078 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u103 Z345 103),Z3722,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1198,(R (R (R Z5072 u14 14) u63 63) u127 127),Z1198,Z1198⟩,⟨Z1869,(R (R Z6338 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2614 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z531,Z4104,Z531,Z531⟩,⟨Z1349,(R (R Z5284 u63 63) u127 127),Z1349,Z1349⟩,⟨(R Z2053 u39 39),Z6694,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2846,(R (R (R Z7485 u16 16) u80 80) u128 128),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 (R Z3209 u125 125) 126),Z7741,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4691 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2297 45),(R Z6862 u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z244,Z3569,Z244,Z244⟩,⟨Z1116,(R Z4909 u14 14),Z1116,Z1116⟩,⟨(R u103 Z1808 103),Z6094,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2508 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3794,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u20 Z1214 20),(R Z5117 u14 14),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1947,Z6402,Z1947,Z1947⟩,⟨(R u49 Z2682 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z556,(R Z4167 u14 14),Z556,Z556⟩,⟨Z1388,(R (R Z5442 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2072,Z6756,Z2072,Z2072⟩,⟨Z2867,Z7516,Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z88,Z3353,Z7798,Z88⟩,⟨Z936,Z4747,Z936,Z936⟩,⟨(R u93 Z1591 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2321 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z287,Z3632,Z287,Z287⟩,⟨Z1139,Z4973,Z1139,Z1139⟩,⟨Z1830,Z6194,Z1830,Z1830⟩,⟨(R u49 Z2525 49),Z7240,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3856,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1243,(R Z5159 u14 14),Z1243,Z1243⟩,⟨Z1975,Z6482,Z1975,Z1975⟩,⟨(R u126 Z2768 126),(R (R Z7435 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z579,Z4332,Z579,Z579⟩,⟨Z1412,(R (R Z5498 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u42 Z2160 42),(R (R Z6786 u16 16) u80 80),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u113 Z2927 113),(R Z7551 u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3427,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z994 20),Z4803,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5865 u63 63) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2383 45),Z6957,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3674,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1177,(R (R Z5011 u63 63) u127 127),Z1177,Z1177⟩,⟨Z1853,Z6278,Z1853,Z1853⟩,⟨Z2574,Z7314,Z2574,Z2574⟩⟩,⟨⟨Z497,Z4031,Z497,Z497⟩,⟨Z1317,Z5230,Z1317,Z1317⟩,⟨(R u103 Z2027 103),Z6562,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2810 u39 39),(R (R Z7459 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z606,(R (R Z4466 u63 63) u127 127),Z606,Z606⟩,⟨(R u124 Z1449 124),Z5553,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2229,Z6807,Z2229,Z2229⟩,⟨(R (R Z3020 u60 60) u63 63),Z7605,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u124 Z3099 124) u128 128),Z7691,(R u65 Z27 65)⟩,⟨(R Z746 u16 16),Z4599,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1493 93),Z5639,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2260,Z6839,Z2260,Z2260⟩⟩,⟨⟨Z189,Z3512,Z189,Z189⟩,⟨(R u29 Z1050 29),Z4864,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1763 u106 106),Z6038,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2483 u80 80),Z7083,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z354,Z3737,Z354,Z354⟩,⟨(R u20 Z1202 20),(R Z5091 u14 14),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z1905 109),Z6351,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,(R (R Z7403 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z541,(R (R Z4120 u63 63) u127 127),Z541,Z541⟩,⟨Z1355,(R (R Z5309 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u103 Z2059 103),(R (R Z6716 u16 16) u80 80),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2850,Z7489,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3319,Z7748,(R u1 Z44 1)⟩,⟨Z883,(R (R Z4707 u63 63) u127 127),Z883,Z883⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5711,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2302 45),Z6866,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z263,Z3575,Z263,Z263⟩,⟨Z1121,(R (R (R Z4920 u14 14) u63 63) u127 127),Z1121,Z1121⟩,⟨Z1818,Z6114,Z1818,Z1818⟩,⟨(R u113 Z2512 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z385,Z3811,Z385,Z385⟩,⟨(R u20 Z1218 20),(R Z5123 u14 14),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1951,Z6418,Z1951,Z1951⟩,⟨(R u113 Z2719 113),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z560,(R (R (R Z4187 u14 14) u63 63) u127 127),Z560,Z560⟩,⟨Z1395,Z5459,Z1395,Z1395⟩,⟨Z2083,(R (R Z6764 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2873,Z7524,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,Z7804,(R u1 Z92 1)⟩,⟨Z980,(R Z4754 u14 14),Z980,Z980⟩,⟨Z1624,Z5775,Z1624,Z1624⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6936 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z291,Z3641,Z291,Z291⟩,⟨Z1144,Z4985,Z1144,Z1144⟩,⟨Z1834,Z6218,Z1834,Z1834⟩,⟨(R u49 Z2531 49),Z7266,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1251,(R (R (R Z5182 u14 14) u63 63) u127 127),Z1251,Z1251⟩,⟨(R u103 Z2007 103),Z6502,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2772,(R (R Z7442 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R Z586 u16 16),Z4356,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1416,Z5515,Z1416,Z1416⟩,⟨Z2198,(R (R Z6790 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u113 Z2939 113),Z7558,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3437,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z998 20),(R (R Z4812 u63 63) u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5966,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6992,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3689,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1182,Z5023,Z1182,Z1182⟩,⟨Z1857,(R (R Z6302 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u49 Z2578 49),Z7326,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4047 u63 63) u127 127),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1327,Z5237,Z1327,Z1327⟩,⟨Z2041,Z6578,Z2041,Z2041⟩,⟨(R u103 Z2819 103),(R (R Z7463 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4510 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1458 124),(R (R Z5576 u63 63) u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2235,Z6811,Z2235,Z2235⟩,⟨(R u124 Z3028 124),(R Z7617 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3051 u127 127),(R Z7651 u128 128),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4536,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),Z5599,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2240,Z6820,Z2240,Z2240⟩⟩,⟨⟨Z159,Z3464,Z159,Z159⟩,⟨(R u20 Z1003 20),Z4828,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5986,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,(R Z7015 u128 128),Z2435,Z2435⟩⟩,⟨⟨(R u103 Z335 103),Z3710,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1190,(R (R Z5050 u63 63) u127 127),Z1190,Z1190⟩,⟨Z1862,(R (R Z6314 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z7356,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,⟨Z1335,(R (R Z5257 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2046,(R Z6626 u128 128),Z2046,Z2046⟩,⟨(R Z2835 u127 127),(R (R Z7472 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u124 Z3104 124) u128 128),(R Z7717 u128 128),(R u65 Z32 65)⟩,⟨(R Z771 u80 80),Z4608,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),Z5653,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2277,Z6848,Z2277,Z2277⟩⟩,⟨⟨Z194,Z3533,Z194,Z194⟩,⟨(R u93 Z1083 93),(R (R Z4893 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨(R u49 Z2490 49),Z7107,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z363,Z3761,Z363,Z363⟩,⟨(R u20 Z1207 20),(R (R (R Z5101 u14 14) u63 63) u127 127),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1925,Z6366,Z1925,Z1925⟩,⟨Z2660,(R (R Z7408 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z546,(R Z4138 u14 14),Z546,Z546⟩,⟨Z1360,Z5427,Z1360,Z1360⟩,⟨(R u103 Z2064 103),Z6736,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2856,(R Z7500 u128 128),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,Z7769,(R u65 Z65 65)⟩,⟨Z927,(R Z4733 u14 14),Z927,Z927⟩,⟨(R u29 Z1564 29),Z5721,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2312 45),Z6893,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z276,Z3614,Z276,Z276⟩,⟨Z1132,Z4933,Z1132,Z1132⟩,⟨Z1823,Z6146,Z1823,Z1823⟩,⟨(R u113 Z2517 113),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z395,Z3823,Z395,Z395⟩,⟨Z1230,(R Z5143 u14 14),Z1230,Z1230⟩,⟨Z1967,(R Z6446 u128 128),Z1967,Z1967⟩,⟨(R Z2756 u62 62),(R (R Z7427 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z565,Z4219,Z565,Z565⟩,⟨Z1404,(R (R Z5472 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u42 Z2150 42),(R (R Z6779 u16 16) u80 80),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R Z2887 u128 128),(R Z7530 u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3392,Z7818,(R u1 Z103 1)⟩,⟨(R Z985 u84 84),Z4769,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1631 u16 16),(R (R Z5806 u63 63) u127 127),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u109 Z2357 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z297,Z3649,Z297,Z297⟩,⟨Z1154,Z4996,Z1154,Z1154⟩,⟨Z1840,Z6246,Z1840,Z1840⟩,⟨(R u113 Z2552 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z455,Z3990,Z455,Z455⟩,⟨(R u93 Z1281 93),Z5211,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2013 103),(R Z6530 u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u126 Z2777 126),(R (R Z7447 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z593,(R (R Z4418 u63 63) u127 127),Z593,Z593⟩,⟨Z1425,Z5533,Z1425,Z1425⟩,⟨Z2212,Z6795,Z2212,Z2212⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7577 u128 128),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3086 124),Z7662,(R u65 Z20 65)⟩,⟨Z715,Z4556,Z715,Z715⟩,⟨(R u93 Z1484 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u42 Z2244 42),(R Z6828 u128 128),(R u42 Z2244 42),(R u42 Z2244 42)⟩⟩,⟨⟨Z172,Z3489,Z172,Z172⟩,⟨(R u20 Z1007 20),Z4845,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1735,Z6002,Z1735,Z1735⟩,⟨(R Z2458 u16 16),(R (R Z7070 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u103 Z342 103),Z3716,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1195,(R Z5061 u14 14),Z1195,Z1195⟩,⟨Z1866,(R (R Z6326 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z7376 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z518,Z4088,Z518,Z518⟩,⟨Z1344,Z5271,Z1344,Z1344⟩,⟨Z2050,(R Z6651 u128 128),Z2050,Z2050⟩,⟨Z2843,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7734,(R u1 Z37 1)⟩,⟨Z776,Z4678,Z776,Z776⟩,⟨(R u93 Z1529 93),Z5666,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u124 Z2287 124),Z6856,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3564,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,(R Z4906 u14 14),Z1108,Z1108⟩,⟨(R u103 Z1798 103),Z6074,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2505 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z372,Z3767,Z372,Z372⟩,⟨Z1211,(R Z5110 u14 14),Z1211,Z1211⟩,⟨Z1943,Z6390,Z1943,Z1943⟩,⟨(R u124 Z2671 124),(R (R Z7412 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z551,(R Z4152 u14 14),Z551,Z551⟩,⟨Z1381,Z5434,Z1381,Z1381⟩,⟨Z2069,Z6753,Z2069,Z2069⟩,⟨Z2860,(R Z7511 u128 128),Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,(R Z7781 u128 128),(R u65 Z69 65)⟩,⟨(R Z932 u84 84),Z4741,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2317 109),Z6910,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z284,Z3618,Z284,Z284⟩,⟨Z1136,(R (R Z4965 u63 63) u127 127),Z1136,Z1136⟩,⟨Z1827,Z6182,Z1827,Z1827⟩,⟨Z2522,Z7210,Z2522,Z2522⟩⟩,⟨⟨Z402,Z3852,Z402,Z402⟩,⟨Z1237,(R Z5152 u14 14),Z1237,Z1237⟩,⟨Z1972,Z6466,Z1972,Z1972⟩,⟨(R u126 Z2762 126),(R (R Z7432 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z573,(R (R Z4251 u63 63) u127 127),Z573,Z573⟩,⟨Z1409,(R (R Z5480 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u42 Z2157 42),(R (R Z6783 u16 16) u80 80),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R Z2892 u128 128),Z7546,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3397,(R Z7831 u128 128),(R u65 Z117 65)⟩,⟨(R u20 Z991 20),(R (R Z4783 u63 63) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1653 u80 80),Z5853,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2364 109),Z6949,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z306,Z3656,Z306,Z306⟩,⟨Z1170,Z5006,Z1170,Z1170⟩,⟨Z1850,Z6262,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z488,Z4016,Z488,Z488⟩,⟨(R u93 Z1293 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2024 103),Z6546,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2787,(R (R Z7453 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z600,Z4426,Z600,Z600⟩,⟨(R u124 Z1443 124),(R (R Z5541 u63 63) u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2223,Z6800,Z2223,Z2223⟩,⟨(R u124 Z2987 124),Z7590,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3093 124),(R Z7672 u128 128),(R u65 Z24 65)⟩,⟨(R Z721 u80 80),Z4576,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u42 Z2253 42),Z6832,(R u42 Z2253 42),(R u42 Z2253 42)⟩⟩,⟨⟨Z182,Z3501,Z182,Z182⟩,⟨(R u20 Z1015 20),Z4859,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R Z1760 u106 106),Z6022,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2466,(R (R Z7080 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u103 Z346 103),Z3724,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1199,(R Z5088 u14 14),Z1199,Z1199⟩,⟨Z1870,(R (R Z6342 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2615 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z536,Z4107,Z536,Z536⟩,⟨Z1350,Z5299,Z1350,Z1350⟩,⟨(R Z2055 u39 39),(R Z6710 u128 128),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2847,(R (R Z7486 u16 16) u80 80),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3284,Z7742,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4692 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5701 u63 63) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2298 45),Z6863,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z247,Z3570,Z247,Z247⟩,⟨Z1117,(R Z4910 u14 14),Z1117,Z1117⟩,⟨(R u103 Z1809 103),(R Z6098 u128 128),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2509 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z380,Z3795,Z380,Z380⟩,⟨Z1215,(R Z5118 u14 14),Z1215,Z1215⟩,⟨Z1948,Z6406,Z1948,Z1948⟩,⟨(R u113 Z2708 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z557,(R Z4175 u14 14),Z557,Z557⟩,⟨Z1389,(R (R Z5453 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2075,Z6757,Z2075,Z2075⟩,⟨Z2869,Z7519,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,Z7799,(R u1 Z89 1)⟩,⟨(R u20 Z941 20),(R (R Z4750 u63 63) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1593 93),Z5757,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2322 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z288,Z3633,Z288,Z288⟩,⟨Z1140,Z4975,Z1140,Z1140⟩,⟨Z1831,Z6198,Z1831,Z1831⟩,⟨(R u49 Z2526 49),Z7249,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨Z1247,(R Z5160 u14 14),Z1247,Z1247⟩,⟨Z1976,Z6486,Z1976,Z1976⟩,⟨(R u126 Z2769 126),(R (R Z7436 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z580,Z4334,Z580,Z580⟩,⟨Z1413,Z5499,Z1413,Z1413⟩,⟨(R u42 Z2162 42),(R (R Z6787 u16 16) u80 80),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u113 Z2928 113),Z7553,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z995 20),Z4804,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5954,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2386 45),Z6974,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z325 u39 39),Z3675,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1179,Z5015,Z1179,Z1179⟩,⟨Z1854,Z6286,Z1854,Z1854⟩,⟨Z2575,Z7316,Z2575,Z2575⟩⟩,⟨⟨Z499,Z4032,Z499,Z499⟩,⟨Z1321,(R (R Z5234 u63 63) u127 127),Z1321,Z1321⟩,⟨(R u103 Z2028 103),(R Z6566 u128 128),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R (R Z7460 u16 16) u80 80) u128 128),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z611,(R (R Z4468 u63 63) u127 127),Z611,Z611⟩,⟨Z1451,Z5554,Z1451,Z1451⟩,⟨Z2230,Z6808,Z2230,Z2230⟩,⟨(R (R Z3022 u60 60) u63 63),Z7606,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u124 Z3100 124) u128 128),(R Z7696 u128 128),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),Z4600,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2267 u60 60),Z6840,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R Z190 u84 84),Z3527,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1070 93),(R (R Z4867 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R (R Z6042 u16 16) u80 80),Z1765,Z1765⟩,⟨(R (R Z2484 u80 80) u128 128),Z7084,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z356,Z3756,Z356,Z356⟩,⟨Z1203,(R Z5093 u14 14),Z1203,Z1203⟩,⟨(R u109 Z1906 109),Z6354,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,(R (R Z7404 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z542,(R Z4123 u14 14),Z542,Z542⟩,⟨Z1356,Z5420,Z1356,Z1356⟩,⟨(R u103 Z2060 103),Z6719,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2851,Z7490,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3320,Z7749,(R u1 Z45 1)⟩,⟨(R u20 Z894 20),(R (R Z4708 u63 63) u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1553,Z5712,Z1553,Z1553⟩,⟨(R u45 Z2303 45),(R Z6868 u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3589,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1122,Z4924,Z1122,Z1122⟩,⟨Z1819,Z6118,Z1819,Z1819⟩,⟨(R u113 Z2513 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z386,Z3816,Z386,Z386⟩,⟨(R u20 Z1219 20),(R (R (R Z5126 u14 14) u63 63) u127 127),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1957,Z6422,Z1957,Z1957⟩,⟨(R u113 Z2720 113),(R (R Z7423 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z561,(R (R (R Z4188 u14 14) u63 63) u127 127),Z561,Z561⟩,⟨Z1396,Z5460,Z1396,Z1396⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6769,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2878,Z7525,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3378,(R Z7807 u128 128),(R u1 Z99 1)⟩,⟨Z981,(R Z4755 u14 14),Z981,Z981⟩,⟨(R Z1627 u16 16),(R (R Z5778 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2329,(R (R Z6937 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z293,Z3642,Z293,Z293⟩,⟨Z1145,Z4987,Z1145,Z1145⟩,⟨Z1835,Z6222,Z1835,Z1835⟩,⟨(R u49 Z2532 49),(R Z7271 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1252 u84 84),(R (R (R Z5186 u14 14) u63 63) u127 127),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 Z2008 103),Z6506,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2773,(R (R (R Z7443 u16 16) u80 80) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4366 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u20 Z1418 20),Z5516,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2199,(R (R Z6791 u16 16) u80 80),Z2199,Z2199⟩,⟨(R Z2942 u125 125),Z7567,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨Z139,Z3439,Z139,Z139⟩,⟨(R u20 Z999 20),Z4815,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),Z6994,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z331,Z3690,Z331,Z331⟩,⟨Z1183,Z5025,Z1183,Z1183⟩,⟨Z1858,(R (R Z6306 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z7344,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4048 u63 63) u127 127),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1328,Z5241,Z1328,Z1328⟩,⟨Z2042,Z6586,Z2042,Z2042⟩,⟨Z2820,(R (R Z7465 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4512 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1460 u84 84),(R (R Z5580 u63 63) u127 127),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2236,Z6812,Z2236,Z2236⟩,⟨(R u124 Z3029 124),(R Z7622 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3080 124),(R Z7659 u128 128),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4550 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1476 29),Z5602,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2241,Z6821,Z2241,Z2241⟩⟩,⟨⟨(R u20 Z160 20),Z3465,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1004 20),Z4834,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5990,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2452,Z7016,Z2452,Z2452⟩⟩,⟨⟨(R u103 Z336 103),Z3712,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1191,(R (R Z5053 u63 63) u127 127),Z1191,Z1191⟩,⟨Z1863,(R (R Z6318 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z7362,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z513,Z4078,Z513,Z513⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨Z2047,Z6630,Z2047,Z2047⟩,⟨Z2840,(R (R (R Z7473 u16 16) u80 80) u128 128),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z3202 126),(R Z7722 u128 128),(R u65 Z34 65)⟩,⟨(R Z772 u80 80),(R (R Z4619 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),Z5654,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u124 Z2278 124),Z6849,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3534,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,(R (R Z4897 u63 63) u127 127),Z1091,Z1091⟩,⟨(R Z1791 u39 39),Z6062,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2491 49),Z7110,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z365,Z3762,Z365,Z365⟩,⟨(R u20 Z1208 20),(R Z5104 u14 14),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1936,Z6374,Z1936,Z1936⟩,⟨(R u124 Z2662 124),(R (R Z7409 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z547,(R Z4144 u14 14),Z547,Z547⟩,⟨Z1368,(R (R Z5430 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u103 Z2065 103),Z6740,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2857,Z7501,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3333,Z7770,(R u65 Z66 65)⟩,⟨Z929,Z4736,Z929,Z929⟩,⟨(R u29 Z1565 29),(R (R Z5724 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2313 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z277,Z3615,Z277,Z277⟩,⟨Z1133,(R (R Z4936 u63 63) u127 127),Z1133,Z1133⟩,⟨Z1824,Z6154,Z1824,Z1824⟩,⟨(R u113 Z2518 113),Z7203,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z398,Z3829,Z398,Z398⟩,⟨Z1231,(R (R (R Z5147 u14 14) u63 63) u127 127),Z1231,Z1231⟩,⟨Z1968,Z6450,Z1968,Z1968⟩,⟨Z2757,(R (R Z7428 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z567,Z4238,Z567,Z567⟩,⟨Z1406,Z5475,Z1406,Z1406⟩,⟨(R u42 Z2151 42),(R (R Z6780 u16 16) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z2888 u128 128),Z7532,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3393,Z7819,(R u1 Z104 1)⟩,⟨(R Z986 u84 84),Z4770,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1632 u16 16),Z5807,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6944 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z298,Z3651,Z298,Z298⟩,⟨Z1155,(R (R Z5001 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1846,Z6250,Z1846,Z1846⟩,⟨(R u113 Z2553 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z459,Z4006,Z459,Z459⟩,⟨(R u93 Z1286 93),Z5213,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2016 103),Z6534,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u126 Z2778 126),(R (R Z7450 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z594,(R (R Z4420 u63 63) u127 127),Z594,Z594⟩,⟨(R u20 Z1427 20),Z5536,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2217,Z6796,Z2217,Z2217⟩,⟨(R u124 Z2976 124),Z7580,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3087 124),(R Z7666 u128 128),(R u65 Z21 65)⟩,⟨(R Z718 u80 80),Z4567,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1485 93),Z5608,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u42 Z2246 42),Z6829,(R u42 Z2246 42),(R u42 Z2246 42)⟩⟩,⟨⟨Z176,Z3495,Z176,Z176⟩,⟨(R u20 Z1008 20),(R (R Z4848 u63 63) u127 127),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,⟨(R Z2459 u16 16),(R (R Z7076 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z343,Z3718,Z343,Z343⟩,⟨Z1196,(R Z5063 u14 14),Z1196,Z1196⟩,⟨Z1867,(R (R Z6330 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2612 113),Z7386,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,⟨Z1347,(R (R Z5276 u63 63) u127 127),Z1347,Z1347⟩,⟨(R Z2051 u39 39),Z6658,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2844,(R (R Z7481 u16 16) u80 80),Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7735,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4679,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5671 u63 63) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u124 Z2288 124),Z6857,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3566,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,(R Z4907 u14 14),Z1111,Z1111⟩,⟨Z1799,Z6078,Z1799,Z1799⟩,⟨(R u113 Z2506 113),Z7180,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3773,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u20 Z1212 20),(R Z5111 u14 14),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1945,Z6394,Z1945,Z1945⟩,⟨(R Z2677 u84 84),(R (R Z7413 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z554,(R Z4154 u14 14),Z554,Z554⟩,⟨Z1382,Z5438,Z1382,Z1382⟩,⟨Z2070,Z6754,Z2070,Z2070⟩,⟨Z2864,Z7512,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R Z7795 u128 128),(R u65 Z70 65)⟩,⟨(R Z933 u84 84),Z4742,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1582 93),Z5743,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2318 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z285,Z3619,Z285,Z285⟩,⟨Z1137,Z4968,Z1137,Z1137⟩,⟨Z1828,Z6186,Z1828,Z1828⟩,⟨(R u49 Z2523 49),Z7212,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3854,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1241,(R Z5153 u14 14),Z1241,Z1241⟩,⟨Z1973,Z6470,Z1973,Z1973⟩,⟨Z2763,(R (R (R Z7433 u16 16) u80 80) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z574,(R (R Z4252 u63 63) u127 127),Z574,Z574⟩,⟨Z1410,Z5494,Z1410,Z1410⟩,⟨(R u42 Z2158 42),(R (R Z6784 u16 16) u80 80),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u49 Z2895 49),Z7547,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3399,(R Z7847 u128 128),(R u65 Z118 65)⟩,⟨(R u20 Z992 20),Z4799,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1654 u128 128),(R (R Z5856 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6952,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z308,Z3660,Z308,Z308⟩,⟨Z1172,Z5007,Z1172,Z1172⟩,⟨Z1851,Z6266,Z1851,Z1851⟩,⟨(R u113 Z2557 113),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z491,Z4028,Z491,Z491⟩,⟨Z1304,Z5224,Z1304,Z1304⟩,⟨(R u103 Z2025 103),Z6554,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2791,(R (R Z7454 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z601,Z4448,Z601,Z601⟩,⟨Z1445,Z5545,Z1445,Z1445⟩,⟨Z2224,(R Z6805 u128 128),Z2224,Z2224⟩,⟨(R u126 Z2990 126),(R Z7596 u128 128),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3094 124),Z7689,(R u65 Z25 65)⟩,⟨Z722,(R (R Z4587 u63 63) u127 127),Z722,Z722⟩,⟨(R u93 Z1490 93),Z5621,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u42 Z2255 42),Z6833,(R u42 Z2255 42),(R u42 Z2255 42)⟩⟩,⟨⟨Z185,Z3506,Z185,Z185⟩,⟨Z1042,Z4862,Z1042,Z1042⟩,⟨Z1761,(R Z6026 u128 128),Z1761,Z1761⟩,⟨Z2472,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2472,Z2472⟩⟩,⟨⟨Z347,Z3729,Z347,Z347⟩,⟨Z1200,(R Z5089 u14 14),Z1200,Z1200⟩,⟨Z1871,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z538,Z4108,Z538,Z538⟩,⟨Z1353,(R (R Z5302 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u103 Z2057 103),Z6713,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2848,(R (R (R Z7487 u16 16) u80 80) u128 128),Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z3287 u60 60) u62 62) u63 63),Z7743,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4705 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2299 45),Z6864,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z250,Z3572,Z250,Z250⟩,⟨Z1118,(R Z4911 u14 14),Z1118,Z1118⟩,⟨(R u103 Z1810 103),Z6106,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2510 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z382,Z3797,Z382,Z382⟩,⟨Z1216,(R Z5121 u14 14),Z1216,Z1216⟩,⟨Z1949,Z6410,Z1949,Z1949⟩,⟨(R u113 Z2713 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z558,(R Z4176 u14 14),Z558,Z558⟩,⟨Z1391,Z5455,Z1391,Z1391⟩,⟨Z2076,Z6758,Z2076,Z2076⟩,⟨Z2870,(R Z7521 u128 128),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3372,(R Z7802 u128 128),(R u1 Z90 1)⟩,⟨Z962,(R Z4751 u14 14),Z962,Z962⟩,⟨(R Z1604 u127 127),(R (R Z5760 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2324 109),(R (R Z6934 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z289,Z3635,Z289,Z289⟩,⟨Z1142,(R (R Z4978 u63 63) u127 127),Z1142,Z1142⟩,⟨Z1832,Z6206,Z1832,Z1832⟩,⟨(R u49 Z2528 49),Z7257,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1248 u84 84),(R Z5161 u14 14),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2004 103),Z6494,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2770,(R (R Z7437 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z581,Z4336,Z581,Z581⟩,⟨Z1414,(R (R Z5502 u63 63) u127 127),Z1414,Z1414⟩,⟨Z2189,(R (R Z6788 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z7555,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3433,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z996 20),Z4807,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5958,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2395 45),Z6975,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z328,Z3677,Z328,Z328⟩,⟨Z1180,Z5017,Z1180,Z1180⟩,⟨Z1855,(R (R Z6294 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u49 Z2576 49),Z7321,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z502,Z4036,Z502,Z502⟩,⟨Z1322,Z5235,Z1322,Z1322⟩,⟨(R u103 Z2029 103),Z6570,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2816 103),(R (R Z7461 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z612 u80 80),Z4470,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1452 124),(R (R Z5558 u63 63) u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2231,Z6809,Z2231,Z2231⟩,⟨(R (R Z3024 u60 60) u63 63),Z7607,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R u124 Z3101 124) u128 128),(R Z7704 u128 128),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z4603,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1496 93),Z5643,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2274 124),Z6841,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R Z191 u84 84),Z3528,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1076 93),Z4870,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1786 u39 39),Z6046,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7085,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z357,Z3758,Z357,Z357⟩,⟨Z1204,(R Z5096 u14 14),Z1204,Z1204⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6355,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u20 Z2647 20),(R (R Z7405 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z543,(R Z4124 u14 14),Z543,Z543⟩,⟨Z1357,Z5421,Z1357,Z1357⟩,⟨(R u103 Z2061 103),Z6723,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2852,Z7491,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3321,Z7751,(R u65 Z62 65)⟩,⟨(R u20 Z896 20),(R (R Z4718 u63 63) u127 127),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u29 Z1554 29),Z5713,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2304 45),Z6869,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z270,Z3591,Z270,Z270⟩,⟨Z1125,Z4927,Z1125,Z1125⟩,⟨Z1820,Z6122,Z1820,Z1820⟩,⟨(R u113 Z2514 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z389,Z3817,Z389,Z389⟩,⟨(R u20 Z1220 20),(R (R (R Z5137 u14 14) u63 63) u127 127),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1962,Z6426,Z1962,Z1962⟩,⟨(R Z2731 u125 125),(R (R Z7424 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z562,Z4204,Z562,Z562⟩,⟨Z1400,(R (R Z5463 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u109 Z2121 109),Z6770,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2879,Z7526,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3382,Z7808,(R u1 Z100 1)⟩,⟨Z982,(R Z4756 u14 14),Z982,Z982⟩,⟨Z1628,(R (R Z5782 u63 63) u127 127),Z1628,Z1628⟩,⟨(R u45 (R u42 Z2330 42) 45),(R (R Z6938 u16 16) u80 80),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩⟩,⟨⟨Z294,Z3644,Z294,Z294⟩,⟨Z1146,(R (R Z4990 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1836,(R (R Z6234 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2549 113),(R Z7277 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3887,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1253 u84 84),(R (R (R Z5189 u14 14) u63 63) u127 127),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u103 Z2009 103),Z6510,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u126 Z2774 126),(R (R Z7444 u16 16) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4368 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1419,(R (R Z5520 u63 63) u127 127),Z1419,Z1419⟩,⟨Z2209,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2209,Z2209⟩,⟨Z2946,Z7570,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z141,Z3460,Z141,Z141⟩,⟨(R u20 Z1000 20),Z4821,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5974,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7002,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z332,Z3691,Z332,Z332⟩,⟨Z1184,(R (R Z5028 u63 63) u127 127),Z1184,Z1184⟩,⟨Z1859,(R (R Z6309 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u49 Z2586 49),Z7345,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4050 u14 14),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1329,(R (R Z5246 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2043,Z6602,Z2043,Z2043⟩,⟨(R u103 Z2823 103),(R (R Z7466 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z617 u80 80),Z4514,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z5583 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2237,(R Z6817 u128 128),Z2237,Z2237⟩,⟨(R u124 Z3033 124),Z7634,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34440 ok34440)
