import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s31962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457291) (lf 9076689898154307928120) (lf 57349)) (node (lf 1297089471455674396) (lf 918828892922937388) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1581121) (lf 95668786544686) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 138005084799008) (lf 1876131) (lf 1876131))) (node (node (lf 11208417415) (lf 3506491) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 1135012670153392192) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 864790092957876276) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449976939) (lf 882806692436803640) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745353871) (lf 3244399) (lf 11745353871) (lf 11745353871)) (node (lf 31339638579221) (lf 783713206781984798) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 747682759421771784) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 1062977065811017832) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985488019) (lf 783715955829489692) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973658265) (lf 1008918476918358092) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056403) (lf 85221681266702) (lf 2056403) (lf 2056403)) (node (lf 7986815065) (lf 9076536757075279380502) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1335431) (lf 3473693) (lf 9076861052532334362712) (lf 1335431)) (node (lf 125905424130181) (lf 107213927465004) (lf 125905424130181) (lf 125905424130181)) (node (lf 680003) (lf 954875282463555660) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1044925283906158628) (lf 7852630117) (lf 7852630117))) (node (node (lf 11342520453) (lf 3293511) (lf 11342520453) (lf 11342520453)) (node (lf 103915460010125) (lf 112158642372675) (lf 103915460010125) (lf 103915460010125)) (node (lf 990904631520952460) (lf 105561572622400) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792233005) (lf 891820486613844036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460773) (lf 116559508078676) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151126) (lf 1062934733338279944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1990771) (lf 1099009161364930670) (lf 1990771) (lf 1990771))) (node (node (lf 101715094446217) (lf 92369916772382) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564843) (lf 1080987066072694880) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 882790749048438804) (lf 15101305045) (lf 15101305045)) (node (lf 1007731) (lf 1107976775717404704) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 2483200005) (lf 2483200005)) (node (lf 127005338443943) (lf 1135006073083625524) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027664488512300269574) (lf 1080987067146436704) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 1044926383417786406) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 1135024762163740739) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 9298113888429124780108) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 108862053679174) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86321931657349) (lf 95668451606574) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638307581975) (lf 819750799894036526) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288983) (lf 76974068727820) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576181) (lf 9076689871766028861448) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269899) (lf 1008913529518686238) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 783712105525526556) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 1130494776001740822) (lf 8523604055) (lf 8523604055)) (node (lf 1040509) (lf 1071984262045827104) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1543577607) (lf 3375413) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402121) (lf 1135007169977540662) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638143113) (lf 7896026214343152943150) (lf 15638143113) (lf 15638143113)) (node (lf 16040911015) (lf 138001997414448) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758603405) (lf 3539291) (lf 13758603405) (lf 13758603405)) (node (lf 35737416622125) (lf 138549404876924) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610133) (lf 1080987064327864416) (lf 64327403610133) (lf 64327403610133)) (node (lf 131957436268774) (lf 129752774836304) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 47830836371475) (lf 123158389784672) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 100065759313974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 1071941932861472780) (lf 761931) (lf 761931)) (node (lf 69826975031351) (lf 891790796242812942) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 11275624526) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 1008898686111711262) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095064) (lf 10402267168) (lf 123709958095064) (lf 123709958095064)) (node (lf 3187075) (lf 1107975676206120996) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548869) (lf 3244301) (lf 9076861041537218084932) (lf 548869)) (node (lf 319523) (lf 954857684640227372) (lf 319523) (lf 319523)) (node (lf 4362543137) (lf 954862088324022324) (lf 4362543137) (lf 4362543137)) (node (lf 1892515) (lf 138005219033120) (lf 1892515) (lf 1892515))) (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 105561572532288) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 8265006136212335362102) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 138001057972280) (lf 15906726091) (lf 15906726091))) (node (node (lf 9530605704) (lf 3424627) (lf 9530605704) (lf 9530605704)) (node (lf 64324987297813) (lf 918821195603345438) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 828747552714588168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584194609) (lf 1099005862830047336) (lf 7584194609) (lf 7584194609))) (node (node (lf 118209782210711) (lf 878307490923020316) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495894168) (lf 117657945423950) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9224371956932425629850) (lf 1130531059349127182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 958553) (lf 9076861016248450646038) (lf 958553) (lf 958553)))) (node (node (node (lf 1597579) (lf 3408159) (lf 9076897092324469669996) (lf 1597579)) (node (lf 8412526040113757855906) (lf 107214061289518) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 1135019267558703180) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1107975678689460260) (lf 7852564517) (lf 7852564517))) (node (node (lf 11342651529) (lf 3440973) (lf 11342651529) (lf 11342651529)) (node (lf 1062952877763674276) (lf 131952334995534) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097415308) (lf 8265105220901695832128) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057873101) (lf 972885282054144068) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46731190509587) (lf 3539327) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 138549740634236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 1098963530357309448) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 1130538762775740532) (lf 16443662547) (lf 16443662547))) (node (node (lf 828746454143238280) (lf 864780749256523806) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466523) (lf 131951596912752) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 85222083919892) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 882806686598234144) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 864791194952532022) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 138549740421244) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 1071947981182058534) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887652997285959254020) (lf 3359063) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 1080987066810892384) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890756684) (lf 1080976069211586636) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 9298226494919463764140) (lf 1130531063107223622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108257235077) (lf 105564056256576) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 1008901984243941422) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 882790748511567884) (lf 14564384981) (lf 14564384981)) (node (lf 1135041812513980628) (lf 76971182915596) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 33537319477261) (lf 86869874860062) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953559221) (lf 7896071240443822080028) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 882787998591647766) (lf 8523603999) (lf 8523603999)) (node (lf 1040481) (lf 1108019656671526944) (lf 1040481) (lf 1040481)))) (node (node (node (lf 2617368583) (lf 3522869) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160329) (lf 918841539252813888) (lf 128105521160329) (lf 128105521160329)) (node (lf 127557845958792) (lf 8265006131814288850990) (lf 127557845958792) (lf 127557845958792)) (node (lf 9076870068535266164902) (lf 138003205521456) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369155862660497452) (lf 92369446961180) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 102762974726248130400632900) (lf 10402881584) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436235950) (lf 138005084799056) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10256632915856606773254) (lf 138548666662979) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3825655861) (lf 100065759707190) (lf 3825655861) (lf 3825655861)) (node (lf 1007699) (lf 1130538755796418572) (lf 1007699) (lf 1007699)) (node (lf 135805928259766) (lf 747675608838094862) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 86441664369572064459407374) (lf 123156577935456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 819742002056183838) (lf 4228309023) (lf 4228309023)) (node (lf 15101313240) (lf 138001863180320) (lf 15101313240) (lf 15101313240)) (node (lf 3449251) (lf 9076689888258703278118) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522835) (lf 1108004263508508752) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1008900880973979692) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 1008906383364194358) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 882795697320525860) (lf 1990851) (lf 1990851))) (node (node (lf 145136138895364) (lf 3227973) (lf 145136138895364) (lf 145136138895364)) (node (lf 33538124849165) (lf 954875276826345539) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 1008906380545622070) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 1130531062167699512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1147016) (lf 3187075) (lf 1147016) (lf 1147016)) (node (lf 101716973740197) (lf 1008893188150919198) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 891797947497889800) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129454063665) (lf 1071986464089030764) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026202252887867526) (lf 1008895937198424092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1007667) (lf 10201579598) (lf 1007667) (lf 1007667)) (node (lf 8389402717) (lf 1130534357884059662) (lf 8389402717) (lf 8389402717)) (node (lf 7852466233) (lf 90165322481696) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1089541) (lf 3522847) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1135002774548742190) (lf 1368103) (lf 1368103)) (node (lf 11953868503918561476612) (lf 138549740404814) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638241477) (lf 882796796832153638) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3457359) (lf 1138699) (lf 1138699)) (node (lf 1062952877763625100) (lf 10939777102) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523106831) (lf 9298167925027583557696) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091621) (lf 1062957274601717828) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182981046450943836164) (lf 89620802109470) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857885867424645268) (lf 864785696656195628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 698136016963354636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 74770012176392) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 918841536971112478) (lf 1269787) (lf 1269787)) (node (lf 2056347) (lf 8264852999531353325596) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 1130531059751780372) (lf 14832738461) (lf 14832738461)) (node (lf 139104664527069) (lf 972885277557686304) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 100060793167926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15637995717) (lf 8265060173910305767468) (lf 15637995717) (lf 15637995717)) (node (lf 7986798631) (lf 1107976778201088038) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537246859) (lf 3539287) (lf 10537246859) (lf 10537246859)) (node (lf 131404458746023) (lf 123156242088032) (lf 131404458746023) (lf 131404458746023)) (node (lf 14295916691) (lf 117656200593486) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574767) (lf 1130534361642156102) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136348821) (lf 10939990094) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 864790094702706740) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384921) (lf 85221547048972) (lf 14564384921) (lf 14564384921)) (node (lf 1135041811574325428) (lf 828739301008605196) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 85837127663780156267462668) (lf 107214062026798) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 7822338307344378200092) (lf 12685058221) (lf 12685058221)) (node (lf 123160269340830) (lf 85222218137622) (lf 123160269340830) (lf 123160269340830)) (node (lf 1024113) (lf 882795692287361060) (lf 1024113) (lf 1024113)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 954868679756505152) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5167996939) (lf 1080959575597367342) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404841) (lf 138004547862576) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863536651) (lf 3211625) (lf 43433863536651) (lf 43433863536651)) (node (lf 3691421747) (lf 918820096091717660) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 698134917183275016) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211053) (lf 1044953871208480856) (lf 7584211053) (lf 7584211053))) (node (node (lf 100615582834835) (lf 13087473790) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 963875883574804544) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 747682759824424974) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 9076870019049658892302) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999886538786652302) (lf 138549740724348) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 864777998329970718) (lf 8523341855) (lf 8523341855)) (node (lf 827459) (lf 10402529312) (lf 827459) (lf 827459)) (node (lf 3211529) (lf 9076870032243798425638) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 1071986461069115472) (lf 1335429)) (node (lf 10773348927598900822020) (lf 1135001672419401772) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953551032) (lf 1008911880922333248) (lf 12953551032) (lf 12953551032)) (node (lf 7315726437) (lf 90170356006948) (lf 7315726437) (lf 7315726437))) (node (node (lf 11342520455) (lf 3162439) (lf 11342520455) (lf 11342520455)) (node (lf 90673421238057828838834188) (lf 1080976073842098252) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871693) (lf 8265060184905422045248) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722662989) (lf 1130534360702631992) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 94569275523116) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426781003799) (lf 972862740790706184) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507124990184) (lf 1108015258624950299) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 101715094462613) (lf 1134992876326379548) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 1008923974476496982) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 85222083657748) (lf 6241820701) (lf 6241820701)) (node (lf 7047159865) (lf 882796790993436704) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 864790095440904244) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758931077) (lf 1135023665605214292) (lf 13758931077) (lf 13758931077)) (node (lf 15906676901) (lf 91269867634726) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3244369) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 1135023662652096579) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 1008918473160114252) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091565) (lf 1098986071620747332) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516071190675) (lf 13087604888) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772698647) (lf 1080958478770372652) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 738675560435449868) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 1107960283042938888) (lf 8389566517) (lf 8389566517))) (node (node (lf 221195) (lf 954849988058832926) (lf 221195) (lf 221195)) (node (lf 4362575917) (lf 1008898685977493532) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 1130534358286712852) (lf 6510338127) (lf 6510338127)) (node (lf 1139548160517701820) (lf 1107994367903711264) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221798021) (lf 3522863) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 1008906383028650038) (lf 92919941079177) (lf 92919941079177)) (node (lf 15637995657) (lf 7084360467899201519662) (lf 15637995657) (lf 15637995657)) (node (lf 15638257863) (lf 138001057775664) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246853) (lf 3391835) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260774) (lf 1135039060579942512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 1008922873220038740) (lf 46734814781461) (lf 46734814781461)) (node (lf 110621361578709332567834702) (lf 1130538759688732742) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7822230218758660702340) (lf 117658684162134) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 1135006072345428020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 1044920335097200652) (lf 15101272217) (lf 15101272217)) (node (lf 8523800631) (lf 9076861010750892507148) (lf 8523800631) (lf 8523800631))) (node (node (lf 990878240020267148) (lf 107215269986368) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091053) (lf 963856090620674076) (lf 16980091053) (lf 16980091053)) (node (lf 53332287299617) (lf 1071941933532561430) (lf 53332287299617) (lf 53332287299617)) (node (lf 925793) (lf 1044925280483409956) (lf 925793) (lf 925793)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 13355786375) (lf 13355786375)) (node (lf 3154468875) (lf 1008911876090257472) (lf 3154468875) (lf 3154468875)) (node (lf 1053954476615417994) (lf 1080959576537169966) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241449) (lf 138005084799024) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671480971) (lf 3195245) (lf 10671480971) (lf 10671480971)) (node (lf 16308953267) (lf 1134992878205894684) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 1130484879457419272) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 1071975468972752984) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171548823) (lf 92369916755996) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 105563317846080) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 882783600545136654) (lf 1827019) (lf 1827019)) (node (lf 7986913337) (lf 9076861015148939018260) (lf 7986913337) (lf 7986913337))) (node (node (lf 53328528793629) (lf 783720904101576748) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819292335) (lf 1080950780444147742) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 138003205521440) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 127550328799280) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3490059) (lf 9076861034940148318264) (lf 90117)) (node (lf 1297089473536073758) (lf 918841537910636588) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 35738221944865) (lf 1008901985317683246) (lf 35738221944865) (lf 35738221944865)) (node (lf 1925351) (lf 135247849324571) (lf 1925351) (lf 1925351))) (node (node (lf 13355901063) (lf 3522875) (lf 13355901063) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 1135012667535679552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 8265060178308352278580) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742795) (lf 1130511270958104632) (lf 7315742795) (lf 7315742795))) (node (node (lf 783713206178758790) (lf 3285391) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 810734804546256926) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 1130494775062216712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194665) (lf 1130533264412213352) (lf 7584194665) (lf 7584194665))) (node (node (lf 118208171532435) (lf 878297595318222876) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288604825) (lf 1080976070956417100) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728667) (lf 137998239399950) (lf 1728667) (lf 1728667)) (node (lf 7986815033) (lf 7305658333195195957270) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1597575) (lf 3490077) (lf 9076861061328427384936) (lf 1597575)) (node (lf 99517413499013) (lf 918829992434565166) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 963882481718313036) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1062939682415673380) (lf 7315693637) (lf 7315693637))) (node (node (lf 1122437) (lf 3342663) (lf 1122437) (lf 1122437)) (node (lf 130304812884133) (lf 112163273293900) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062962225558880396) (lf 7896161332227578953792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110016824881924623630630988) (lf 1130512371275055172) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 117659019706454) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215052822) (lf 1130533257969762312) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913395) (lf 1130537662861443182) (lf 7986913395) (lf 7986913395))) (node (node (lf 119307280490633) (lf 107213659291678) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564827) (lf 1135030261601239136) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 1130511268542185492) (lf 15101305037) (lf 15101305037)) (node (lf 1007723) (lf 108856349163552) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 4630683653) (lf 4630683653)) (node (lf 100616656707719) (lf 1135006070465912884) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736546106338197510) (lf 1135030262674980960) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944167) (lf 1130531060959739942) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932939) (lf 3473749) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 117658683949142) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192781) (lf 954875279644983372) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 138001997496390) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516339658901) (lf 98966986489908) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 864786796167823406) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 137998104920076) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 9076861008551869251592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286173) (lf 1080953531370700830) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 810733703289798684) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 85222217875478) (lf 6376054815) (lf 6376054815)) (node (lf 8523849825) (lf 1108013059601661984) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 100066497904694) (lf 101716168319113) (lf 101716168319113)) (node (lf 127557845958852) (lf 8264961095818015064110) (lf 127557845958852) (lf 127557845958852)) (node (lf 16577781959) (lf 10402529328) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758734477) (lf 3318163) (lf 13758734477) (lf 13758734477)) (node (lf 62125695688749) (lf 138546921832515) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132995510293) (lf 1135030259856408672) (lf 51132995510293) (lf 51132995510293)) (node (lf 1080995317913796782) (lf 138004547862608) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832446984211) (lf 131952335323248) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 1008906382290452534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 1130534357749841932) (lf 761883) (lf 761883)) (node (lf 135805995245751) (lf 1071934784021987342) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 18144022421519) (lf 13087604814) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592287) (lf 92369580965918) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095064) (lf 101165472088096) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195139) (lf 8781623046772594769956) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 90119) (lf 3162383) (lf 8707836089169320017990) (lf 90119)) (node (lf 1351843) (lf 963864889196724268) (lf 1351843) (lf 1351843)) (node (lf 4362477601) (lf 1008905283852566580) (lf 4362477601) (lf 4362477601)) (node (lf 1990891) (lf 747687708499165220) (lf 1990891) (lf 1990891))) (node (node (lf 145136138895364) (lf 3547567) (lf 145136138895364) (lf 145136138895364)) (node (lf 26941055082509) (lf 107215269642304) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 864791192469504054) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 972878684984377400) (lf 15906726059) (lf 15906726059))) (node (node (lf 9530605704) (lf 3252619) (lf 9530605704) (lf 9530605704)) (node (lf 93091568025198314593337380) (lf 86871619780638) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1130504670667014152) (lf 1761367) (lf 1761367)) (node (lf 62129722499121) (lf 1130537662458789992) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6715326495144419672198) (lf 918841536836894748) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845361676440) (lf 123155503644750) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810525) (lf 1062934733740933134) (lf 1810525) (lf 1810525)) (node (lf 958521) (lf 9076870023447705403414) (lf 958521) (lf 958521)))) (node (node (node (lf 1335443) (lf 3440927) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 1008901980485607470) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 112161461354572) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 91269867372582) (lf 6778560549) (lf 6778560549))) (node (node (lf 1253513) (lf 3457357) (lf 1253513) (lf 1253513)) (node (lf 1062944631225090188) (lf 131954482479182) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523139655) (lf 9298122889031309770816) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057873069) (lf 1130522266879852612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 29139004465157) (lf 89620667891740) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 11275534462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 1130537656016338952) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 6124994647185017716744) (lf 16443662515) (lf 16443662515))) (node (node (lf 972861642219094152) (lf 864777994370547742) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056371) (lf 138548666679420) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 137998642053140) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 891813885987192864) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3375405) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 878307492667850806) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503777927) (lf 783720898397323308) (lf 15503777927) (lf 15503777927)) (node (lf 7449927751) (lf 1130534359494672422) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797112474035109892) (lf 3408215) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131403384971431) (lf 1080987068958376032) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 1135019264740130892) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007367613317292) (lf 1062958374113345606) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136316053) (lf 107215269855296) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669491) (lf 1080959578282000430) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441764505) (lf 1130511268005314572) (lf 119311441764505) (lf 119311441764505)) (node (lf 1135041812513980596) (lf 1071933684510359564) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 51129505521677) (lf 94569275613228) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953559213) (lf 8265006121918684200988) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1130511268676403222) (lf 15101321431) (lf 15101321431)) (node (lf 1040449) (lf 747687703466000420) (lf 1040449) (lf 1040449)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 4764852231) (lf 4764852231)) (node (lf 828755251310133384) (lf 105564055650368) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127557845942408) (lf 864786794422992942) (lf 127557845942408) (lf 127557845942408)) (node (lf 1908841) (lf 127553751547952) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 1369155863667154990) (lf 783712107270357020) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 102762089264516544363790356) (lf 10402881616) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131407344877742) (lf 135250333057104) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10256777031044682629126) (lf 138551552573564) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362543159) (lf 918839887301017664) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 698139315632504846) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805928128694) (lf 78070694674446) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 105014031999119) (lf 123156577386563) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341879) (lf 7527136360068471586846) (lf 8523341879) (lf 8523341879)) (node (lf 15101296856) (lf 108862053597216) (lf 15101296856) (lf 15101296856)) (node (lf 3482023) (lf 1071947978161913894) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 1062977062656868432) (lf 1106053)) (node (lf 1351717) (lf 1080958479508570156) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 100066833449014) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990819) (lf 891802896575283236) (lf 1990819) (lf 1990819))) (node (node (lf 17716813830) (lf 3260741) (lf 17716813830) (lf 17716813830)) (node (lf 59926403915789) (lf 963882476215304259) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 1080963974583681078) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 1062950677531951160) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 1080950782188978206) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106488855) (lf 1130512367248523272) (lf 48934106488855) (lf 48934106488855)) (node (lf 7583965233) (lf 1130534364192292972) (lf 7583965233) (lf 7583965233))) (node (node (lf 7896026205551489900678) (lf 1008892084880957468) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 94905178124558540946620442) (lf 1008922874964869204) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 85222083526676) (lf 6510321693) (lf 6510321693)) (node (lf 860249) (lf 1071946878649925664) (lf 860249) (lf 860249)))) (node (node (node (lf 872488965) (lf 3211553) (lf 872488965) (lf 872488965)) (node (lf 30239724199943) (lf 95668451393582) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953940561512599404548) (lf 11275321422) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241445) (lf 1130511269750145062) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3539279) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 8456355907) (lf 1433647) (lf 1433647)) (node (lf 61028331806735) (lf 1008911878103760960) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 1130533261996294212) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10182981059645083369476) (lf 86871619690526) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1499191) (lf 918828892184739884) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 698139315498287116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329415253) (lf 891787497707929608) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 237595) (lf 89620801503262) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 711654511487467548) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 1062934734143586324) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703836) (lf 1107993268392067104) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 954863182198366262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13356277897) (lf 8855355984270085161004) (lf 13356277897) (lf 13356277897)) (node (lf 6912794663) (lf 1130538757541249062) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988683) (lf 3178841) (lf 11610988683) (lf 11610988683)) (node (lf 131403384938639) (lf 123153758814275) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 123153758814286) (lf 14430134419) (lf 14430134419)) (node (lf 62129856700463) (lf 1098987171132375110) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 6641530511650192507012) (lf 13087473742) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 918833290231250996) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 137998105182220) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 972854491232206860) (lf 2023543) (lf 2023543))) (node (node (lf 103914386137229) (lf 98967321215011) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 8265060165114212745244) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 1044920335768289302) (lf 1843297) (lf 1843297)) (node (lf 1024097) (lf 891802891542118436) (lf 1024097) (lf 1024097)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962452104) (lf 963875884313002048) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5302214667) (lf 8265096203806836424750) (lf 5302214667) (lf 5302214667)) (node (lf 15638257833) (lf 130852286480432) (lf 15638257833) (lf 15638257833))) (node (node (lf 43433863667727) (lf 3228009) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282405043) (lf 963856092365504540) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400518164) (lf 1130480481410842632) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856946257) (lf 1130531064315183192) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118207768879251) (lf 734173611149213724) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974313) (lf 1008911879848591424) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056413) (lf 85221681004558) (lf 2056413) (lf 2056413)) (node (lf 974965) (lf 1107966880112705556) (lf 974965) (lf 974965))) (node (node (lf 999903581552459926) (lf 138551552704636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 8265060166213724373022) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 8255045664) (lf 827427) (lf 827427)) (node (lf 3227913) (lf 101160438923312) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 1108015258624950352) (lf 1597573)) (node (lf 99517413531813) (lf 1135014320024813612) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 1135012670488936512) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 90168208523300) (lf 7852597349) (lf 7852597349))) (node (node (lf 1122439) (lf 3211591) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 1135019264605519939) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 918839885556187200) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 1130537659237564472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 3539325) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 98967322034228) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 1130522262853320712) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175186156) (lf 1108015261108060268) (lf 16175186156) (lf 16175186156))) (node (node (lf 119307280507029) (lf 89620667678748) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548443) (lf 1080981568514555990) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 137998641790996) (lf 8389369933) (lf 8389369933)) (node (lf 13872483031964266987576) (lf 891803990382395424) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 864790088998453300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 1008923975550238806) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 137999850012710) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3260753) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 116556688949315) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644899552838074382) (lf 1080976068271784012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 1130537660042870852) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235091) (lf 94568939978796) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508519) (lf 1135001674298916908) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 747682759690207244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 738665111048454152) (lf 7852433461) (lf 7852433461))) (node (node (lf 1286299) (lf 963857187447791646) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 1134999475544096796) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 1130537656821645332) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 127550328799264) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7231862348606289805445) (lf 3178801) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 1008906378532118582) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638143173) (lf 9297969756748374245422) (lf 15638143173) (lf 15638143173)) (node (lf 15638257831) (lf 107762541953072) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988677) (lf 3440987) (lf 11610988677) (lf 11610988677)) (node (lf 1071952929991475342) (lf 131952335110256) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158293) (lf 1008923972731666518) (lf 64327135158293) (lf 64327135158293)) (node (lf 110620845065368920025317422) (lf 138003205521488) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957683957892) (lf 117657945423939) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 98966248079412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638552) (lf 1130531059214909452) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 7986667575) (lf 9076870017950147264524) (lf 7986667575) (lf 7986667575))) (node (node (lf 990895282651873428) (lf 112161460944931) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091037) (lf 1008892086894460956) (lf 16980091037) (lf 16980091037)) (node (lf 6510288929) (lf 1130538756467507222) (lf 6510288929) (lf 6510288929)) (node (lf 925761) (lf 1062939679261327396) (lf 925761) (lf 925761)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 10134610055) (lf 10134610055)) (node (lf 11745468587) (lf 1008913531800387648) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 8264961099116549947444) (lf 1679437) (lf 1679437)) (node (lf 16175145129) (lf 135250333057072) (lf 16175145129) (lf 16175145129))) (node (node (lf 11745222795) (lf 3244397) (lf 11745222795) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 85772108546076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 698140414741495816) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913457) (lf 1130534362850115672) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615582834823) (lf 107213659275292) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107875993) (lf 112160387219532) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056415) (lf 1130511268139532302) (lf 2056415) (lf 2056415)) (node (lf 974953) (lf 891795194289324054) (lf 974953) (lf 974953))) (node (node (lf 53330676293663) (lf 878297596391964716) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819292319) (lf 1008900885806055468) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 138004279394336) (lf 1925349) (lf 1925349)) (node (lf 3358987) (lf 130849266335792) (lf 3358987) (lf 3358987)))))) (node (node (node (node (node (lf 155653) (lf 3522827) (lf 9076870042139403075640) (lf 155653)) (node (lf 1297089473536073756) (lf 94568939372588) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 35737953509409) (lf 1080959579355742254) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990887) (lf 135250333057056) (lf 1990887) (lf 1990887))) (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 1135014321366990912) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1008905281033994292) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 891813891691561016) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722761) (lf 3309935) (lf 9597722761) (lf 9597722761)) (node (lf 31339638464533) (lf 819742003801014302) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 85221278351368) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 1071984265065775208) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145171) (lf 864780749122306076) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992472) (lf 1135019266484961356) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 1130522263255973902) (lf 2056395) (lf 2056395)) (node (lf 7986683961) (lf 9076680872263355498518) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1204363) (lf 3522845) (lf 9076870068527682142312) (lf 1204363)) (node (lf 125905692565637) (lf 918841538044854318) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 1008918477992099916) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1071946881670430756) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325701) (lf 3375437) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 123156241842254) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 8265096213702441074752) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016382146554406048989228) (lf 107762542051396) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 123156577845344) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 1071941932593037320) (lf 119311441748167) (lf 119311441748167)) (node (lf 111830139851395719213236274) (lf 1108016360619688046) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 119309428007061) (lf 774706001822973982) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056383) (lf 123155503890528) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 891797948303196180) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 130849266073632) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 4630814725) (lf 4630814725)) (node (lf 127005875314855) (lf 98966986276916) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736550504384708614) (lf 123156577632352) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 1062940781927301158) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932933) (lf 3490133) (lf 42333143932933) (lf 42333143932933)) (node (lf 91277957943850287122169870) (lf 117656200593475) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271052884099148) (lf 8265105227498765598796) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 8855504637150434525356) (lf 1130522267014070342) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525703317) (lf 98966247596084) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 918829991696367662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054346977364) (lf 828747552983023628) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 139104664461493) (lf 9076870015751124008968) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18143888187405) (lf 1134993975838007326) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107757) (lf 819740902544556060) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 1130504671606538262) (lf 8523604047) (lf 8523604047)) (node (lf 8523849793) (lf 1108015258624950304) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 4764803079) (lf 3473717) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160357) (lf 107214598553654) (lf 128105521160357) (lf 128105521160357)) (node (lf 118760544960648) (lf 8855256906177794457646) (lf 118760544960648) (lf 118760544960648)) (node (lf 16577781927) (lf 16844980272) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 3375457) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446959) (lf 138551552360572) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045589) (lf 1135039055949430896) (lf 64327672045589) (lf 64327672045589)) (node (lf 1080995317913796782) (lf 130852286480464) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832447049751) (lf 131954482806896) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 1080963976328511542) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 1098963530625744908) (lf 778323) (lf 778323)) (node (lf 135805189939383) (lf 1107963581577822222) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86441664369572614550798358) (lf 116561320149076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523358271) (lf 8264952079822667284510) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095064) (lf 107762541953056) (lf 123709958095064) (lf 123709958095064)) (node (lf 3219847) (lf 9076861023945032040484) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3244303) (lf 9076861042636729712710) (lf 155659)) (node (lf 1368227) (lf 963864884029186092) (lf 1368227) (lf 1368227)) (node (lf 96716463925156082222497824) (lf 918834390816620598) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925315) (lf 90170355744804) (lf 1925315) (lf 1925315))) (node (node (lf 145136138895364) (lf 3178821) (lf 145136138895364) (lf 145136138895364)) (node (lf 59926672416805) (lf 112161125417036) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 8265060179407863906358) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 1130522266074546232) (lf 16040943819) (lf 16040943819))) (node (node (lf 1163404) (lf 3375481) (lf 1163404) (lf 1163404)) (node (lf 93091568025198314593337364) (lf 954849992622374942) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 882790748243132424) (lf 48934106587207) (lf 48934106587207)) (node (lf 7584161873) (lf 1108013062084804712) (lf 7584161873) (lf 7584161873))) (node (node (lf 7895918115861830975622) (lf 89620667285532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1007677) (lf 131951596798030) (lf 1007677) (lf 1007677)) (node (lf 6510321749) (lf 1130533258372415502) (lf 6510321749) (lf 6510321749)) (node (lf 7852597337) (lf 90163174998048) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1597587) (lf 3473695) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 1080959579020197934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042086981) (lf 117659019165774) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 137999849750566) (lf 15906709733) (lf 15906709733))) (node (node (lf 1384585) (lf 3490125) (lf 1384585) (lf 1384585)) (node (lf 1062952877763674252) (lf 138546787237955) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 52232238784583) (lf 963875881829974080) (lf 52232238784583) (lf 52232238784583)) (node (lf 139104127639757) (lf 1044942876092203076) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46732801187861) (lf 85772108062748) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 783720903363379244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 1107970729612066824) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 7305586267904576503816) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878684850667656) (lf 878307491057238046) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1400987) (lf 756691609286066204) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 1130522263658627092) (lf 14832803997) (lf 14832803997)) (node (lf 8389566573) (lf 1107986671322202144) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 13221568645) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 918834384642531382) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575395639430) (lf 8265006130714777223212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 1098969578946330662) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797121270128132100) (lf 3424599) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403384971407) (lf 1135030259721961539) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933395) (lf 963886874261880910) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 1130533262130511942) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 112160387203139) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 1135002773810544686) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 891797947766325260) (lf 15101272279) (lf 15101272279)) (node (lf 1135041812513849524) (lf 1107962482066194444) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 85837127663781805736280084) (lf 107213927809068) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559197) (lf 864776898818342940) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 891797948437413910) (lf 15101321375) (lf 15101321375)) (node (lf 8523751489) (lf 90165322580004) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 2617434119) (lf 3408183) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279962468516) (lf 105558351306816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 8265060175009817395246) (lf 1663051) (lf 1663051)) (node (lf 1621357445551800420) (lf 138004279394352) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 25840603750411) (lf 3195235) (lf 25840603750411) (lf 25840603750411)) (node (lf 1369155863667154988) (lf 819740904289386524) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 102762974726248130400632852) (lf 129752774959212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 135248185573456) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044238822162438) (lf 10939990142) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362543157) (lf 105563317452864) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 85221680873486) (lf 1827037) (lf 1827037)) (node (lf 1112522164304265398) (lf 1071934784022380558) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 122606218043535) (lf 123158389915744) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 7896071241543333707806) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 108859906113568) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 1107976775717748774) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1071984262045827152) (lf 1138821)) (node (lf 10773132750418740527108) (lf 1080971124496269356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953567420) (lf 918839888374759488) (lf 12953567420) (lf 12953567420)) (node (lf 8929278100447367282850) (lf 1130512369127571492) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17716813828) (lf 3293509) (lf 17716813828) (lf 17716813828)) (node (lf 90671650296583557193433100) (lf 1008918473160097859) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114897932) (lf 7822338327135587500096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930667) (lf 1130533261190987832) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1543675923) (lf 3375485) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 1134993977717522462) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 85221278613512) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 1099008061853302892) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551422750854) (lf 1008913529384468508) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 1135023664531472468) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 738675560972320788) (lf 6241820749) (lf 6241820749)) (node (lf 860217) (lf 1107975676205760544) (lf 860217) (lf 860217)))) (node (node (node (lf 1409359877) (lf 3244321) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 107214061682734) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940565910645915652) (lf 1008922876038611028) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 891803996086911014) (lf 16443613413) (lf 16443613413))) (node (node (lf 80396297311661228071944203) (lf 3178833) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 26941189349415) (lf 13087260750) (lf 26941189349415) (lf 26941189349415)) (node (lf 61029271330887) (lf 1080969472141819968) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507057823917) (lf 1071964473856475204) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10182981059645553156100) (lf 107212988153886) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 31339772796967) (lf 963864888458526764) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 1130484879725854732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 64329148440629) (lf 74772159660040) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 253979) (lf 86866653634590) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 774711505353801756) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1130533258775068692) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703804) (lf 108857020432416) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 963870386754863158) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638143175) (lf 1008900882987483180) (lf 15638143175) (lf 15638143175)) (node (lf 16040927463) (lf 101165472088112) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758472331) (lf 3277145) (lf 13758472331) (lf 13758472331)) (node (lf 131404458745999) (lf 123158389571680) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 131949851967566) (lf 1744981) (lf 1744981)) (node (lf 61030076637231) (lf 1130537660177088582) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7822122132367603810436) (lf 116559172534356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 98966247686196) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493337) (lf 972862741059141644) (lf 123709622493337) (lf 123709622493337)) (node (lf 8523800691) (lf 1062926485121794060) (lf 8523800691) (lf 8523800691))) (node (node (lf 121506572181645) (lf 98967322124340) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091061) (lf 918820094346887196) (lf 16980091061) (lf 16980091061)) (node (lf 53332555735073) (lf 1130531059885998102) (lf 53332555735073) (lf 53332555735073)) (node (lf 1024065) (lf 7969885242734605287460) (lf 1024065) (lf 1024065)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 963875879145463872) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 8855392014166615818286) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 138004682096688) (lf 16175145189) (lf 16175145189))) (node (node (lf 9961448981879698046982) (lf 3309929) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12148170899) (lf 1008892088639291420) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 698136016694919176) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946225) (lf 1062968269717995608) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 87421443301511) (lf 711654507528044572) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 1080969473886650432) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 828747553117241358) (lf 1810587) (lf 1810587)) (node (lf 7986913385) (lf 738671708118220820) (lf 7986913385) (lf 7986913385))) (node (node (lf 999903581552459918) (lf 11275624574) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 963857190132301854) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 16844980256) (lf 843843) (lf 843843)) (node (lf 3260681) (lf 1107986671322202160) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 1108016358136594512) (lf 1138823)) (node (lf 95119098552453) (lf 94568939765804) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 105564391587904) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 137999715794980) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325703) (lf 3227975) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125925) (lf 1135019269370642508) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 963875879145553984) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 1130538758749208632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 3359103) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 112161461567564) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 1044920334828765192) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175186152) (lf 1108015258960576620) (lf 16175186152) (lf 16175186152))) (node (node (lf 101715094462601) (lf 85770363232284) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056381) (lf 1135024764043100246) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 828747553519894548) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 91264834125856) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 98966985883700) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172895966150788) (lf 1080981569588297814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 972868789379727398) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3375445) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060943) (lf 1008923970718318659) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412365) (lf 8265096220299510841420) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 1107993270875504708) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 107213927677996) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 94568201568300) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 1130494775330652172) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 7305658325498614562824) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302683) (lf 1008895937332641822) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 92369446748188) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 1130538756333289492) (lf 6510338079) (lf 6510338079)) (node (lf 8523800687) (lf 135247849717792) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1105927) (lf 3244337) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 1080971125167358006) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564237449) (lf 810743598894448686) (lf 14564237449) (lf 14564237449)) (node (lf 16577847527) (lf 138001863180336) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758472325) (lf 3473755) (lf 13758472325) (lf 13758472325)) (node (lf 1071961176664260750) (lf 131949851967555) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 1135024762298269782) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192090799) (lf 127553751547984) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230220957885309060) (lf 123156242301024) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 864791194214334518) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 1062934733606715404) (lf 778333) (lf 778333)) (node (lf 69826975260727) (lf 747675606019473422) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 990895282651873420) (lf 112161461657676) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 1080949680932519964) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 90170355646496) (lf 6510223393) (lf 6510223393)) (node (lf 794689) (lf 1071946878650286116) (lf 794689) (lf 794689)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 1080969474624847936) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921925) (lf 819754096684089396) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080992019110461608) (lf 135248185573424) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10671480967) (lf 3309933) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 92369581178910) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 85221278220296) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211025) (lf 1130537661385048152) (lf 7584211025) (lf 7584211025))) (node (node (lf 118207768879239) (lf 774708756574732316) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703145) (lf 954875281389813836) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 891797947900542990) (lf 1826971) (lf 1826971)) (node (lf 974937) (lf 1107967979624333334) (lf 974937) (lf 974937))) (node (node (lf 53330676293661) (lf 864785690951942188) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819226783) (lf 819750800967778350) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 129752774836256) (lf 1990885) (lf 1990885)) (node (lf 3391755) (lf 1071975465952673840) (lf 3391755) (lf 3391755)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 9076689904751377694788) (lf 286725)) (node (lf 303139) (lf 107213927071788) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 918833291304992820) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 135248185573408) (lf 1892547) (lf 1892547))) (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131685) (lf 105564056043584) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 1135006070600597556) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 1130512370469748792) (lf 16040960235) (lf 16040960235))) (node (node (lf 9530605704) (lf 3482023) (lf 9530605704) (lf 9530605704)) (node (lf 64325255864357) (lf 864778000074801182) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 137997836484616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 1130534363923857512) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985488007) (lf 864776894858919964) (lf 100615985488007) (lf 100615985488007)) (node (lf 833265998702641304) (lf 112160387612748) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1663131) (lf 1044920335231418382) (lf 1663131) (lf 1663131)) (node (lf 958569) (lf 9076689879462610255894) (lf 958569) (lf 958569)))) (node (node (node (lf 1335435) (lf 3359007) (lf 9076870070726705397868) (lf 1335435)) (node (lf 6641602578041397330052) (lf 95668451000366) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 1080976072030158924) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1098968479434702884) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342520453) (lf 3391821) (lf 11342520453) (lf 11342520453)) (node (lf 846771849111306380) (lf 123151745400899) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 954868682575216704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 138001863278660) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 29139004465171) (lf 3506559) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 131952670867568) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 1130534357481406472) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 1130538762373087342) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007049) (lf 878296495940796446) (lf 119309428007049) (lf 119309428007049)) (node (lf 1466539) (lf 1135039057694261360) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 1130512368053829652) (lf 15101304989) (lf 15101304989)) (node (lf 2056435) (lf 135247849455648) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 9463472261) (lf 9463472261)) (node (lf 127004935774343) (lf 98964502765620) (lf 127004935774343) (lf 127004935774343)) (node (lf 98531217821735768159698950) (lf 131952670654576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 1130533259983028262) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 3539285) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943849737030778894) (lf 117660831432790) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513271053890756686) (lf 1008918475173527628) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9298240007368015970476) (lf 1044943975603830854) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516071190661) (lf 100066498117686) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 95667712802862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 1130504670935449612) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664330421) (lf 891789696731185164) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 51129505521685) (lf 89620801896478) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389107741) (lf 7527136358968959959068) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 882790749182656534) (lf 6375989279) (lf 6375989279)) (node (lf 1040497) (lf 1108016358136594464) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1543626759) (lf 3506485) (lf 1543626759) (lf 1543626759)) (node (lf 128104447385737) (lf 918839882200670272) (lf 128104447385737) (lf 128104447385737)) (node (lf 127556637982856) (lf 819750798149206062) (lf 127556637982856) (lf 127556637982856)) (node (lf 15503777959) (lf 118757658394672) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552966797) (lf 3408225) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369129474381430828) (lf 711654513232298012) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327135043605) (lf 90170356359204) (lf 64327135043605) (lf 64327135043605)) (node (lf 131957436268718) (lf 138004682096720) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 47832446984199) (lf 138549405089916) (lf 47832446984199) (lf 47832446984199)) (node (lf 35737953558581) (lf 1135007171857055798) (lf 35737953558581) (lf 35737953558581)) (node (lf 778267) (lf 1130537656284774412) (lf 778267) (lf 778267)) (node (lf 135805928259798) (lf 738668409583337486) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 86441664369572614550798350) (lf 117659019796566) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 810734802801426462) (lf 4228309039) (lf 4228309039)) (node (lf 15101313244) (lf 107760394469408) (lf 15101313244) (lf 15101313244)) (node (lf 3350935) (lf 91264834207782) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3490067) (lf 9076870049835984470086) (lf 548883)) (node (lf 1400995) (lf 1008900885470511148) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 963870387090407478) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 828752501791981604) (lf 1925283) (lf 1925283))) (node (node (lf 145136138895364) (lf 3195205) (lf 145136138895364) (lf 145136138895364)) (node (lf 59926672416781) (lf 112163272900684) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827885064449117683724) (lf 8265105215404137693238) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 1044936279022436408) (lf 16040943787) (lf 16040943787))) (node (node (lf 1163400) (lf 3449251) (lf 1163400) (lf 1163400)) (node (lf 93091568025196665124454420) (lf 963857191877132318) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 1130511267736879112) (lf 52232775721031) (lf 52232775721031)) (node (lf 7584161841) (lf 1130538761970434152) (lf 7584161841) (lf 7584161841))) (node (node (lf 7896026205551489900690) (lf 107212853329948) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 417835) (lf 138548666662990) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 1071941932995690510) (lf 6510321741) (lf 6510321741)) (node (lf 7852597305) (lf 891802890870751264) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1080971124630487086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565911115702338) (lf 131952670539854) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443580645) (lf 1130504672680280102) (lf 16443580645) (lf 16443580645))) (node (node (lf 11342651529) (lf 3408207) (lf 11342651529) (lf 11342651529)) (node (lf 8707709974640019669132) (lf 138551552344142) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806791) (lf 8855446067257749012544) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639725) (lf 1130531062973005892) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182836931262867980292) (lf 107212853936156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857884217955877012) (lf 819749700382408748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1130538755527983112) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 747672307484590088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972878684850651272) (lf 918821190502998046) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056363) (lf 7526983236581629083676) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 1044920335634071572) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 891820483057057824) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 100066497511478) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14564253893) (lf 864785694911365164) (lf 14564253893) (lf 14564253893)) (node (lf 7986798663) (lf 1130537658029604902) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887797121271134789636) (lf 3490135) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 105015105872015) (lf 123153758814243) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 1080981565829988430) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574799) (lf 1071965573368102982) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108525670533) (lf 112163273506892) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 95667713196078) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 1130512367516958732) (lf 123709622509721) (lf 123709622509721)) (node (lf 1103514964915290292) (lf 738667310071709708) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 85837127663781805736280076) (lf 95668787241006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980123837) (lf 918820091125661724) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 1130512368188047382) (lf 14967038111) (lf 14967038111)) (node (lf 8523620417) (lf 828752496758816804) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 4764917767) (lf 4764917767)) (node (lf 1044928033423917192) (lf 107215269249088) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302231115) (lf 8855355985369596788782) (lf 5302231115) (lf 5302231115)) (node (lf 16175145191) (lf 129752774836272) (lf 16175145191) (lf 16175145191))) (node (node (lf 43432789794827) (lf 3178857) (lf 43432789794827) (lf 43432789794827)) (node (lf 1466419) (lf 864776900563173404) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 130852286586990) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946281) (lf 138005219033168) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421443301523) (lf 10201579587) (lf 87421443301523) (lf 87421443301523)) (node (lf 1405158271937331252) (lf 954868684320047168) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810643) (lf 738675560569667598) (lf 1810643) (lf 1810643)) (node (lf 135805122822326) (lf 9076861011850404134926) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 855771350710796430) (lf 131954482937968) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 8265006123018195828766) (lf 8523341871) (lf 8523341871)) (node (lf 876645) (lf 138001997414432) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 9076861025044543668262) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 1108013059601662032) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1135001675037114412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953567416) (lf 105564391194688) (lf 12953567416) (lf 12953567416)) (node (lf 1876069) (lf 90165322481691) (lf 1876069) (lf 1876069))) (node (node (lf 10268778631) (lf 3342661) (lf 10268778631) (lf 10268778631)) (node (lf 90673421238059478307651596) (lf 1008918479804039244) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 7896125303430559924288) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 1071957876786708536) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573461) (lf 86871620173854) (lf 134702322573461) (lf 134702322573461)) (node (lf 47834326425623) (lf 137997836746760) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507124990184) (lf 1130537662727225452) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 84122774184073) (lf 1080971123422527516) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 116558434123860) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 747682760227078164) (lf 8389369941) (lf 8389369941)) (node (lf 729145) (lf 91262686642208) (lf 729145) (lf 729145)))) (node (node (node (lf 2483101701) (lf 3277089) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 819754099167117364) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295867589) (lf 1080980470076670036) (lf 14295867589) (lf 14295867589)) (node (lf 15906676933) (lf 1130512369261789222) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3211601) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 1008922871206674499) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028197523471) (lf 1135012667670364224) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 1130534361507938372) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86321931657363) (lf 11275624600) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638441930791) (lf 1008900884732313644) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 85221546655756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566549) (lf 1071931485487104008) (lf 8389566549) (lf 8389566549))) (node (node (lf 221203) (lf 107212987547678) (lf 221203) (lf 221203)) (node (lf 4362575925) (lf 918826693429919772) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1071941933398343700) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054572732) (lf 1071965570347876384) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335525) (lf 963877534855512118) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564253833) (lf 1080958477025542188) (lf 14564253833) (lf 14564253833)) (node (lf 16577798375) (lf 101163324604464) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 3359067) (lf 112710479093899) (lf 112710479093899)) (node (lf 855780147877691534) (lf 1135039058432458864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972369477) (lf 8855446078252865290324) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826438094895) (lf 1107994370387132486) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7822230220957885309074) (lf 116558433779779) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 1008905282778824756) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368537) (lf 1130522263121756172) (lf 14564368537) (lf 14564368537)) (node (lf 8523800663) (lf 1107962482066587660) (lf 8523800663) (lf 8523800663))) (node (node (lf 846763051944411276) (lf 105564391891008) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 7896161312436369653788) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 1062934734277804054) (lf 6510288977) (lf 6510288977)) (node (lf 8389402689) (lf 972867685371740196) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11208302727) (lf 3309881) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 1008911880586788928) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1008901982499110958) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 134150821412912) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961593105863866925062) (lf 3342697) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12282388627) (lf 1080949682677350428) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 698139315229851656) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211049) (lf 1130533263338471512) (lf 7584211049) (lf 7584211049))) (node (node (lf 100615985504407) (lf 878288799225069596) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719529) (lf 1135012669415194688) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827027) (lf 882790748645785614) (lf 1827027) (lf 1827027)) (node (lf 7986913369) (lf 1098959680724140052) (lf 7986913369) (lf 7986913369))) (node (node (lf 35736342749213) (lf 13087604862) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575583) (lf 1008893186406088734) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 118755510911008) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 972886377069330480) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 8781713147352444665944) (lf 1204359)) (node (lf 99517145063557) (lf 94566456254508) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 112161460961356) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 972867689868099620) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778629) (lf 3260743) (lf 10268778629) (lf 10268778629)) (node (lf 130303739125901) (lf 112161125810252) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464516) (lf 1008911876090347584) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722466349) (lf 891820488761327684) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 11275534414) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 1130531058946473992) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175169768) (lf 1130538762238869612) (lf 16175169768) (lf 16175169768))) (node (node (lf 119309428007063) (lf 107212853723164) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564851) (lf 117657945751638) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 1130504671472320532) (lf 8389369885) (lf 8389369885)) (node (lf 1040507) (lf 1071947978161569824) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 4630618117) (lf 4630618117)) (node (lf 96218610196615) (lf 1008905279020490804) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 117659019493462) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1130522264866586662) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 1080981569252753494) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 8855392030659290234956) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127393965) (lf 1130538759554515012) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525670547) (lf 95667712540707) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 810743600639279150) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 85221546786828) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576213) (lf 1107960283043069960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269907) (lf 1008893184392585246) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 774704906270769180) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 738675561106538518) (lf 6376054863) (lf 6376054863)) (node (lf 115457101795695841518534718) (lf 1108004263508508704) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3309873) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160359) (lf 1135007172595253302) (lf 128105521160359) (lf 128105521160359)) (node (lf 15637979273) (lf 7084369475098456277038) (lf 15637979273) (lf 15637979273)) (node (lf 16040911047) (lf 108862053597232) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611119757) (lf 3490139) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664227982) (lf 131954482593904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 9298240000213807661152) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058031) (lf 138004279394384) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 123155503644739) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 918834389742878774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 1130533258238197772) (lf 761939) (lf 761939)) (node (lf 65428660084791) (lf 78068547059726) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 8117414155484147122316) (lf 112163273637964) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 918826693564137502) (lf 4362592311) (lf 4362592311)) (node (lf 106389051217826615441096736) (lf 91269867290656) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3162371) (lf 1098968476817162276) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3473723) (lf 13355835527) (lf 13355835527)) (node (lf 15772000427) (lf 1080971125838446656) (lf 15772000427) (lf 15772000427)) (node (lf 42336231399437) (lf 8265006135112823734324) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 138005219033136) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3162479) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 774706007527227422) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 738675560167014408) (lf 134705007206549) (lf 134705007206549)) (node (lf 7584210993) (lf 1130538760896692312) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782161559) (lf 878296495806578716) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 963882480644571212) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 1130512367651176462) (lf 1728715) (lf 1728715)) (node (lf 974905) (lf 738672807629848598) (lf 974905) (lf 974905))) (node (node (lf 1297071879269629980) (lf 878307491996762156) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 864796144030826654) (lf 918829992770109486) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876163) (lf 130852286480416) (lf 1876163) (lf 1876163)) (node (lf 3440907) (lf 1108015258624950320) (lf 3440907) (lf 3440907)))))))
set_option maxRecDepth 524288 in
private def p31962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f348b7865b041a3f3412a82b305d60b9c34f913908663f428bbc6570a5a1db48bac72722e71e2c7ef5171886a3f428b7c4051f2103be0b4801103c202c407781031ecd1c2632d820d04a6095412f82b31f9a1c247e7516d8cb6083485483571f9e09541598fcd0e131c2420382eaa2d73f843298209083a1fc43fc87f71226221447188ed1146211c2228239046e1d7c15985f70cfe1a047ee86550dd545a604791678072459622d8fd0a1d3082419c90e9012543fe7e980651fae1e5c7e791651f96083432d825f04a60d4487f51659fae3f4c8ad865700ca024c3fc87f7110a238c451884722be1c9c8b1c7891fbd458615c8236a2bf1074104865304721114199850b0ed945761598102a2b73f4c7eb806521ff3f8487f9154a2b324443f78092a2af22848a38236a2ab107432785110889454e3f78090a2a341bc44d514f910a228a8a6c7871fbd452e27d831f02b145263bd8fe0a28f238c42351458af2127a8a1c60b0dd5450686088eea25302047e580831fa6194c03d8f67000600040038009057244a411b81e11092221445184450a1614440c783531fc144fe15d8236a27b182c3a4513b8836189c26e84348a73090411e8538a273114422d85399fa63cec03280930ff222144518f3b00ca10747eb9139088a193c29c51399fae144429ccfe10ed21c9c3c88fde8a6f14dc2bb8538a26f1c9c31d8614a26b137c21a4331883601bc28d912f066205b288fc343223d44ce01b80331e9d44c620e844502d60cc6198889ea25f193c28d8444a25b23d4048836191c61fda1afc35f073e0d8285cc2072171447e104911ea2570acc373512984120ae411b80f5108a449e485880ca24b005c009818aa247082411b9121a1ce024288fc64900da08e2198c90310310cb61988397065944762d085cb0bc541b6042906c832705e42e78534831f064c00f818e8ea3082c02882268e9b04640a946cb8b42154c2f145fd8ea217f43a646c78d9617ec363511b8b4a179a427c907109d446613b82c4a22f18fc11744f589ea1622371c6870dc544561fd83fd04a9444e1fc8358a223184c017510f82320632209c3f70825443644288f6a21704640ac51098232441e05b802e8edf1c9c3a7476b8ed618143b7510587ee1052827c1bd209e162209fc13f220924a65bb85eb8f822de22f4c5eb0ada17a2441c9290726222c441486f921e21ba882c5ad205507760dd81dca207083c13e802ea203193c03290f321ff435404950fd80ca436287dc33b047143e61fa840ea1ef0acc37250f58ca643ce20e8442a1e310740388444a1df0bcc1d950ed841a198430a50eb84120d0c04590e98472439e37487eea1cb0974330807704a1438e047883b9076438648987f090bb242c42e50df8cda08dc86ec6e911dd216e488885aa1a7432c869808ea1b7430445a50d9883a110c86bc08f21ab2264869c9110fdd43463ba8eeea19f1cdc6dd50cd9232230648788c08e5b18543d3872d0b11432e20e82091082226411c875b0889432632a867ca18f2c942608b1ea18b106c21950c3907243064888898a17f15d42c384a0842f081c10b50bb8f4e42ea85ec41b0c3a10ca85dc7290b1142e6182861f0082086285bc7470f6d42d608c8154a16711bc2c7848c91d70fec4754561836a0fb407981e6892b1d0c39f861483e706f40f9448f891e158424a50b18a421fa441550af8fa21f0467047b98b5e1ee20aec7a50f6e1ee439386350c29055e0ab801702b91066105804b0c7a0c74131822c882f10641ca8416a15b1fc43f2c0110fca1f8a855c68d08f142a6106834f04be094a853c61f042d429633190a38e4e0d4c3b650a185f20eca84fc3d507b208ba84ec119032121d64818874a137108c1058059005d4266489881291ff244447f4d919b22363c2c4509791c6225284ac9131075424e393876ca10f046c1d9483f80aa0c940ac47e78fce20fa05fc1c1017d235648188d4904f421c41350918fd620b2847c6870dc142361068254a11704640c5508987ae076a843c91f11c9053e0a7813f005d052609d8149005d421613d82dc83b716b40ed5083884a1132840c4250cce1132834c1bb20d141fe106866704a941f61e68414a0f71ae41565079912220264858808a0ef0f3c20a50758376419a40ac903102923ee48588faa0e71c9c3a448698b4612823f6c7ed10d141c63d287b8a0df244c447506d8cce094a464c91f119122c640e88e68fd71fac458484d922e2132467c8e9119d1fa63f488cca0d7233c4748870a0bf06ec82f50698b62419e1e681dca0cb2254471883ca05b16c4816506390c6243c40f505f8b66417a830c88f122623c282fc3db03b9417613d82d8a0b7181430586e0a0b319743b4505786fe40c282ac20f04220eca829c27b05590f7e1ef90429113222440ec9171039414610d83d1054d413e09081f2a09b1c9c3a6504b8a7e132c276504985e609ec1e883b2a08f0f4c0a1902aa08b07740ec83d302b1410e1788346a0830dec0d648eb837a05dc0f946e992222102373c6e70c061ba242cc7ed10b11f863f088eb0bed21564838854a07f0464017503d837a07d281dc4cf0a0d40e64439037923e209a81ac927105f23a4417491d923e2472819c37d20630f24207502f87a20aa2816c1bb01ce0f5c0ee41db837605140ed502b8376076a23ac475093d) (ReplayFast.packedGroup 6 0x227c4898903111e204c40c913b1fbe3e440fa8f75063e0e1c1c5833302da044c0ac815309fe419a0fac03f022a137c0e28130826b3f4c7eb8f7f0a263f640498f3b04d23f2c106865b04a60d4429b8b2281eb3f4c87f80ab08be3f442308fd704d238640828fcd1f223d9c03590a91f96194c15c91951efe22548a7838707120bf407a8f750232422c0c885cf07ee07d207ac06b083a010c26f913b1fbe465c222889b1132227448989111216204c469880d026604d42a2800d03f203d28cbc50b0a223f8432b9092a29f194c104833306a608ec7f08849229e455244ac65304123d9c035841d112a22344718911108e226411d844522aa0ccc285876b1fc14656035841d0a26078c2229131113a0034485880d01e942a67b38f911fae3f4c70c820d0cb642a41298f7f06a20d3428981e30a6e07bc58751858a721112893c0f7224e22728c1c5ad03b145ce11b82eb10b7216c42050ff9f9e118487f516d8086137c08a843502da22348b4c911102d17ce2f985ed067208e28b2c52d06a6063a8adc31f09f61d3a8a3d1550a7243ee10490fa8d4b1a043524877809e40fa390c6070c1200ba341c41d068644bc3848539a28e228224dc49b092e1622049cfd9012614e2310d0d501290956032915481270954049845523023f5a12ac5ed0c42024c2f982551f96018c8c287f711c6211c8b4823684ab024c32c820d230645b4049c5ed1fa601943418fd30126456c032862122ce023c12a8fcb10ee3f3212acfe100ca17c48b3808f0ff22214451912f1efe42a43bf8fce81273f4c310872104aa3f2c0328fcd012621de2f985ed0fee238c423823705660aec7ee86e38e2a1b8a12ac20d230608347eb8fd300ca022412a472180ca17c42f6916721fa023c3f887f90fee1fbc489888511c624443f188a3108e21dc42f8817088a142c3908fcb22be1c9c7ef862722c91c861069183041a185c8b9867d04a21bb439082b305d63f328b9d1671f9a45cc30b85f30be21c9c3b68333047a0d5c7bf80ef022a3dd427d874f05fa101c1b746219fb6188c7e884510bda3f4c03286210d07196c32b8fcb1fc2456c8b390d28c4301947ed86231fa218847ef845b1fae02543fc8885114645547f087270be217b43fc87f7110a238c4518847088a457c28585130d063f2a476c5790bcd17de48988ed0bed464e1068252a32344ec8c7d0e10119463687f8fcea317228436d88e312094626280831f0e9d45f61a99180800b019420e8513088a226444f891112061fbc40c808d000a05b229ccfd90a7211547eb917d230145a68b482b30cb23f3415d86e31fb9461e104806321f7194487d40958126000404a517d88aa3f5c8c38fcb00c646143f88913111e1e5c7e79177a2ee45f28c3c659041a45b48c1cfcf04be45d61a88252a2df106c01c8434a2d31c548c38fdca2b3142c2898f7f213b066484e46d58e2a195437245f58e2a423a29ccfd90daa17d212ac0930ff22214451915904a614e412a5159a2aa3f8432d841d0c5a0d5c7bf8513088a192c7ee87150d0e432411e86e4a2670a143624721880e3f3236acfd30c5a45bc7e791691f961b540188039006a44cc8b38fd11eea3f5c211849d087a14048b146d58ca608240329159046e0acc20e808f21fa1fc43fc87ef1226221448888ed1146432c7f0865722be182c39085f70daa3f748b8c7150dc945660329159108145a6032841d041a196c854825f1efe094c1a88fe1225e1df444c8fd712221fbc8b4516f80ca1e5c7eb9167011e1fe43fb87ef110a238c48888a3108e45bc7e5865321963f8432b917522bd45be03287971fae459c04787f711c6217c43b87f11226223c20e862d041a196c8b7833306d609541598fcd05ce0bac14286ed08b63f44219847b0d8a1a1c37f8fdca2df45bc7e69167083a45c2341c76d06ae3dfa2facfd91fb61a0c22a8fd723063f2c031916d1f9e46143f88913111e17d42288fd1083600e421a84332276137c8bb84d509123f7c7ba8fe11e9e0c7c1a1804f1efe0664885518785763f328bbc41b22ed4616047803922f917d603182090fe21fdc48988e3111e211c11c85f50ca23f842288fd122ef00e421a913b09be45dc7ef831f1ee9460e22a8fd70cb208348b68fcf04be094c1a891818efa3f828bfc81d105145f62288fd0a1c34384447517b83a6056a8bcc039227545de01c8435227613547ef862f0edd45b622a90ff8f2e3f5a341cfdb1fb23f4c20e806521fe459c04787f90fee221447188a3108e1a0c19987091f9645b47e78351069e3f848978f7ea2db01947ec9167011e1fe444288a3083a45b47bf912f0fee238c34188770fe2244c4478fe11fb20ccc20e8fcd22e31e2c2038fdf06de18bc39382fd0e9e135427b9170a2db01948b3808f0fee238c423868306661c247e5885f22da45be3bf8fe0a2d71bb433e47098412194c11c468380ca459c04787f711c6217c3fc88851146107404486831efe44bc7f087091f96194c22291398a161daa341c7f711c6217c3f88913111e1fbc48891391f9e067c341916b1f961a1632d90a88d071fdc471885f108e1fe444288a30fe2244c3f188ed083a385c32b916d0a5a3f2c3b681910412194c87a8721022617dc22282371f9a004434086830d0a16fc15c84b9115e044448b80c10ffa02d289cc41d22ee3f8432790cb1f96)) (q (ReplayFast.packedGroup 6 0x3be7e68209000a191c28580ef0e1208dc199875b0576451c7f040ef82623f5c22e8fd1000a18743238e1b1c2e1dec21940ed84120014323841d026223c4477891312221f8c40b8841113200440b4823b088603b415980ef00e63d9a0fad13f000a04c403b825d11ee3f848c48131227e069c12e807711ee3f841068f75000a3f4c3238e1d1c321dd47ef845d1fa2138c7bf81150a3644c41988333049a0e1c1c483c906260fd41d98f91059207d2271c0050262097403b88f71fc21dd47ef81a7041a3f4c70e8e19069e09341298387071219841e4831307ea3f741d982c91ece12dc5c8875916c110d63cc8fd68867010c20e88431092244c442888f114610cc21a84450886138c26c85bf08de15ac3fe8520a3334504336519786a20e228cac20d06a2199412751898f023f5a47bc20d11ed451e8a38fdc917f245c45f51358836187489a517d91121032865d0cb1fad3f6e20e8fdaa2ef19941a8909289fb021484044f589fa13d28bac4e722e7106c21a51678dee19b211cc2090471455e104914f0586455a098c1311f99451e002865d228d44fe00287951f9d04c609890cb8f26001279dc20d1e7541b601a80909fb7144c2224f4f841244fa466c56b0ffb233448788da826304c47eb87fd000a14a48a44f3b869e41b23fec13122ca1ff244fc64911a51ff67f08663021e1fde03f9082889b187432186fb0cd904c67eb8f3b1fa601940028647083a3d3c4098fcf02623f2c7e987fd1e7611347ed8f7f012a019400286470fee1fbc4718911108e432c38488d31fc20ccc7b3889f070e0e240f59163879210527edc8131f9e04c47e58fd31e7600143358467000a01943418fe11fb63dd48a687270c7646227edc0650d063f8401a80910fee238c423870906661daa098c0051fa6191c20e8f3b00ca04c47a7c50b0c42111247bc66522e904c64098fcf1fa63cec002866b11ee04c47bf48f790263f3c7e98f3b00ca1074310912f1fc20d443b547fd9e7601940028647083a385c3108445088616fc04a87f10ff21fdc489888511c61f8c47b88471e9e3f2c104823711a60aec15a88131f9e06940cf8f751efe00d408a81110022030423984b9016a22bc48b87fc9e9f0014323841d088a142c4098fcf033e3dfc28d8fe10cca0d447a790930cda186c7ef4f4f8e1e0012409c79500091136002866b04de458c7bf808110261094333852b0899204e002866b04e6458c7bf826f1e763f4c098c46700ca0014323841d069e067c0408621088a142c0c8818f004a005c0898119023e07847ba803501221fc43fc87f312262214485881311ee20d47c881310ab6174c20582028263001470e8e1909aa13dc21b813102663f7c0e181c505fa186c7a783850cda03a41fb870707963f6c14f83b2a2c70014335826f22c61094042866722ca3f84294844ca2cb1dec00251639e760184002866b04e609bc7e9841d0c8e188489784451fc2142c3328351228d44363fc910d0cd9458688687f8a28f424c8a651298e0e19b247cc91311f1202e488880a9203242c48050ff851e188c24486a490b7216c1744fd985660ba244fc19f22c921e60128102868708248b94093923e21e41c940059fb2024c00290ff00fe3d9c03c8f3b01063dfc0428fcb00ba3f3422a8fd7113e02541a187f10fee3f8448988e3111e211c46985ed22ed43fe0418079010a3cec02e807f1ece3f2c7e78f7f06723f3444fc209057202548738234800b024c7ec8fd3000a01dc7e580731ece3f3415c865300ea3dfc7c88461232a3f5a07ac4df008604ca002cfd90126227c79d80f51f963f4c3299147000a3f3403d8f6700ba234c42089110fde023c8b391291fad234e1049160800b03d47bf8fcb113e017487f8fd30ca610747eb8513088a226448888d30fde3cec002808d068600d47f08f7522fa3e4287fd0ff1e76459c07a80871efe451c7e98fcb0ca6107402e808d0ff21fdc44288e31146211c8b18444a1ff3cec8b3805d01221fe43fb888511c6228c42390fea30b1c9c3b3516380ba1c240b280fd15f943fe02e8f7f1fa610748978fe10cae03d47e5865321fd451e7e980f51f96194c79d889f083a01748a3819f02f606647eb8f75006a02343fc8885114611148cb9162a28f3f4c07a8fcb0ca63cec44f841d00ba3dfc8a38fd70a26111444c891111a63e440d5918122fb3f5c2ed85450f1213547ef862f063e1dba8a3d167011a06947ba91671efe194c20e87f10ff21fdc489888511c6223c4518847225e11147f0850b0cae1c2419990931fbe116c8a38fd0a1ff082411b915f1f9a0acc15d860b1fba19ec372489fa1fe227a833c51320cd456631691518d0e1c54362514f8c9612dc879489f913e01ec0875067883a419a44fc89f1fa5451e31384e70869227e7bf8f3b1f9e017444f90a98ca643a2833c653230a225244fc0f51f95225619c870881eb01f4087409381263cec7ec845901e92066106906c901b01c48a344ff87960a9a0fac1e31ecd04d62e685e681eb3f640498f3b1fa643fc22f8fd108c23f5c13480ab01ea04d43428fcb0ca601c47a7803f083a45f41c38389079207d418f91591fbe11148a8913a83eb3e447a78e191eea075c0e28ae8826b3f640498f3b1fa643fc22f8fd101ea3d3c01f80a3015611847eb8269083a38647bf806f0a2604d432984451136) (ReplayFast.packedGroup 6 0x21cc8d28203038607848d48f79032e1d328d4c0450c56468418291a7912e1f9c10c474d8e9a422c17e833306dd0676022862b20de42548d0917304323de426a82fd033a442a158d0092036469c7f782b10d0a118a8d3cfff1fae3d9c8118459201946962028204a3473ffc022862b0516085c41e9097218a121480d4b1984263ffc02380a1013e3d64155828b1631468626f9172833b065c0ce919ca33f0c14801519da0060c147bc519b8542089a8a3c45308b24024811914720354636388901aa313196c3199183a326094411687e30455460631f822ca2cb18fc115515fa12a0da410c51578f0e40a28a7c045043145363c99020a2971e5480151498f3240828a3c649020a3d647ee87111ffd44fe80d90091ede3f5c7ff51378f32400a1a4c04522e6086426a83489faf19247eb51318f1a40a2897c44f2012406c37c8fcc895321b41a344a3894615c425451298ca601c415d84af1c31434e02190d2a23b1aec38c511785a619848464435823210d4887491f85a6247a7eecfdd1efd445608a8168a1ff01bc7ed50f586f2103a14fc29f0d1602e245ac03f090a22d27efc84f101d22d626288b7116a41bc8608fdea1d701ac44782bd224d43961798326a1bf0af436d42838a0210f205cc0b9050541e631180b3007e0a3c06690792189437632a862d0e2a19f286dc4832179434e26f8430a19707240e582caa16f0e640ee4f6780d23d9a7ebc89f0e223f5a0b0c1610fc942ce2d1849ea1571a1c46e4f7f807e3dfa853c62722e54296830842e8a7308e429c8444a08b2bf48228b24a13f0f34815508f87ee07ba83fc6572309419e2f690c4a09b22e44485049906215aa822c5cd03e138567098e150b113f8624290c49fbf43142f690f29fbb41847e64fd7a1ba3f3224bc0bb092e204a7e9cfcd0c3a010c478906f22e53f4632390f2913f01a444f4fcf8c9208da7e6c61d0cd93f2e323871121e6436c2634f918a721c227bfc48521790c8e19185029c33386440b4f7581a200ba7b3ce170ca60ae470c4e1d8b9a40f270dc655211d38664518313046d247e3308250922f2dcc58881f715e9244e038915e92231944869490f80c243aa485c063224524260dd90448477192411d49078c3244a2481c64b22ad23a6038906691c7017c44f48e18dea43fa46fc06311a517ce03685f291bb108c89b468380e21a0a46dc41d225d2256038889491b3081c85348c58f4a42da445c4bd216507360d981cc83cf06d40f347af8f3a1eba10ac207042908661038218839f06cc0e741d183660742217c41b085d10c620d843087bf0d9c1ef41e9836a07a20f2c1b503c908d61048234888b10742224237841208da3dfc79f0f7d110620e8440888f107422341179116045a401c88b100520c64458830904b222c412487d91d221f23ffc8e90ffd20064748800915b23a4462488591d222b23fcc8850ff1228647188a08fbf241c3ef48ab920e22aa392c90f0e49218e487886290f7245c43d4805922e2012453c917114d21fe48f887e8ff7247c3fd486b923e21aa41bc903106d22e648588b8906b242c41a48079226201a008c91100211c9648487248ad723842b548d791b615aa440c8dd0ad521fe46b856a90fb237c2b5487b91b215aa1c9c8810725204643e8392901f21fc1c9480590f60e4a08bc811022d1ffe4078116816b1ffc05a47fb8ff602d2401c8050169200640180b48fbf200405a40118fbe004270bc65300e212c487948998376460a447c06b229d151e2a3911c8e1301c43844849841a4452420c20b222d205e03890f49027109c85547b98f4a1ee22b0c5c70ac11ff6105909e824706fc091472f8f4e1cba141c20f050509461068250849f08341274479884e11e20ebc1bb03ad07660dd81d883bf06ec0ef422f841608ba116c20b045908a610582288457082c115424d841a093221ec42308791a463d486908f6f1e943db47b58f4a1ed23d9c7a50f650bee10882fa844f082c11341f1837a07c20f7c1bd03dd1eee3d287ba8d0b020434240ed810a41fa002c0051fa603b403887fd1f950e261c383c9071114be0b7802e800b04c400284571fad10d607c802e8563097479d4005856200143cc87810f1a3f3c7f08fdf0a5e4292158c00510263f3c0988f7f056201bc7e9845708690ac6409884085570aac1cc82b09027204c09888171fae3dfc03784571fa5204e098881710263f5a40bc131102e094c8c048179efe3f2c40b90ca859715ac1c982cb11bd205e03688169083205c8c64823808644d240bc1311027115c07647fd826200144098fcf04a645223f1c3f92091138e42e82ea8887208c1c982cb91d222020fac25d00ee0834872866105960b440fa4433850a03221a4c2fd02b103b600280ed0f263f5a129c07704ba23da076c0ed000a204c7e791651fc2094c8a64313910a2122129c1310346012427d831f0e4e452c0ab904d22b600b401583db0b6617e42fd815c83eb094c077c349076503b600287931fae07d47e58f75000a3f4c0778f7f229a3f343418fe1022a0014323841d026211743938fd10c3a010c076833304763f7432e876d0a160c4a11dc209086503b6002861d0c8e03b411d40ef9eea057c077443385761bec86f4331a1ba19b2077c1311f9a3f5c0028647083a11747e8861d01de0c4e22288a111c623d411dc70f0cd9))) (q (q (ReplayFast.packedGroup 6 0x436601c8090a04f0d8447a82cf0c8e19b43cc86ed20421b9427d85fb8c1617ec3a742cf859e06748f08f42859f409c167902321b23f9430f864322cd4776019912f80be023a86cd1dd204247a41b088f5030a3d6481382cf2046190c0ce8f4320364364897900ca3bb47a43f786e9204e06747a191dd1fde018c7a78ffea3bb47748f4836111ea409c16790230c863f3433690090c2e186c3cc80592052400c18e825704593cee12b8f3aa3d3067404a8f42a3cb00cc04751dd859e408c81386fb1ffd473e01986430df246de886808ea1bf149c2928588830b06747a182cf204606147f2861f204e190c7ff86fb23c53dbe23d90c4830b47940ce8f43030a3dbc02f808f030a3dbc81382cf2046190c3f7836111fe23d47ff86fb0cda17bc8e790de830b01448db900d084a082c03f80b7005e477481382cf2046190c0ce8f4320363ffc38c86f9012a0d8447a8fcd201247a403080631f123fbc3338185210547a681382cf20461be4321819d1e8602541b088f51f9a40243f786e91e9e3fbc333908323d206162278185204220643cc8257200547a60ce8fc52106113c2699021035614d42ec85cb17414776028820b23ca46dc8068425204e0b3c8118643033a3d0c8f48f6f016e01fc01781191f120184047836111ea406c37c8fcd0cda402430d91dd205147a602891e51ffe06747a1805f204e0b3c81186430df60af404787f306c2217447a82e91f9a19b414290090c3621041929028a3cf113c81051e5a04e0b3c811819d1e8600e480480371fca406c37c80351ef200c432191dd2052186c8f1c66d23c323d48efc3610129477631f8501064a474621e80e3045d46de81382cf2046190c0ce8f43087e01948db90f321fa22740188037007200d445c8fe520123de431f901b0df244dc262861b08f611a481484fb0879470e3c69020a08b140482251378c861be42579136a37318ac8d042cfa04e0b3c8068fff23723fbc894901aa373470c8049027059e4034325819d1e86474478f8f1b00fa476c7f280372371476e02c8848a387409c167900d0c9606747a18039237343f48dbc4af203521de8b990c50b2a132c24888ab11010b3e8e89027033a3d0c78f8f1b00fe406c167800100c2018c7c48fef012a1fc4228906f201221dc7f2884900a201547ac91b91ef121de80d820d00fe10947f091b71eb23de405b8876859f409c7ff819d1e860b3c7bc803501161fbc3748f4f1fde1fc483791d1203601fc78f8f1b08a240248dc8f59236e3f940288848a36f06747a180350c5646848db42cf833a3d0c16780392313114480442cf9ffe409c8e8901b00fe10940ce8f43011e1fc43f787f320de1ba442e88b91e9e3fbc10691891eb202dc02782cf005e04647c45189a312015402b8fe51fc240228c4cf1f1e3611448048fe11fca212612d9188859f057c8138fff1e9e3fbc10691d100fe196421280b7009e0b3c8468251005e0bdc12f835d1092040a7a7c64d1e9d0b3e0278fff204e474480d87011e3e3c6c15982e905d60a1420091db1f8a101480191dd059e470a8eec1d3009e02dc03f842520aa00bc08d8137027a0ecc16483630709476e05b901b01d211ec2648fc50bb246da8e8d1d11edd476614580cca3af06747a18031006e00d47f28f7923ab099431991d3863608b28e8c19d1e86409c8e880392012474c3f78094a3a743044478451201947460ce8f43204e017c8e687ef2182223c8e8900ca3930c1c8e451d1833a3d0c02f8fff239a409c8e887f31172115480d90210e02175c26351d1a04e473e259901aa39b06740478f42a39718ac86251bd8c9a00cc8de51c98c5208627f0c62b1fc1471e31384e7238b463c8b951c39fde193411b51c18f2e40828dfc5a520e146f61619122a377192c25790fca37306747a191af236a40328dbc455204146d680d8455090a434c8105175a2ea40a28d9c081231146c63338250a35f192c86cc065006612bc86c519b80be435c4474fcb8632466a0cec19d235e06747e5864723613f2e0ce8fcb236311848114fcb833a117480d8fcb20114666388866ca26f46648794fcb9ffe1c447ee8f591f9a23bc860913721e601ac7e551af88ae40328d6c03d0516085a8d5c043228f0c1410c513f80da0ce411c513789623f2e0828f6e9633230446b47e38c7a08b23a6c2f307f20d720cecf1f1e3640840ce8fe500961d3403c91372356408c89f8fef10322c6433382510fc63f2a58cd1ab204644dc0ce8fe50096408458c822ca27f1d3422991ab2046451c89f51ab88b21d3281dc14b207546960b98122a26f06747f28267204640841319136a347099c0258077231144c6319822aa08b44c4810474d8e9a406a7e5c22b163318f4898474da01a1d3480480ab015a026c0ce8fe500963ffc78f8f1b08c646247f78f671ede04147ac84a3090a2c723a6c45f204606747f290210f1a40a43cc8419200506767ff819d0e9a041480d8f59007a0a2c229900d08be408c30f871111b2191c439d09511e219b23a6d01b1ede0674810874d0bb23f123a6c74d00d6114c806474d9ffe114c22f900d204612c47e5419d8156406c810819d1f120ac40828f6f1f8a078c2ec80ad20890ac680482131ffe3d6415584a305161214599419da01240847ff80751632468c7ac81051ede3f1480d85d90562400c202819d1066) (ReplayFast.packedGroup 6 0x3c7c78d82b305aa0b347e782371ffe408c2f691ad08aa114410b82191eb24084804828505fa02dc90890c522e63de423d84d5009e03a40e9908713a5072e18c900d03960b3c900891f1fde194c0ce8f4301923f9401b806301d61b3478c8f1d21fa023c3f887ef20de425437490c1042e08643848237088a0ef417883e704ee16fc1c9880510a60b1417191eb2046116c80d9009095643148b98481099621f218cd00d03960b3c900891f1fde194c0ce8f4301923f9401b80631e323c74810808f0fe21fbc84a86e92182085c10c8709046e43fc1de82f107ce09dc408886f06d20d1a0e5c0c91fca187c811862b2012406c22d9021059e480448f8fef0ca606747a1803700c643f404784ad09561fbc37490c10e1208dc2228fdb05660f9c286819d1e860b3c900891f1fde018c0648fe5006e023c3f988352042406c2eb81cb0bd230647e2840b1ffd072e9008f8900f603ac78c8f1d0802047c7ac8fc5040608140f481cb2091047e90080b702063f140f082028193136c0ce8f43059e480448f8fef00c60324806865f2106047c7bc91ff20520c64811861b09ca113c2a885492012406c01c918f033a3d0c01c852b1f12192416780631e3e3c6c7bf90c51eb211ec40990e921be400c0ea831b02ad139608f8f7923fe40a40ce8f43059e480448f8fef00c6032480683192386408a18cc19d1e86114422a9009204200e48c8411f89b6032480682cf0cbe4804841850b033a3d0c48f8fef00c600d408f90090632408c22a901b2042024426f87f511aa175c2a24319833a3d0c01a82cf2402247c7f780630c92187409090210aa2153480d8091218e4432090c03520da438489a411f8192403402c863f08a2113c116902320421e34814831d23cd032626d82cf2402247c7f7819d1e860324811863309ca3de401a811f0242429c18e831920524324115917516364024211909b220602dc1565175833a3d0c01a915780c6463a864c19d1e8600d40318059238e4022853c0c9204618cc1168051033a0442347c0510221048608f819d1e8613947bc80350192408c31982cf0caa480448f8fef0ca6136c10580631e3e3c6c00b822d06220c7418c902902423e2404887f10fde41bc8608b1b21fe402422d9020824300b401281210e5e185434783b305aa07ac081411f833a3d0c2728f79006a03248118633059e480448f8fef0ca6136c0318f1f1e3647bc048890b0fe20acc84c90a7004a005c089811f020608b411581eb05fa0f4486450a7859e480448f8fef0ca606747a1806309ca3de401a900301221fbc86084450a161ba4384833323de136c0c88fc5035e156480d8fff082e17742028c189637139c85344e58192408c16784db033a3d0c900891f1fde018c02a91ff23aa40a480191ef02322c6c3f784e5012114e628583330a712c6e08c82cf2402247c7f78653033a3d0c03186e921821c2422283330a1606440cd8791204103260ce8f43059e480448f8fef00c6452c0648f7900aa47fc18d9029045a186c31f9009007202443f8878d20de40848b981a50e762c6a064d14b059e480448f8fef0ca610740ce8f4300c600d404887f10fde430440b844501920c748ab40c98b7e06747a1803520de45d41679201123e3fbc03180eb0d9a3c6478e822d00b201448048f590c3a45cc7bf80c90996003490c50c99f8a0ecc097829b038a3d62272c039006640247ac80b72135136e900807b00fe40340ce8f432192408c8f782cf123e3fbc3298f8900c6406c90d831b1ef200d404887ef0dd208dc08a870907ce06747a1806306363de401a80910fde430440b84ad0fe2426418e902905fa04cc26d84e4a4370674900807f2192004c116863f08cd13960ce8f430ca610740318209240203ac16786cd1e323c7417e831b063a3de481480350c3602443f887ef06c242643f286e9218223d40998237102e4664272827909560b1442c856aa43341bc0318209007218743f29173218a11cc2ca84b90fd622028f7c2cf2402247c7f786531f1206747a1806323dd43261679201123e3fbc03f900d0ca601ec7c4819d1e86018c86491efa1d2400a864c0130c6608ac142920100f63e2411682fd059e247c7f7807f201a194c0ce8f4300c63c6478e91d7240e0c747bc9029022a4324376901b1ffe02448f787f10fde1fcc25684ab21321ba442e8133025e1c2411b82ed09ca136c1dd833f06820ad4165491f80fa247a4e9c04f13a6056c82a8f748583182c3a742bf8c3e00dc324805f0fe21fbc84a86e911b208644718fcf04720bc41de82bf0582485e049884b052d485617e9213834a055a908c0352341483e2959082a0d741ac290520da242227a905c6290612022c904c83b0431481e02a91d4869318ac1a452058b9e40f2901c25b045948060ce810e85f71cac17d517b809e108c280802f087a035c0ad49d3809e45ea094c63f00b2460a064d06f033a3d0c0199175100e08a4116828500b20324804841b0c3a45cc096812913a61f928bac6170c7e18f48ba9008a3ff015431e8325045947f65c684bd174147ee01c91f9811e0d8447a91f78e1e3f328f3d0030f32479a8fac61f235947ce31f80590879204e05d8812a3e319ac38f51ef833a3d0c8eb808f0fe622e426385dd1f894526841852b229145362a8914ca3db217417451eb8c8e00dc8b3c61f236d)) (q (ReplayFast.packedGroup 6 0x1354862847b0fe620d490080b701d2070c08a8fc482c3066c0cf919c822b156c0c685d303c20802076c015203606747a180390c5641bc862847d212a086429e82070836033c335920101d63c6408981190fca3de43fd8305163624343cd4011a012039c806819d1e8600e400a80c90cf6033c167865524023c7c105825b04ca47347f790030fde1fcc32986e9218220d489f8237047243cc2228f8905660ad415b83330a161b94219860d0d1a07840f581ed1f8a101410181ff0ba600447ac8051016e00bc0b7904f203611942ad84c1097a16a45c140118a160054064825b1fde099480186e9019e194c11c8335066644fc7c48209041606747a1803908363c6478e81c503923de41c9805502320644017819b01624084008850d0ffd039e0ce8f430072005406782cf0caa4804212807f08aa4734841902120361fc43f7850b20de42543749169227640a40738fe501da3e2408a8f59090a46d42188f7909aa015419281190bfa417c0ad4115802a032412d8fef041606747a18039019e480402880b7005e04640c18f790206468415985ed046d03b600a80c904ca400c12d8fef041606747a180390836033c90085f3067245b4862816d1ef212140898055220e3d62073c19d1e8600e4810913b20520054064867b0cf20b3c315821922e60bf426a905b0e9d033e16780150caa0324900819d1e860174030806300ca3e247f7900d05a6096c07684511fca420c166901b02fe02dc1584015859e06747a1902303963f9400a805d00c2018c0328f891fde403479d86612292400a00acfff002a403481180cf1ef2406c167865f240201fc0ce8f43006a47343f8906f21061c44073844f0aa21534804861d218a47c48fe40e7a046005480680cf1ef2406c38881cb1fca0b3c32f920100fe06747a18035239a0d8447a87f310ba1fbc8b486e90fe2420c28580c9204211ac3c6879900b240a48018257063a3fbc42082090c923f3c11c82850cda0acc19982ed0be210041c280e71f1204540b587e503c202c408140e782e6426c05b8110819f408c8a580cf03963f9402a9023019206747a1825706363fbc7ff864902c223bc47988f50dd221741b0823906660e14200870f239a00e4073416182c20d848f44161a04603240e58fe504ae3fbc3248fff0636033c02a884710be08e4199838508021c3c7e680e7a012210414282ec819f408c00a900d059e197c900807f229a420a00ac19d1e8610fc00a8031007200d401990091ef23d6406780e7034a11a2073c1cb1fca18fc81180cf02c20c6c07391f282c313e482240cf83963f9431f9023019248040ce90030f1e40a4192850123e6039c138807d019d039e11780e702ad033e05b863f0846082c01781390276474200ac19d2046191c20e81cb1fca032490082cf239a1fc43f787f30dd243048b4885d088a00540af90ff2042033c7e78fef00fa0b4c12b836f1ffe400c199878f205218f40b081a91f8a01541928405045e0a141734161a40205840f0911502d23de4089827882c324fc0818b01016205821b7c07d222d09e627d883e819f072c7f2902301923f140678fef04ae452a067d0230c8e47343f790c1088a005428b86e921e616fc1b088f50fe620d43f88807083a480407582cf0d9a3c6478e82090e120f9c19f816502c6004423982791ffe048486580ce824311cc4018801116615ac1c984b90baa100c10140159f8a48048118647033a3d0c0e58fe5239a1fbc86084450a163e2437480151fde1c241998fcf056610cc0f0807b0fe2201c84c87f3106a0d8447a836f200642747bc8fff09b63d6427280b70322426c0cf900902424082272c6e91f9e0ad47c486472182111428587090666480403d9003213a3de41f3820921e610740758f190226004423988031002231c438901b068e1c448cc82f11f9a186c0978133038e14fc26584e889b70714067443380f621e40ca40cfa046191c0e58fe503fe080417282e10cda3f34067861b2012150423d9029204213dc8f9436f833a03241b28270802b480403d81cb1fca47343fa88750fe620d43f8880701920b3c88b82d304ae3ffc80184db1ef200540128181020500560e58fe5033a408c3c790290c7a0ccc900807b087e3f14202836f05fa00547ac80b72136119a00ac405038a07fc0f08103002a02c4219822e89b7072c7f290230192095c801878f205218f4167920105a6198403d820b00aa0c9408c9027045e1874804842322f6140488182ad07ae056a240c61f006e1fc43f790950dd2236410c8fcf077a09dc08f4319806e438c8fa41cb833a3d0c0e5900d00ca408c7ff918d23d5072e10980c924020b3c0ce865f00fe420c0e58f59016e09cc137911705a60b341a681030b9e07ca166d11705a6062408141cba0460b3c900807f033a3d0c01b821301923ffc8fa827304de20f488b8361069e023c0308f88823f19240318fcf023e08e2064c0c91ffd047e17883e7058a215440740c9833a3d0c1679201123e3fbc03180c91fca00dc04787f1212a072c08f8f59235a47d431591892045047e166819d1e860b3c900891f1fde018c0648fe5006e023c1b088f50fe620d40e5807f20363f1416a902308aa40842ec840b023d0b56324861f23310b360ce8f43059e480448f8fef00c603247f28037011e1fbc37487f1212a41bc0e5807f084a) (ReplayFast.packedGroup 6 0x3c041338d21011e1fbc25cc6e911a608dc8ae8d8a88ff39142128ecb00e2194c2118eb1007e33b41d681b103760e8c30e91d5212e22848b990c51efe43cc222859508fe132c2df887b115e12e407582b905ae260c06389faa3ab194c47a91991dc146de2c381bf0aea0704106802f084610942ff84a7236e35747588ecb007e4754711822b04b2096c6908f0100ca191c8fc51d588463ac41458a03090a3b828e8c4231d6218ac145803f084a3b2c4e68261238234828e6c4251d9623644e6883d015a0d8469091c380ca023a8dbc5750b0e108c2538cf10aea161c21184a7051a280c8db8d49090635428dbc423236d4706032811499e317fc212842319e20a3c50191b78912121c7524cf19a92353469c86230456096412d8cf11ab200e40328707236b191c8db519f9ac2357430c839b075a0ab469f81bf0746070469d82d9057646441468d39041600bc2128d4d233b01c411d5191837e07044fd89f9005d46361468d38918b16ac1ea88c48253199c042812884530c741145189818e073a359c23d06f609c2110c67b04de082c01782210c291aa635486b30c2945ee25e858f018e073c1589148a2eb417c0279020a2d30c94824514d85020b728a5c423084e127a8a4c58f092144fe35886a70c2944d63a087450c2906261fd85cf031207ca88bc6050bf21d3a88ac3fb02ee07ba887c5cf02f207c2886c5cf02f207ca883c3fb030e07ba87ac5bb0b7a2fc2865c93103f62572864c6050c0e18243a7813f005d431e11e82daa14f08f41c5508b81fe043a810c5b3204141161dc82e1208908fe1cc8395047d41a62d983db0f6d416e05481109e3f16cc78f50498c7a08ba813c5b3204d0b7e1bd824304d50b6e16f83a105b505160a28898859b0f4c166504584ee0a5a81fc6b7093d40d6265887ea063169c2f350298eae274a813c1432041408e070905ea0430f6c815501b81c20762416c8ab105940361bc8416a0131cf41865003879a06727ffc3cf20e13e0e2e483f10ec23e0a7f7c07d04990b360a181d6858b03cc16282cd09713f961e184030e7a209448d8f2a9f8b1edc83882c18c6a0b043624f89869e02048454f8382ca1efc81a81e89ef30b1442bc82f10ad3d661be84169e8718f431c87ba9e7b03848344f3b84ee0b8c14b4f2d8d4e0572795c6a10b361eba78fc3db20e13c761ed81da9e330dec135449188de12424e9c4cb0a7e148249fc5cb0bcd1ad612491128d571ad43558614921b0f2c20a48b386ee103a441c37f082d204e1eb80df03ae04dc0a080970152440c409468d87b21a3243ec0db01a600ba43cc579094921d63f688c690e3038c088485f87d2170c0b2875b03d20d1c429c86f105508fe11f885290b301f416e483b87ae20ea268c4d10245214e07f82d6907f2094463483b8b4e09e2409c0df03ae0ab415381410c7208b2408c21b0651203e1e5847c8ff71ae415682a90f6a036c3f1479b81be417a2f2c5cb0a9e179239ac46f0971052e0a5832a8e4b01cc081468d8b4a19fe35c90708cf3424425c45f38f3e1d8426dc2f109b517c61e7847c86e30ff41b8451981e6171c3cf86d7097222bc45987eb10f620c449281e90a321efa2eac6930921156e3e08ba882a3054481544f190fa249a272c8c109d1136e44187be88fb0fd420a44738b4e427a201c3bd0b2a031c1c2c12d03a10dc60808e1c86830e0c20b42cf82020b72127c65b049d0b3642c88b2856322ac410427981be077210ac3f304030dc481841ff80aa089a0eac23d05ad072e31982288393169c83a41c78b4e07720cec3f321e9060e0c1819d00e201bc795419d83063cf40368f2c8307018403180651f0505a6031816882e718ac8d6416d832e443a0b5c633009608aa073d1ab019f20ec04a40c9809e056c0dd81d50b11005603d903e802347a400a801108a240340649201033a3d0c3f786e9019e00dc01a803323ae3f947bc8f592006096c05b8fef112a3e2403d81192135033e00a801108a240343f786e902d61fcc41a90c10fe2425480d845b2042033c06492011e323c747ff80e72006097c1328fef1fca194c38488171fb608dc22283330b7e12ac7c4850b0a1a01ec219909d03c23de47e285d90406080417081c7042a21ec43683de82d7033c90082cf05660b4c7f780ed8ca608da073c0150022116c8e040b5917a13c2008cfff033a3d0c804803908360054064867b019e0b3c32a920101d63c6478e80e7201a004403e807b1fde3e24104865302d61fc43f7906f212a1ba486088950e1208dc40b84452006058c19f82b3056a145c13287e50dca3f94239867f203618ac2fb8fe122e6086439a87250169004680480e7201a06747a18039002a032433d80cf24020b3c78c8f1d00223f9431580ed1f1205ac3f887ef20de425437490c1218a45cc10b82190b2a0ef4143901b08fa05b47f786530e12205c222834105e216fc26582ca82db0b4c373416b819e4732076d201033a3d0c0679009007200447f2862b022a3d6405b80e7201a0b3c07682cd0a163fbc0b4c65302c3435c2224115a1c646b2076c0111fca4024073819d08ca030431580e7201a06747a18039019e0054064808f0fe21fbc84a86e9042e086414380ed02c2064419981150e12013c7f78f7904be467a08ac19d1e8600e431580cf011e1fc484a821902c2085c142906f22e6)))) (q (q (q (ReplayFast.packedGroup 6 0x225c3fc87e723923954047806300c23e2254bce0d03762a5c41e821923920bf49098e54952f425c8c848af9cee383472d839b0aea0ea42c180491b32142419784e70612028460442898512399a148c1bf038218448884289844639ac6748d3f018a0eb40df81b10736070473188af005e082c10686010c1e0a9c7068e2b007a187c3248a97153e19b447888ef11ea42543748361042e0864148828908ba113c6828e5f235e477408f4de189f213dc6cc83091ced2a7e06282231cd607040df88af005e1804307839b075a082c153820d1c56192454b8e631cd61be41058e0d041a38ac69f803d19d206c422e8d0500c6023c08580eb09012a5e7318d3f0b0e15d472d84a11fba1bb436248af9cc6088c7358d3f0b0e06ec2ba81bd0846396c2508485131626c43868f7f112222e42428de10bc307e426442239a7e161c0df85750382088c457802f0846396c73184a1090a178473389dd88c204422f0c53d1cc615f42ba85e10bae2a5a457c8af1cce0e6c1d6820b054e183c10680c50c5a34fc2c383a30aea398c22d8e5b0942121436287151ce60b645118a9f0dae2a32457cd3f0416383401e839b075a0a9c307820d018a18b44ee867b0d8a42fc457845f1cbe3414032916b22a527764ee8d052382116472f51d1937a07dc53b51c193ba341469f820b1c1a00f48b5888d08be396c8c8cfe11cc545ae1068e2b00e2194c0df81bd0dd2430487f84451b86142c0ca90d386661c224eecd3f0416383401e820d1c560e6c1d682a70376022403189cb12f2031c4ee810b217e11448c88e5e8e4306fc0e08720976f18b45db90dd1ce52ede257916b116910e630186c88447088c73384391cb634fc5db8d051cc612148e08d99233e434a8e0c03100aa38348cf8fe09f13370c7c48e2a976f10e472d82231cce01246cc84df0b0615d42828d3f1cc642fc24280a11841088e21c80c51a7e0eb41cd82230092015468282a7176e47347394bb78c5a161c2ba87150d0e128436242238872396c01880c50c5a34fc0dd8d9923821c54343845508c2397c73190bf1a0a016c03284850d8a023c111821d0fe2301c5db906f025a10c28e0cd3f1ce647040258d05239b398c8d784551cbd470621c846100b510e60628d3f075a0e6c02c82a7087145460df83a3075206f40c68195033e0d6a21cc04d1a0a18b421c84511cc6397c8d791511ce511fe23f883ca0f3475416990791c8946de030808a818b03140518110a36b02cc066519f912e1fe404a51918ca6284a8c6c0650e0e18648da51258112044283cc0630c92284a678d18f218928960e081bd05a6040a50dc48920f1269e1a7912492ff0af4174497d8206364247ec4892189238632d82508d33478448344a791c223f423fd097218903161cd83ad055a161c0df83a30aea0704062897d0416084c84d847f236e00bc253869912fe0a3c6788d611a76467c16c86f5057635644c1c67b145d25fe21285750b0e129c1d681bb074635747888eb11d9625fc16c8e4505762894063898292ff192c01f825904b634847808065011e1bec8b08fcc8d330e6c1d682ad12fa07040df820b005e17fc117847f03760e8c0de89a712fe1a646fe903303ee27fa34cc39b075a0ab42ba8587038206fc4be909b094e082c01791b7042603141d18cf105b21a624bec0c507360eb415681bf074615d40e091c112fa46348c882d9041a00bc8388a210f82286a8c8d18d037e07048c891e70d323c4471182bb007a3914106802f239a47447804699a32207040de8103037e07048eb820d005e108c34c51e7a32207040de8d61057a040c698518da3ce46346ae497da38203141cd83ad055a161c0df83a30aea07042538423005e083416c91d523ae46448f3897d1ab9479e145828f1c45475e8eb82bd057239228ebc5870afa15d42c18d71057636428eac1c1037a040a8e0c0c507360eb41568587037e0e8c2ba81c1037a39bc69f8e731c1a470414984a7084600bc10682d91c56464416181031ae503161cd83ad055a161c2ba80c51cde34fc8db84a52383383414989fb090e398a8dbcd3f1cde0e6c1d682ad037e0704105909b08fe00bc72d84250912188c01f8e5f218a02b444b8d050ff2470a500ce31057235da4becd3b1a6234e415c828d232111fe0df81c11401031623f839b075a0ab42c381bf0aea0704062828d051e34e4105909b005e129c21285ff045625f46a8870b1532448e056867b08cd284e0e081bd02060acc89140c588fe0e6c1d682ad0b0e15d406284a712fa27ea500c22b041617fc01749fb837e07045008a03005d25f64be8487090635224becd5109123a9234cc1bd140e280c4d380f31aee12246984221837e0704110802f015a2732110c0ad1395031623f839b075a0ab48db8587037e15d40e08423213600bc50284a51402272c45780ad139606ec4be860f0c12184c0df81c10442284c34c84bf1aa234540028ec1018a470223fc39b075a0ab48db81bf0382357423f802f0416388c14589cb140a0e6c1d682ad0b0e15d44fd84a5140127ee30786090c2606fc0e080ad0442284c25f8ee0915f114c228826e897302b4137447f87360eb415691b71c8a357436681c1037a108c2128eb11d9600fc329807108fe388c145862b042e12e441c447f9c8a109476580710ca6108c758803f0bfe07040de822b08fe) (ReplayFast.packedGroup 6 0x35f23f3ce451bae3b2c8548e928443008c010868700260e6c2ba86c322a608ba053c2bb10b63d3a050c8e50bbd016e2898168809b0444062804d0442029c02d8edd04c2437202dc111009a08340df81c10142016c025802f015624e202dc0a700b6028408883ad07360a9c49e80a313990286088804d041a30040538ea50c3a354406282210d0e161c2ba84a100b60eb40df839b038209641538005235a425447880a1005e10942ff8ec10d8a191c3768fcc814f0444026820d1802016c0df81c1014e262c13082590fce10944fd47e78fce3ab47108a23890a00fc145862b08ff11fc10b47e78b0e15f42ba85830e22288c7bf8fdd112e191c3f391f51c29288e74f8e110c8e21ce8fa861f10e5262e026898b0441029e0268221014e262e48f810c84bb10041c540a7822201341068c011a92016c130825d04b235646a28d39014e011430e81bf0376070401784251a9a191c8cc88f120de42548b982192172135417e815b1a6508862c38111009a15d41068c0109420884511839b075a096415380c50142262a511ca23022201341068d51037e06ec0e080a301561c84017919312f637c40df81bb038a36a40a982150511288e088804d041a300406281bf037607040de8a230c72012c1168721005e464c2128215144e34c42429213189634da698c425037606f44e58de51897263c5dac9b703ee29ba513c5870aea12844ef4a238222013411085870aea083460084a1018a0eb41cd82a70146262a4e5ce9f095e3ad24c5c1bf038200bc2ff860d0e3a1b124c0c6431fb924f66a8828b00090886026811104c207040de85870afa15d41068c01094206fc0dd80a308c200bc2f189e313be25ec4d1822113d9002e2578485001508860fc84bd1be1069e20584071bc501361108d6113960e6c1d69219054e044402d81a708a6260402641a7822224f490c89cb23d2161c2ba84a11316069a500c0a3005e27e605580ad126d26062c3857d0aea160c6a6828b1c2908861cd83ad24320a9c49e811100b603141d182d7144e26048eb86d513f20a2c51191f5107a425c0268f7f1401013602682209447361c15c8e4093f3382c15c8d6e8dab1a1c36a498180b6289c1d183ad05ae272c1cd9219054e04440dd8bb513f2260414580c71c26288c22990be976b04445da8c01837e0704211804d005d2ed649e89cb0222161c0df8575038212844c580a3005d289e1d183ad05ae272c088805b1a9a34ec69882b9084a06fc0e080a3243a00ba4e5c93d0222016c1d681bf074607045da921b05ae272c69d8d3109620ae46008a2713f7028401749cb87460eb490d82d70b0e2ed41cd9219054e24f4088805b0aea272c2508c4b090a028c0df81c1005e27ec90f8a8c939706fc0e0804d005e02b44e589e1243f0a2c2588d6ea43b02b44e74c4b9c2235dc718828b09620ae4625521b976a48640888d6123d2069e05181bf038200bc05581a6a3d303141cd83ad24320a9c088915908be42fa6b0c3ad074647a25dac39b075a4864153893d00b603142c3857d074615d421185ff0c1a128436286ed176a352469d8d3900e2194c02291291ac245646ac8fcd11e223bc83790950dd2430485e88d9046e205c17084bd082a179c53d4bb587360eb490c82a70b0e15d421184a1003624f4088805b04422ed41458e10945312c415c8a28a43307040df820b0222012c775c02f015602b449c4bb5890a26c605689de93171094088839b03760e8c0de8d4d1d3e12144c589b11bd607140fb8da5129e29a40d0840e927b044406281bf03760e8c0e081bd1be224f41058639009600bc056822d12f6268c0fb893920ae276249ecd510222016c1d681bf07360704153800505162ed44e680a9127624f401749cd837e07044e589cd005d2ed60dd8049014236a40e28bb49ba31a1447b8dd111b63baa90ac65321f9484e9098d4c916f096c48f400b807e131445a88b70016201c0665213895e35824bec587075a15f41d185750b0607040de82d912f9480638a8f2120fe3c928fec65b0cf941968328172a3f3097c86e51f180c644847a751ef88aa38f2832d0651fc147ae0df81bb00aa0c6c0d28152a3d30b648ea51e7806600e46a451dd8cb6470612f867ca32300dc0198d38a2ef01548b4516b8dd2237c6c35153a26a1eda12ac06521ae0952899c4f70f0e34a2045c7f10115444677c844d1d513e2623d91329bc30d3c1394b1d9d3e384454bc06523d502ce059894b896e43aa49ac52922ed24be49786610cba3942497cf250cca3922457c065088912e634390ec851306ec0de8223925e24d40fb894a834f12e449b405b80b6088c3c98e6a80b7088c73582891cce34fc2c3857500b6013402580491cb638346cc8e6309423dfc24288970fce42e472a81a7014e2c7202dc2231cd60a243b788af0062399c6828a97011e1e5402d8e548edf187430f8e5b00b2383202dc7f1212a41bc018877b1cf62a7c3b78e5b00b601546cc8b1b1cee1c9c18e874e80b700c40dd8e0d00b6485410c476f8062016402b8e0d1b32086417e83090ede39da54fd09520de00c426a91731cb601647068de104312a5e0df81bd00ca018c0308e5f1c56370c295819506ae0d3c73d87831ca922be14480310032006c7338d3f018a07040de86170c6e18e431a8e5b1c1a39dc4578d0500b62a5c26a814922e6)) (q (ReplayFast.packedGroup 6 0xc4509497d9aba018c89280c10362362c6778dd7002600c4028808f1c4a0afc4be4dd79b163b3c0448079037607047728711152e389415280e91b6712742334d8b8c92018c03c81bb03820aec37d8f4f0476029c42288470bde1874142890106c21b6c047803101d212744e58ea49abb449404480791c5638d472480650df62a5c705863910b20a940288271045e0c747268e390c3644da6a4c9fb21f934866e188db1cf533b632988de99ab05743604cd1a1563c22600cd6f111e38925efce5f1ae639ac7398643179f12dc87e4bb58c9a3d3c11b82c31ae52eb67208e49089a38c2546c07f021528a671c82b91b0125de088885980a225da3bec3ad0746465442c88f68a3739ec342865b0c5a470438a8e730f7a146c22a877d1ccd146e7398e7b1b8615f42c18e5f0a7627ec28d8cd0940314043c68e2693831f2466a49b78aa2420a084c04f0211263e039898e92ef18e4152822a927b179c0dd893d12ee26564db81f703f626524dbc98903f229ea4bbc1bb037a26b44bb81fd1381263e082804c931b004c023804c921f0e6c2ba86c70d8a18d43db48b7837e0704306860f005d1f9e04d804c80f301e47704481a1c241b2062c651121d030e27b874e80f303146c587e71d9612c424080c31aba01e40298423037e070404d80ad13c200ba3f3c07908a61206062810e855f06fc0e0820d010a00ba11ac04f01d101e603c85750b0e127c06280c31aba043c1d6839b0376070402382a901d1061631580450267438c10b40c59cde01e40618d5d0b0e0eb40df839b037615d40e082a9018a0414690813300fe0614074802f093e0834722806300f2388c01b808f08a20d8478088f505a90616099807f00f2388c0618d5d020a348401b8053009e3ac46d9862b012a1fc41b0906f11ea484477a84551e0241e42268f10826701e471180c31aba0eb41cd82a9020a348401b80c5037e0704765813300ca023c72287ef041a01f4860802f00a6013c75884671b6618ac0738e930d0a097c6eb891f11ee236c0c24133818635741d6807907360aa40828d211c4600dc2c381bb0aea070403886531426023c00987ef06c203a437490c111ea127c54682d51e0103160dd85750382006c8a580e880f3030c6ae81bf0382082c02880c51c8a01e484d802f1d62109476580710ca604cc0828d210072284a099c0c31aba070402881bf00f239bc105802f084a3b2c0628e45075a0e8c6c582d7145101e603c8dd7055e39ba03cc079018a057c09982351b1504ce73780731a42031472280791d961a0c78d8095018a391403c8ecb22523c4432e81330ca601743f783610dd2430447a8239088a2a34199850b1e02424c388866d0c363c52099c07900ba031473782af1bae04cc04c8d210fce099423342af80f23b2c0628e4500f63d9c6c54133818635740288eb100f20174062815f046a362c0828d210fce119c3198133045908d6075809b010d01e602e80c51c8a030c6ae80510b0e06ec2ba81c100f201fc0418d211b16375c1578eb1093e00e407482851cde0ae47eb808f1e021fbc3f986330cb21ba442e823505d20ce43768e9304ca19f2157c08300fe01e4690805d1b16375c0628e450186357402884511e0219248748e931cde0ae44718711108a211c42e836105d2023c142803510820c6c6d940c5818a01f403b810e826700e4903831d1b66471c78a40c581863574028820b037e070484d802f084a0314099825904b6119a099c1c1037e082c0618d5d00a200bc21281bd1d96362c25889b70376263c2ff8721045a464c6fe81f7042a29ba062c0c31aba070402881bb037e426c105802f084a3b2c2ff8721037a04146fe8467116e480c12d8f11232612bc4c782151769030e06082af1b162f3c240898d1a420abc6c580c102663c04062803300c6023c3f790c10dd21fc411882090b0e15d406084a5037606f403f807b1d96375c3f3841d0ca61c24222826502ca058c5ef8bad01861f92099c98d1a4200cc031808f0fde430437487f1213241bc1188481055e362c2c38575018212940df839b038206f433586491efe08e4758909b23e601fc03d84d51d9611a46eb87e7088a47ac27b855702ca058c6d98f150f762c5439c8132890326346908033055e33b40d88e2314023c0430f8c011c8a018c8e7808f06321202600c2af1b16030403e80c494030abc6c580c114022f3e722807d009928067118a011d622634690806300660abc6c5808f0fde1ba48608a8d837a114422d8ecb1dea194c3848fdb088a08dc1998dd70a160acc2194a01931a348401990651cdd26361578d8b01823522157c1bf0382378c69082af09623b2c212807914010abe6f18d210136378c69085870aea030425281bf037607041578eb1090a2a345e742af81820eb40df839b03760704600909b131a2a3415780c714092f3e5478bcf005e37f402481c51b65378e04480eb018204226c8c64922cd35665b681f7161535462e481e69a9301cc0624d3b80fe475269cd04d21892fae0fc8bea9a6f18643364d3180fa040a625c1bb037a30645dc81f717c12a9660c8a6b8f963112513ce631dca3d3c71c49fb9cc612bc72f49cd9ce6102c6ff49b390b612cc2588ece931726cc53581fb154924f60df81c1014602ac01781bd2196252249cc0852361216e2c3857d0aea160c6c08d91095e) (ReplayFast.packedGroup 6 0x365c705862b012a1fc483791a123dd033e89280cf1cd6047c756803911c639044698ec70f46194c031808f1b1645ac3f747a3819e238c7208063224a39ac08f8ead0072022403c87a3011e38843f8863910b20a94117906f04e20c6c18e8daf16363c22469c0cf11c6390403191251cd6047c756803900f206ec0e0892f002601fc3d18d87011e38843f887ef054a41bc37480e911a611ec833492f884a033c89281bf038224bc710820b00a200ba497d12511c6033c7208e6b00c6047c7568039011e1fbc3748f4f1e0a197c3f8909520de02240dd82130c561e8c13791730432013c6d791a1025a3bc44db8ae891c7033c8928e6b023e3ab40de88e3084a0abc02780511b5e388431580e7125e3a3c0308dd3134e067c04a8ef10fe241bc908492f819e4494735811f1d5a238c21282af00a23884315804f1b5e00e403c808f030a1fc4142906f212a43148b98b1b043211ec26a8f0905fa18d43a7860b0d8a021404482bf0e39238e08f8ce6904712c487e47a3823e3ab43d0c62b007206ec0e0876f811e06143f88285026341bc7b780e8823f01e40df81bb0382108c31b8053093a10f40748285054a388401b811f1c820834157802f1d8e017403e8081011e361c6e987f10fde42548608217111e236c3148f051e1a24bc668411f806e0224031808f0fe21fbc84a86e9042e17b431488df046e3c246c382b309ee34ec23440cfa24a022403c81bb0382033c08f8031007200dc098411f819e1e84892811f0ede1e8c21282af00a63a923b7c05d010a1dba08fc0cf0f42047c411805d0edf01fc731876f1c71208e08f80cf0f4738e40318e630c92284c3b7d20d1b011916031823a823f1e848f08085019e022408f82bf944a043a08fce63089a3b92067c7a1224a1e8c067801300a6013c028811f057e1c4416a8a250ede18748f0844d1f9a38946db864501ce3c9474b919f089a2c6c4118f21126a44423b7ce110c3e3ad42f0c64323c50b56044810e857f033c3b7912500a238340298e5b0f46013c6cc808900f211ac04a87f120de425454f8b1b043239dc17e86350e9e1c9c3bd8e7a823f025489280cf00a2013c02980190f461e84060836111ea178415f8063023d0afe1b088f50fe241bc21280791c5638c45d68d970e221a1c32f8b1b1f9a393432286351ca21c9c30a411f8c3e1fc484a821911b20ef41b088f50fde1ba40d882d51b223f3c67486f904ee0afc08f45e19c223834705861d0e22192433640cf8f461e84212912500f206fc0e082af019e11ec24e85e11296023c3f887ef20de1ba46fe90bd1c2238c410588e3005e01fc6b7494b837e070402e8063005e082c70545e1a24a1e8c0678079093a11ec3d08425055e0224109826f12961784047494b80f2127423d87f106c241bc47a8dfd217a0b5471845e1837e06ec0e081bd00ba018c0178e2b1c6225e44d08711217a22446ef88b90bc1033e3d087a3224a06ec0e080e9050a252c06788d8929701e40e081bb01d20a9421282af1c1a382c38880630c92023c3f783610dd223d44718fcf1f9a252a3d1c7a1084a44940448079037607040188039006e00d415787a30c6e127421e80e9089e0a9470f8a011b29252e6b782b31a751e8e7088da10c722164152822f063609c23d0d125011201e44a586871bc61e840188039006e00d46d981bb038203a41528e111b2a18dc21e84f908d104c671180e9054a04c23d0cb1d0f46030403c81bb03823b04032808f0fe241bc84a8e1501d20a1415288d90f42391270ac47b217a388a58ec7a3163a4254673808900f2161c0dd857d0aea160c0e08637093a10f4074846909ee0a1415288d91c2a389c03286470c36023c8b0919899cf022423347a380f21a1c06d80dd00a2013c02980c10f462c763f880948f4701e484a87a31b422c7470886ed0c3e086436283090c6a3ae23d1d09520de01e430e917309aa1e846d28e131636086476982fd0c6a02543a786c506c21c9c37688f51dae19147e647a18c3a106c0d880650c8e023c87e87ef06c2430447a84451d261e843d18ce7040e1f826f1c0790376070472f80650c8e2f7c04787f106c241bc84a88f51bc637f4074876f0cda1bb44874dfd88f6127485e8e5a9bc701e414282a511b238325efc1bb0382378a4bec8d9218643ca4a5d12512fa08345ef894b1bfa3b3c32186fb1cde47842264e6f80f206fc0e08e9f0846014c0178dd700ba459a6fec0c100f206c40dd81c100ca191c87e808f0fe21fbc1b0906f212a430447a84451cde33bc7588e931d6a37f424e88d91d970a140744e938b7e191c30e91991d264312758ccef0b7e191c06081b100a6014475a8e250c3a472c8cc8e9388de21da737c0790df612bc2268a971c8a014c0288b1c9c8b388c0dd81c101d20a940024e23893a3a924a5c20d00f206fc0e080010062000c01c8037006a37f437d8dd7129635bc03e802f08462c746d082a522d23ae430d91371d49375e2c381bb0afa15d42c181c11c2a375c74f4dfd8376070475a8dd71c4935be0dd81c11aee375c6b74bdf92fa449403c81bb0382397c73986471aba2f7c6f1c0311bc5357672f820d00fa35240df81c1006200e401784231cb525f68928079037607046ae80630c9225f472f8e73120635cc6c589fb21fa378e01c80371cb638346ebc49d054a03a26c5c0630026))) (q (q (ReplayFast.packedGroup 6 0x30040d8885b1366223c77241b180ca023c3f8906f00f206ec0e090fd09c6192c14280e908f612748e58eb482c701e415b820d018201940df81c1037a01f4148802f0206108c04787ef218206c412a90fd0882192c28581628363019404787ef21821fc483781b11dca33ac75280050c96472c31590fd088a11bc25a8876856f096c42c425580ca023c3f790c10fe241bc0e081bf041a00bc2118291087e022425789cb08ca058c28585510a9a11142f690c5097a25820b1cdff037e0e6c0de81631e4a236c6ec8685032a3a5c87c823d080a27620b1c65b0ecd04860608065083a06c423f865101d6358403d808f21fa1fc43f787f30dd2430441a8255144e111425784ad19de39246ec820901da1c2428b82b7056a0cfc0b1816502421f92328c47f087e43f442d89b30ca238e2363c0cf0caa24ba23fc64b0ca6392212acdff1e9e377a0c5ce63023e1b1c72f80cf04aa116c72d80390316195c46e872083171dbc067825508b6396c01c86c71cbe062c3b689031ae601f4715865311ee008401180790c5a0e6c2ba86870e2a18540ae87270d821b0c73b847b050a0a94313847f1c19240e01080230072398c03c86c71cbe0194067862d073615d4258808f21fa1fc42f6864b20de4314739847b0d0e1c5466a476d819e09540c5845b1cb600e47318079023e1b1c72f8065075a06fc1d181c1052222dc04787ef0dd243044898e2b041a00bc4818d73111e12c473989e308821c54372850b03aa1db2481c6c71cbe2894739864b1ab9062e067825508b6396c01c86c71cbe39ec327818b11ef3524739418b8d8e397c032807904aa398c067845b1cb600e446e818b1cf6193c343871521fa12c437282d31ae5062e73d864f037e06f471586831b8645442858551088a062c451833306261c2246ece7b0c9e019404790fd0fde12c48608d7300f634823b7c0cf04aa116c72d80391cc601e43638e5f00ca18b42c383ad073615d40268d3f0942008c010808f239a12143f887ef1ce641bc37486870caa45648628615176e0a9c313826504b639dc72a8e2b0e4e43ec73d42559cc601e43638e5f019e022473384650ede013469f8021006646bc12a8e731cf61a1c32a88dd0f1239da3b7c42300f2047c3638e5f00ca033c3168089037607045ef849d01d20a141528e0d011e09543f887ef1cf642548608657042e17b43148fdb21fa111473b8dc313f6142c3938e732146480433e868721da09aa363c6c700fe35cc1d18425023e0abc1d682d71c56018c067865900f223dc69f91bd0edd23de36383a3084a047c15783ad00fe0b5c7158063019e196403c8bdf01221fbc3748bb50edf1b8c73946c7884a047c1578e2b00c6033c03c81bf03760704026802f17be11441058e5b1c1a08c6315876e834f11ec765411f80260134027811f1b32014470680531cb6033c03c82311cbe1b1c0d38e552352115473346c7823e08c472f8013009a014c72d80511c1a18ac0278d990062033c7158063011e1fc483784552422399a28dc6590be908c6009804d009e047c6cc80511c1a014c72d803100f2033c03288d31caa069c4718e2b1ce635844818d72834f097c47b851a823f004c0268051009e014c01880cf075a0e8c08f82310cb624d40d382dd04a2097c3638065122e252c4d3809111a61fbc8608c00934f3ad48cd8d769297004c026804f006236dc8cd8d6a922f3a5c8cd8d7491a7438c46946c79d3e369470980e71d09138e3f887ef212a430487985ed0c96085c71241a7802601340448053023e1194067811f046224d4009804d00a2013c1cd81c1037a040c06d80dd05661b1c23e86ed006219ec48b80651296023c0d384e30fe5252e0328013006202543f787f32182217417589cd2376374248bc5750afa179c7608deb0bba2a92363c65b00f218b436286c70c1619f411e825f07360ea419390f9073606ec2be8575037a1edc2f381a70ed21d3c2ab894b122e2c1c0fc8aee929737ac6f88dff1c0a12bc8804935819e08c432d892f8bea01e2118c231023e01e406788e3002638d40188e491ac2192c5e78d708463047c03c80cf0462238e38a8e1a91bf194c70c4231846200c40098d610ca235f46c091291b1d19460318231011e1fbc37490c11e9e289c70b8ece823f004c02680cf023e1154031865900a2013c02980310032004c00d80790c5a194446f8d95011e06143f887ef050a41bc37491cb1e9e11ec8ac8db691bf018c028803100f2023c3f887ef20de1ba47a788df2422431470f8ef908f60614142915891bf014403c85ed0c5608dc71287a385661b8a3bec62d07360ea439387490e9e44fc3b4832706e619f2328c06300f23684708906d23e2482c3f78eb51d721ba434386150e4e3af432888df142635da08fc0cf00260134028811f08aa014c01887a30efa238c04a87f120de1e5c74091b91c1d238e7548e1f1d16039e31580e691a718ac8d5477d8b06004c03c857d0ef91e8e0678013009a047c03c804f08aa19642be85830f4636743bec25f0d0a47e43be853521011e8e009804d00a2013c6ca80531b4218ac6d48031019e01e404a87f10fe641bc84a885d2396085c23d828522b2004c026804f1b6e1c041d683a30f460b746b58251057a12cc33d8c708f4707040de81030566364c20282ea823f033c009804d00a2013c02980311c62) (ReplayFast.packedGroup 6 0x3404329857d0b0614cc02e8d051a2a44a47ed86831a4a228c69683130cba1c2419990930f1234a203cc0310006020c68c811100f215f42ba8d1519fa178c2ec80c91a1a1194235842502b60484157825b04be013c67f8d09235233da0adc083000633f41cd83a3082a312a090c425037a34642ec81bf0376070433d815b005e26444de81f7024225720adcd0d1a32341408885750b06013c28d8cf70a0a349426f870119ad04861058a77023f0e0c13540c9837e06ec0e081bd0846014c84d802f041a066a041c98f006215f42ba809b0bc626340df81bb038206f405680ab126e00bc212897b134627b40fc811f13c500c60188457010501b607186c0806301e40018083089e343422a8d1d0c3a109403682af006204440278cf700a233fc0648d290c6a02141068d051a2a1c440df887d01ba04846928643089a3f4c47884d5212a086417e874f0c161c7448741218006020c0368085057d01b62278d0d08aa34746828d150e2234043248fd71f9a33d4477807f0dd2048432f8d3b21060acc295823700da33ea090c07f1ac1033e03888de81932c6c18491a68107000c06480831a3a044403c84670c6e014c24e913308790326064808308ba1f9c0678ec71cbe38d474f8ec1020a3f5c6be40cf875a06fc1d181c1008e02b4082809b05ae033c0ad812113c2278c017415b9452398a090c39b0afa0e8c2ba84b11ada105449e40c9837e070410680c900ee01340238eea823f37c46f584b11ad903260418003022234746888647041a01e40df81bb0382119c68a84230c6e014c24e802f087a03a402e807d09f20a141528cf519ee33fc258804112f9020e0018079073615d42308d051a22345406487150cde19ec6928083095e08344f18c330f7a1f046968f2d18610326001846108b634346888d0500f218b408f8d0101061a1c32a80c90cfa099467f8045024220e4446810b1f12472a090c65300e21ba487b82368193195403c86870006118422d8d0d1a2a3414088862d037e0e6c0dd83a3038206f468481210192082c1528051044200bc67e840f080a26b44ca855905110486088862d0cfa09ac10582a500a208bc36181212269047e001846108b6343468a8d111a0a044403c862d03760704106865b056e477408f80c90e4e056c6928701095e2aac30a81630e921df435686af0469058e2ab8b8c82b71c9c34390ed02433424682839b07461044389840714fd03266848cff008a18ac1d88587037e0e6c2be83a90b060ca469491c9107a425c8b98b1b09aa032467b411f80f218b48ee8461000634b43bf8d08821701143158216819f06fc0e089cf13a200ba041cd111a2a34948948d008007000c0c5811f019e01e40df839b038206f408580831d82048410682b71c2600dc3638ecf0e02056c74f87a100ba017c030802f1afa373408186851bd643e4742840514fe19ec4ec415b841a01e40df81bb0382108c24e802f01d2017403e8285011e35f43f982bd23d904860c5800301063b04085811f00f2033c316839b03760e8c0e08e3500c60484105821310b20a946eb826501d200e4742847b011e1fc43f7906f0dd243147a790fb0c4e3b3c76b8ed30d0e1c5432a87270e26101c30a841114fd048604180031c6a018c0c58079019e384c01b808f0fde1ba409040838216062c08f80cf011206fc0dd857d0aea07040de8425055e1144041802f0416056c0d881631d4a379422a81a71d51058e21282af038206fc017820b02c606ec2be8575037a00e404787f10fe641bc42e8a131a7611542f682b30bc6431423d80e9050a061417382e9000a377420084bf1315058e0b18e308363082c04481bb0afa15d40de80631c72377c22a8e3d034f178c2ec819b92ba27a44c889bd04d607dc1c18a7682b7109408f82af02b6018c02f8d7082b70e8c212811f055e0eb416b818b038206fc041802f041622dc08580cf00f2114432c917102b5058e0dd81c11c16058c0d381848107042c067807908a2109408f82af03160eb40dd83a303820174041807f05ae066c8eb815b10b20a9413280e908f606c401c808f0fe21fbc83786e911fe431451385ed046e35c472485ef0e2612cc36d41b19b8e38c475a8e810c9a43a20cdc6590dc5056e0cd815b1d4a289c01c9120833706ec0e08e251d6a00dc118415b83760704380815b050a03a423d81631e9e211442388b906c2131404784b3007235da0b1ce0b1c6200dc8c791ca82b7029c70581851c61042e044804d151a062c001804d00ba01e406780891a9a00cc04787ef0dd2042c03e8e3502433d3c4718ece8007047c06781bf0376048401980350006479c8c88d3308b6481c6aa8d450336056c19281628337033c0018121006600d469991e708b635548c892071a8a14040b1c7911ac9000e03c80cf023e048401a80370072000c0c5862d02c600147088d9508b6127470f843d09aa1404713819b1ade3d9c25890eb1c16389432d85f4833701940df81bd1bba176404a87ef0fea430446a91550a8a38a43c8850b0a26383c6df807b06a606520b1c079019e047c09080350072019421f818b0c5a02240df81bb074607041058859054a08bc15b826501d212747118da11c623a043298f6721d235dc6e3807b1bca40cc017846503360a22090c6c7224a019421f818b023e033c03c8121056e058c04787ef2182)) (q (ReplayFast.packedGroup 6 0x261657e81f915d125ce4b989849b2f007400980e885eb04e417a4d958cce185241ac49d106926de1e8831b136d363e1058d8e9b2716cc3dd4877874e0bcc43b414d829a40aa1a1c2bb068536461dd81ce9b1f083c1544c958b1e163464a4d8b8c721b22269c69300050bd626982f49b0f18d489e86c8868719341a14bd18b26163c2c68bd0862b0f4418a4beb84162faa67accf501d1360606e802e85eb0bd48d244398bf210e241cc3d1107126164d481f9130925ce0fd81fd12e535f6074810c9aef02b408748df809e237a5f5c20d04d52f1e0748110975f2ebc5f58bc6975f07ec0fe8bae906b18dc41a4d758c8619b2651c5410a86328a45bd055116e0eca6b9c2bd05723e7a302c6050bf21d22660c5910b1e16346604d718ade048a6b7c5b70a3935b62e1816503d135ae30885ff0e9d3596054810e8753031c34f83a89ac316ac24a87b69abb1cec6994d5585e235323a5c63d0e95234e01c88d2843f0e0410f80a504d507961f481e4870b0efc2cc8384976306cc0da8bb09a1316c40a08d54860305c468442ff83660bfc18081d09aaf0edc1864d5581ca0762396c6630e593546464851e9a9b09dc1de88049a9318148a14d458ba2162269fd02122ea056269dc3d90765265633b89949a6f18e43604d33877e246c67b444385e2110a182cd33060a31fa699c36d06d23222185c2f1061526f63ac89bc9a5b1ce412a4d298c12183c370423587b208d2692c7cb18d122264448cf6923704b448d4d2185ee0d7268ec653121534665b987db174134563b58cef1fe9344663f8d0d8f963212459c3f3116531ee096873b0619240e32c8614860b0dac63d4301860a0c047ef829485ff0ef417f43a99e76240c1d447278e4e445c3b4430386060a52684c2f7062534161bb841685ff206c4108093109e0e3c17f8294931f44540bb898f0511340617b83b299ff09ec82982a900a233f6319822c99f704b48044cf7877e166409681cc90030fa4400485380b246020f2c1650b860d1c42981e49237418c18642558b3e0f1c48d82548fc701443f14cf580a2013c1934cef8eb21d6c66d4ceba2fe161a674c3d512692b5633d827294f729ec3e58ad4927b087c49e4ce787e2354266bccd700960c9a100c3f90401338612486b500f60b6a66bc32719a208aa361c6390d85335612082da830f061c0c0802e996332c404082d699630b7416b86612325200e65887c110053346193863d065532c665887cb19c528a613b8a28989720bc1c94c01924e1efa5efc56119a52f3e5468ba2976f16bc35b87ba865b051c1964bb587ee415a5d6cbcb163b1f2c5ed49e19296278258dc7cb17ed2b2e3e58c54959331a4552c7cb18ed2a7e2418582951b1f045d24a298da6228a513c75b099614fc0b28520944b42b4048491b904a246a4c7c98f06b9284e1f683ef17ed14162c085730a0928062e28c9e92971f2c4a542bf8eb6132c2e182be93f7408418f906893c332bc3e38cb2862b0e9c18a82a8936f0a940ef431187a20c444db49d18c0e183437049cd87a21d1435e87b493971f1c62047178d721c5a4dec757191d246e48d87ae936f0a741d949b383e601ec81e49a79f2e3d7c1618fa493470aec7e349958ce218524c7c66500fa09424c6c6570ed1262e3df86d7193d25f603b919292f7086c155432d843e0cb24a5c7db19c124f60a38326926b1adc3dc492f80a614120cfc19f03e521e62b688788a5f05d4297491782de1342489c5510359243e8228903909e20820a6c13d029a00ba409c67b102523de265829091c7139c7e948df827200ba46ec1f3209e064246dcac91596185245bc2f5005d15fe2d484370afe140a451c56107da3de2442c46f193d21de16c884105b9216e0289130908b19ec38b484180fa464a41cc3b320aa09fc30a483580a610f2198c5ad0661204e11e80af04e120461f181e690071f54659415187a60542400c1650b8607922bfc57f093d1cce25a822b009611aa2fbc7330bed1ffe44288508fcf0f4c81547df843609ca3dec27b05511e8636e86df0c291e2618488128efb0104905476f8c9234da3b6c3c322f51c8603180908dc7191c8cc46db84b646ca16fc06321d104863148120813b027416f46c7897a452235fc035236d1ab61e888108ca300f47f041b78086468208bc1b7022d18b60db87fe837306e440045f58372200a2f7c1b90fbd161e1e183a884ab0f1c12a4583808a472a076c07101d908a631e822882db010c58d407580ea05b21e2c3c51e5509e61eb827882a316b40a8457580a23f2a299c06f11b5146e1fb8e1c89c712dc37a864b057a1a0436d4317879a076a110c639044106c618b81b0831718ec0c542af884a0aba25ac05922c912b61e791be82d7099c0b5447f80b22102222c3f722190ea62ce9188874716748be9188866340ac0ee80b7029d0c4e11e91128613037c16642fb81c20512173cd571aaa162215fd0b103c907561fc81d4852311bc2ca856a851305dc1fd835885070e9c1cb821b055109562cf81ce846b1afc3dc42318d9a1c6a110c051054a08ba0e0c635097106c608d82fa834f018c7e7419ba0de42541a4418b80ae0a0a0b1c0450c5645ca0adc65f0dc104861848218819301c489b4083866208da03cc07b020500c60fb8c988007020c0878003010601e403f8d110062346403d8cfb00fa) (q (ReplayFast.packedGroup 6 0x69c42383610dd223bc3398c671142129c285806323ca1a0c06286f5018a033c1b98a350ed6186c3ba86e31ddd1bd637a86e30c36359c1108f168deb3b8c1108d528ce7069c37488ef108e0d840628649019e1e9c3d286731c3a1bd4713ce110c7e108c3d48585076215ec2b9820b0d9e186c76a8efd0e5a1e047944e1d98ce018c86c8e1b9d761e347554ddb8c3a45ba339c1a70dd223bc0628649019e082c6338673084618fc7088ddb0d9d38663ba80109bb7186c2278ed48d9f1b3c33687111c311b3e3d48585076215ec2b98ec31dd21cb48684673819e319c0d386e911de031432486731f9a1c3c6c446738f0e3aea172ced50eea3b620d3c0cf0f4e1e9437a80cf018a1b3c4c182e511ea0d843398063019e0314367898311ea0d8447790c11e9e227c32482390666069c1598eb71af6376c88f8dcb00f6385475184a70a16427404780351b4538563d48e1c9bb73adc3d48e151d7d0b966f180631e9e192411c8333034e0acc33686ed1c361dd47138039034e0b9439087f120de376c8b74e278f4e3afc82c8eb69c371b9c7914ddb8f4a1cec39b87c7196e0df46434d898f0e39e2633c7a70f4a1bd2367c0c5019e1b3c4c1c7a70f4a1e1c37a8e788d9f018c0628649019e3d3c4c18ee70e221b3c18e831b1e4636e430d803518cb19b48b087208d9f018c7a7863f0846192411c83330f5216141d8857b0ae6082c3678f270e5a3b4404a8a5d8fde430489c84a68d9f018c7a787a70f4a1dd43674a358c7e1ea43d2831d04363c5c6b3849d0d91260e06280cf0c92018c11c8e110cba260c0d382b3012a28be32487a70f4a1fbc1b090c111ea129c37386ed0cda1d6c30d86f51e51260e708865d0cbe1e9c3d28ed90eea3b5437ac31d0e951b3e3a58f228d071c1c3b7467380721c82062c0cf04ca02b468f8e4300c639b476f80c51e0e3d3c3808847014e0d84142808f007200d47578db1063611fa062c0cf04ca02b468f8edf1c8619cc341807f0cbe420c708846b0a523abc2958f0f007203146ea468384ca02b476486831c2214e43678f0e8d07099476480ad1a3e082c303865d1e1e1a0c6ea86cf00b2244403d8033006a356c8848db08d9f3b2468f8eaf00722442339ce431cda1ea41d783a505ae36243758f670cbe3b2219ec6f5014d0ce6708865f1e0e0a140318e6d014e1c0476f40cf819e02b413840cf8ce6082c3198903067a260c19c87a90f4e384430a80cf1d4600e43d387a514ba38dc0318ed92242461a067cc650efe0ebc1d28e7f1ca619ec4e882d91e4e0aec0678a350d9e28ba632c7a70f4a29763b3876902fe25ae4b887c112d5111e7c884a6867b29744c180ad0416347c31989031a26376c681865300e2341c1d783a5075619c432b865506b634bc16c8d2721f60cec15d884718ca0cf463388a10a161b3c2234ddb9206344c681877f1a5e14e632980710f4e1d9c29c876892071ea43d38425120537163d48585076215ec2b98ebf1d4610943964dc18f4e1e943a44c61806600d469a4a658f1e3ba2525c63f0f4e1e9452546ef9c2218fc21187a90b0a0ec42bd857304161cb432f87831e4e1bbc00846058f4a1dd470d8e9b09ee18124c1c0ad04e22994743820b0c6619cc72c8e2f0f520ebc3d383a50c2a318416c8e990576033c51a86cf1305318633d89d094cb1ea43d3820b084a2974748863312052976056866b04e1295e3bc87851e163bcc525c4f70e91263629487708a77477c4234339815a09c43398338867b31843ab8c668673082c1d583a506b202b41388633131a1ea43d3861504e210941d583a506b20e7433d8dc508220ce47168dc11ca6101c19e8a4a867315ec2c084250a760ce419d871394ca1d5c52b43399cfe376c77783390e2629726e2ce2f1b8a3a1c3418e9c931b1e9c4c64e259d0e1e3c76a4e239dde1e0c7444de59bca3a32710c63d0e91387e3c18ed89c3b197c3754e1b8f061e047464e198df2398432f8e749c2b19743754e118f521e9c10584230c7e1852706c2b30dd5056e3d48e0d1c5e3a0c324844d1f9a3a64376815a9c1b10943d485850f4e0ec42bd85730416383439686150cbe3844709c7831d7d384622687831e4d383e789844d1d65383631c863d1c1619243c78e4e9c17241c6ffc78f1e2d37f632386491c6d37c63c18e529bd71e643c08e9c9bcb1e0c77f40cf8576033a6f1c61d0c363aea69cc4830c4634e42644ddf879e1eda6eec28d042d01a603482b9010537661e681d69baf1f043514dd38906188c87980012189020e3248082821301240844c018b920fbc2b086d7105e3002514c0f3145137462e683f703e5373601c862322e504ce14681328fc70c743f14dc78072191c8968fcc9b871c040534dbf86661ba43844db7806e023a253c65321e11226244803f094d36ce15980ec911322242064daf97062ce40638af6916322c42ef4da9879e1ed20a5c2f306ea052a6d2c3cf126926de03e88e083d30fc40f445238eae148a188c1bb062215cc4db4a278b86289a409c37b1025368601b91c29adb0fa46b6430186f60c02196c3810659104e1e68412922f04ec48b4121808204826cec3cb220918be31791dc875b0eb4001869307360ab26ccc5f92191317e2d28fc48be70fac2f9451987e2146221ac07b08692bf620d916c922301c448843a387860e8a574c3eb18bd) (ReplayFast.packedGroup 6 0x3c5a3c5c0c51abe216469180650072471213cc0c50f4a120c61487ad1819068e062890723fe3ba40d1878b1dbd068e062890723fe16042b984110a06367c73284d5180e3b8c32380c523fe3ba4313857b074a15cc383866d11e223bc479906f218221748b788fd22e6345c6a980010346306c7e8831b020a07fc6fa8279207a360c142898505d2154c0798be08823241c21f84110f22119c06291ff1dd21e2e903878a8f23104448387911cc934d6614873718411e4602a80c50f220c6c0d081ff19f2089a3c8cd9f018a47fc7748e8918361e4476d4c1b980e03148ff8c1b08c23b7a60dce891dc60e741d287a50c8e382c38388f310ba103c6fa8c17880a306c60a86a105d923f601f88fc980f03148ff8ee90c72372c3c5c78b1d111046062890723fe367c3d4839d074a1e946038483090a34d431992071b7236ec42c86c11a8e350c38a8d63082212bc2038c169b7718cc06287a90f4e082c78b8e711b76185432d86551c8e37fe8948f129b77279423084dd1ded36e6062863323fe1ea43d387a50416357c42c8f171a46189c0328039011e1fc4837917323763c4c32a86150e6e27ca6afc6330f521e946798d5f00721b0438a91bb1ac534d62428483018a47fc69a8dab018a47fc42c8e951bfe3c0a6d5cd471ace1e3c6ad4d35818a10fc6e5831b0c7207fc6af8463034a33e606f815699a33c8c2578c1e981b3a6c06289df0f521e9c1d283ab041618cc30a865b0cae0d6c7278f2906763032603c0c51b3e1e9470949079b3e03146d58cf9120e301c61080c50f4a30a463390ce920f36ac67c8d9f018a15cc2c084d50a12141431e8cd1120e36c267cc0c5090612146da88591a6933466158549184641fc3ab8dbc920f1ea43d28647120e34d47ee86ed0e0a1b046da49078c3a031442c8db51b36120c8528906980f367c6d58c070f4e1e943a48dab087e03143d487a7073a0eac105832b045a006c02580510c2a33e42338d35235e19546dc4c07818a0e742b987a50756160431c863d19a236d46dd850909063084614873d180d387e3c687991d3538762888e529c2730ac3e08c289c1f1e9c33283510ed1371e31e8dc69bb728d47574dcb80aa474a302c77b0c09371e06287a70f4a47fc28287489b3f03142c285730942216424f4227818a0ebc1ce8227045a18e41564d95857630125fec1c51bf50ce63b9820b0c7e22bc72180c5067212d252bc7871e5128d63c187751d06319c75d498d9e4e1dd479149038eea34aa3b8cd271a060ebc1d282d90ee2341a3b9c20b0c66240a3b8c2bb17f918163b98f0a819f1e9c331898c818b033c06286051d85031610580c5115e18f4302825704b63b7c5328e888c9f19947438e1f1d91181606780c504ae096c10586050c7a22bc7438ec90c9e3a8c70886651c3d193e10580c50c0a18f4457825b015a10ac23346058c0a031412d80ad0416193c3b88a350cce22bc708861714ae365438291e29b2b3abc6ea8039090601846784a57810a199c907846a91c73a447418e9b1b3e1c144714a358ee21a4c3278605019e031412b825b1d0e3b2451a8e6091f300e486d47718ee2193c30280c504ae23e431c8e951ce228d68f08e0a91f31dc406780c504ae082c71288af8f521e9c2128d948ee3033c062825b0f521e9c1058ec91e06109433388ae8c9f181406780c504ae096c3d487a704161904708864f0ee23b247818425115f18e430a4771818a096c12b86050c823844056820b0c9e1ea43d387790c721dc23bccdff1d29193e32786a28ee3185421284668d473a0c757878f1d75193e2f680390906467c86245f791f217dc35140cf819e181605680c504b6347c12b87951a15033e062825b019e1ea43d386050c82193c3258f0f1e0e1da411e86ea8e9743542204605818a096c12b80cf1d220194302863d0c7e3c2c757877900721dc2302c0c504b6095c0678e9100ca181475780390e963c2c3bc87719e1e069c28581608e9700e4062825b0f521e9c3d2874b0e92086c26a80910fe241bc6e684311e0611ec3644605818a096c12b8e910f4e1e94708866514ae3c3a067c0c5019e384433286050f1e1e643c18eff14963ca2310c7110df239d2302c0c5019e384433282570c0a3a72067c64700ca031412b80cf1cb247ec74140cf8f0e033c3108e7900ca1c3c6e3462180ca1e9c3d2863d21b21fc4837874909aa376a299c595099613b423785bf1631033e3238621019e22ba1abc3250441033e28580c5019e372c70987a70cca0d5c3b840cf8a161e9c29980cf1d7d069e3d380cf8cca1d9a062c0cf018a069c63387871c9d1b0e3618e3f18ce393c33987751ca519ce3d386728d8710943d48585076215ec2b9820b0f02394c396863d0d851bd62bd8423041618fc2b987a90b0a0ec43968e5318ce1dd472746c38f1a393a341ce3b18ce393c30d91e10dc50dce3888d16834f02b40d380c506e61e1c69546738cc614a43b3437398ce033a0d3c0cf18ce03140d386e911de033c37a89830d06211c1b0806323ca19243d487a51bc619b437683730eea359c3618f1686e703140d386e911de19cc324866d0dda018c06786f5130608ec341884706c2479445084a70a1628d46c4876b0cba0dcc70782211ac536263d487a5002235a4361c2a50d8528d63d486e10a723c9a37ac0c5019e319c6c480cf018a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3142bd85730bc638042ec8c24851f082c04188af0c7a16042b985030a12120c38286931b3e0a3c38c87231df50a3e06285850af615cc2c0891f051e139c26e8dad1cd2361450d82e7081e068418d8cf90ea1103e6fc8e69073a0e947468405881e101460a428f818a3082041c50909061c1434984251b3e03143d487a704160a3c32f86150c7a020c72784570f1a38fa041c6490cbe1c1430c87a90cda23c483790db00023834041448780d210943d487a70416347c693865f0c2a18f469587750f1a34bc3398d1a80d314240348d0f09061bcc36686931b3e0314147c719184d01a628486f30d9a1a4c6cf80c50dc21ccc38c80690906309a034c6190de61b341d783a5051e041416e8d7b127201a4719428f8d260ebc1ce82ad1a96121c1478c528e671d5431e85091b3e1bcc36686930ae6160472e87191cf2120c22b87331cd11d5602585090de61b343498d9f018a0e9410588af0456397438c905d0906332463786d719751b8628486f30d263abc2418e6d1d5e1b346cf85730b021c6422b8ef30dc218f478587338a061c8e26e8cbe8dc3367c36680c5074a082c45787331c86417415d8c6e8d37190432a86570cb63b4476c8e370d021c8c10487e08c0b018c04142e598ce19ac302425384a6106417246979e2e1dd433980108d2b28d46e2450980ba3b0c3b98edf0a12017476187731dbe10943d48585076215ec2b9820b0c7a1cb46338e228a731ea43d28d8a8a133ba43ba878d1dde19cc76d432b950a1f0454541ff8f520ebc1d286e10dce198416b41c595461f0454e41a78f521e9469b41a399762a3c064c66f0c2901766cf80c50f52068c75380c91b4647fc0d38eaf0c8e378c0e28d4b10b23acc382866d11de23cc860885d1cba0cac6e5831b0bf207fc14282e90566017425786eb1d6d017640b8fd11c660174128432b9bd239741ce83a50f4a3a0c2078c16844f01ac2588fd0838b03040d380c5034603246d191ff00aa089c18d86a2834f068c6cf80c50f521e941058633034e3acc19586c08193068c062839d0ae604940648eb310b2352c0ef87a50a121f040e28bba8a132ef40e2c1c51bd103260d181a71d5e191c753843f08ce03242fc863d0a123afc34a85391c651a5675d8eaf024a094c3c788e28a13068c0d38dda8193069c0d18eaf0192141651a8ebe88234304374841d04121c24253875f0ec21f846248697185503260d181a71d5e186475387a90f4e082c20886150cca197471980c91d6d10460d381a31d5e3a9c3828693018a1c7c4f741a78346367c06287a90f4e1e9410586330656069c75f86570c2a27cc4ef869b13dd069e10580c5034618cc1958ea71cba1c2c62391fd0eb21d5c2238e328347367c20e80c50f521e9c3d2820b0346010c0d38623082218cc28284831852277c4ed8c2b218a185444686410caa195c3378c270de61a5479387550fc114162088633034e188c0d18043024a367c062820b0a12370426a850522e6225c3fc91c308c2345a284c1250f521e9c2b987a50b02142477484e71a6a30e44f2869b0c2a19bc61b4411834e068c02181251b3e03142b987a50b02104431e85090eba191c3c58ee909ce30e4610869b1fa51e2e86d90610f591d7676f8f0b0906139c6104411834e188c0d180431b3e107406287a90f4e1e94105878b08223b7c2418c2913be276c61590c5184e1a5430a888d0de619043748f070fc243b432e8e431e1e1d7438444118f16069c6cf80c50822120c3828c268823191c0d381a30f4e1e94732870708211e2e0d385498d261c7a0d3c1a31b3e03143d487a70f4a082c0d38ee30c721b04376832b1dbe191c208cfd309aa139c3a48ee886571ea43d387a50cde185413cc9f30f8227da0d3c1a71b8e069c21f82790cd6118a13cc1a3024a069c2828d9f087e0314208898509ce279423284630a9236ea0d3c1a31b3e03140d38279065610444c2862709ce27942a48f031b761e2a2a4c0c50f521e9c3d2820b10b218e46ad86150cde1b02208c0c5090a30842738f1719a24374785432b9b3e069c13c81a3018a191c19584851fba308438884e71cf10cae0d18d9f034e09e43238125018a0e743d283ab130a05b42738775111a30e46108fd321821ce43768711097e30246c488170656383c71642798f4e1e9471041a7834604946cf85730b02142413c8549018a069c20887910aa630ec25e8c2c8f231d5c2a98c45097a30ca208cc2b0eae308a0d3c63d018a1ea43d2841110b21b0436486ed050a069c7878d6921ba002c79341a78f4e41fc0d387671cda390c32e91291e0d1046781907f002109e626a86470e1a3f4a0d1cd9f018a15cc2c0890723fe104426a850303461e4401f848513be30ac21885490aa622348378c23184a1ba4478875704f2303460386471fba130460f4c0d8f521e9c3d2820b0c66185432b866f0d82004213cc0c523fe1eb4603920704f1301e78781a70ed6434c72147918346031448391ff0b0215cc20885031b3e1e943c884831c251eb632387051f991e4606291ff0f221eb426a87a9180e372c18d85f90c7207fc78182851ce21c4437188f111e641bc42e9173000244dc7898fd90dd5301e06291ff130a1e4460388591b55301e74a878f1e0526160628f1710b2359a3d6c61d0c4e3c2a3c8c4d5018a47fc903827908c2357c3c588590c4e) (ReplayFast.packedGroup 6 0x19ac21f805d1c2219a403480c500ca08ec19e808f00660bb442c8dff1ce10cf63f78dbf14b90bb66a191291ac508ee03480c51c8e392c42c91af1a79072e02e8e110cba072c11d8e2d1ca61a0c3c18e2e84770174708865d00d20a3c11d8e7f0f06260c72c423b84761c82147c66b00ba18fc062803503fe21640088db50f06372c74a423b80ba384432e80c5096a0a143f787f30dd2430442e870901da129c17682b306d61d6c5178e9c83ff017431f80c5006631846e5835083970174708865d018a214c69787831a160c74481406980ba384431f80c504161a4c034828f0396347c382823b03fe344a11dcd07075e0e94457865f1a061c6469382d91b2907fe062805d096a1a4c1d7839d055a3844034828f0396347c38286190c821e9421f81ff1a060cf432e866d1a5e23bc071841083ff0a3c03481cb1a3e1c14062805d0d2618fc21187a90f4e43b438c8d27095e30ba0e5c05d0396031425a8693075e0e74156828f020a1c7c0ff41cb818a017425a8693075e0e74156828f04761c6402e80c5096a15ec07191f30d96072a202c45300b90a3e02e80691c22190433587730caa196c147845f067b344c6838d271a061a0425782bb2316205a034c693067a01a21a8cd5b1ad21e0c6a3433d80ba3844129c66f0e3d01a60348089018a017425a82851c22094c19c828f08d215ec2c086550cae196c2988351080a0cf47348e611cfe12bc2888cce880b15ec2c085311c6e38fc2578e1d199d0cf6031833c86a315ec2c085311da23c9c77d82e78a2230f2147c70b0de639b432a8e7484a701a42bd85730bc61c140e540c99b96141a034c0c90e0a01740628253096a1a4c1d7839d00d20ab2064c0c500ba12d434983af073a0ab4129845b019239b2129c05d08b6152211dc7050de63c1a0e5c7a502b6071667287c919bd056e3e990ae81931c2c034c0c500ba12d461780e323e6309c2a984bd1881017610580c902b622bc30b80850cce01743b98069011214240e28eaf0072120c86288970ff2420c235852b236e37520e2c0c500ba01a42848d9f0f4a071424180390e0a30ac61487c31a71071610580c902b622bc31e87730d4603240ad80c510320d44282415b80ba03243b980690a120714382861902b6397471980630c0a08ec1598e151d6d056e284805d00d203243b981c50e0a23e483788f10ede38b4361815a838b3abc72180390c46120c041d15721890176064877300d2142402e8eb31e0600e430e80831c8e39c4067c6490e223192041c05d04161e9c3d480c9084a020c789865f0c2a18f478b80691d6600e43b98f030a12031449c891f056639c46c6871100be023c3f887f320de21748bc816d05d61dd477b8db5080200443bc81a5232d020e02e80c90ee63c0c10580831c8e22bc31e8f170f1a3bdc0428667210614a470c408380ba3acc06487731e0618740348063047639c202ec08301921dcc21280690a12367c06287a70416216431c81a70a721aac457865f00ba12146ad8d631a8634f430e864480bb082c06486390ee6017434a8eae810703246cf80c5075e0e9410580cf1d66103c31c86cd115e397416c80831c65033e0648773084a01a46cf87a7041600e40678f030c72069c29c86ab115e39b4320865f1c863c1c0d1c2bb1215033e0348039011203243b9846b1b3e031430e90bd111a41bc37488f11856033c0d384870dda35d2067c0c900d2068c723864900c608e41998759019e00420d1c0c9041622bc31e8696819301a4044846700d2017475180390a12367c105863301923b343118483218a224447d81a3050a072c0e28ed083971bcc35241a380ba3a8c28480c91d9a120c03480390c46431444686e90c66106c06287a90f4e082c0e591310036185432b865b0d363b6471b8ed5230e0c7474340698a12367c02e87a9075e1e9c1ce820b00d218cc3b98ea31a2605ac12980c91d9a0ab424181c51da2068c0828404838b1ea43d386550c2a1e940e240c980ba1dcc75186330a12367c06287a90f4e1e941058859034e353c24281c50191094e02e80690ee639842848d9f0dda1c2c0d38ecc80d301740348d130a1201747518ec905ce3b340628e61051e353c1298e371fae04146bf4405896635fa129c05d018a14247518ec905ce3b3473084831b3e0e741d282531d0e10146f7425380ba094a147c7050c3a122450d828f1da2247c6bf42e780ba3a8c2848d9f018a21640d385391a9e39843768285007e12147bf889120de202447891b51afe0a3c48f844d1da10a3e6fe8fdc80d314246cf80c500d20a3c1738d231a1e21640d3848719e61bb44c04487884a14246cf80c50f521e9c10588590c72069c30a86ed0c82197c7ee8d62881f10943d487a704163acc75b86390cbe1852173c457084a367c3d3820b1b8e0b9c3c687811e2e3ca40d385390cc61aaa173c4250f5216141d8857b0ae6082c77b8efd0c721dd43968efe851f01a421285091b3e03143d483af0f4e0e941058f031d5e216431c8d5b115e185473684851c86197c78382d901070aec5ff4069884a14246cf87a90f4e15cc2c0820b00d2121c0418eaf1e0e120c32f86150c7a3c2c22b8ef30a061374779857b0ae637ec2f185d91979020e0418eb708ae082c3d387a9084a197c30a863d1c35020e22b80830a12120c147820b115e18f477e85091b3e)) (q (ReplayFast.packedGroup 6 0x130667b883f09d9124613b80f31145122621384230b6203842504487897e1242234c5ab08531ae47ff44118d721ef21d8c3b112c1077e1ed81de881f02ac0d443b1876229ea202c5b12035079617883690eb607921d8c34113d90a0e14186ac875f1f6453f4311884a108c18843ab8f9627da1d2c82505210dce3e587d515c9099e2138423207d08b6133822c85d30dcc30385ff084a108c174434d8b4a1e94213842906990ba6174846486b70e941ad8ad8874b1f1c1ad8ae4869b06f41a64373884a108c231435b8fa21f0456f4351874241da1a7c3f724090d362e68588867b0ff4886433b95562ad43e68a6e86730ff481e431181561192176c4250846448a174c0ad0cf90b9e25e89b085cb0b9454784c315550b9625e84c1153104ce312813281df0d3407742d98bf2180c36242af80c236da147c61f0cd908ee1e6847c82971d1c0a541ff8c4623f20e5c1cb1ef614547dc41cb8a2614447be41a78c4a37720d1c61f0dc5032632982de818b01148b940a78b4a377a034c05900ba0abc094405d814e01a476d805d1c22031442981a31d120c74774878d0eee03220d1c7850f32032677786571dbd029e0648069014e3b7a064c45b00b9029e05380691d122994525805c814f01740648e11014e19940628853063a295c17280c980ba3844053865b00d23b7a053c06900ba029c22d8ede814f029c03480c500ba3bbc429831d0eea3ba2053c0c500ba214c18e805d1c22197432b866300d239947618ee91c763b7c773861b233901a602e80a708ba01740e580c9086e01a2064c0c518661e943e08c3080d3017470880c90cba198c0d1866b00d207fc38e81a683ff3b342578f128193068c0648deb03463794064c1cb014e017431f80c50ae6160420c80c88397068c33580a7018a017425a8e110c7e108c3d487a70af6160422991f308ba072c87686650c4244742988c37185e30f40ff84af0a7e3b120ffced11e4e144477d41cb80ba47cc31f80a708ba114c0d1866b1c22031425a83af074a072c31082d90cd244743d28c47185e301436b8efb20e61e3479141cb80ba47cc053845d08a6068c0348e11018a12d42bd85810cba14c40e58ef71cd23bfc35d8711187a1d5c62341cb8af6017431f80a708a611742c08e110cba14c48f981a300d2031425a81cb047607fc8ff8dcb1c3d072e02e863f23e6068c03480c5096a1e9c3d28749039508ee2bd805d0c7e029c229845d0b0214c48f981a300d2031425a87a70f4a13843a4823a83ff369c6cd8db503fe36f211dced51e2e39e479481ff8d761c4417341cb8f1a3c5c73c86bb0e2230da0d1c0a700d2017470880c510a618fc25a84230af60e942b98581080a117c22e8f031d923bcc42c8d5b034610646e583111e16141c6d891f309c21aec0e581ff0cba3c3c298851117fa2f5a0ffce431cda0ebc1d282d91e0e1c0415d8c7483973bcc76487a90f4e15ec2c090ed0cca3c1c7878531095e144466641a3814e017422f8e6d08ba3bcc2028ec91c223a440d18e430cca1e1478741a3901a44a4787865d1e0d029e02e863f018a072c0538dcb047607fc19c805d1c2219047648da70caa196c01a8e611da2068c71b41ff8476031402e863f014e372c429831d0396384432084b5050a108c3d487a7041607fc76a8da70c3600d47308711019e1b3c71b88f311ea43b442e83611da20ba44bf86bf056635fc6e7834f1fdd07fe105805d0c7e22bc05386f500ba384406288530476082c31f857b084615cc3d4858507621cb4053831d039601a43208063051e023c1b088f5089e389a053c1cb00ba384431f8423018a1ea42c283b10af60e942b983ab0416029c6898d0b115e1cb432f8d0306b634bc19d8770814f072c02e8e11014e196c333864e814f072c062805d096a0a1470880a706723b247308e370caa018c6e18ed0814f072c034805d1c22190406282ed10b2029c6a78e611d0e38dc019890b0f060aec76c865d1da1029e335805d1c22190406284b5050a18fc21187a90b0a0ec42bd857304161cb432f862103fe029c72c8e99034638ba053cdf100c61e0c73f80a71e4d0bb6062805d096a0a147088ecd1ce23a54723865f0dde018c0538f12839710fc02e8e110396196c234823b00ba38440e586650f52108c3d3863f21da196c19e835105da3c9c3c18e9885db0d44310805d018a12bc17691bb185e47fc27b8c61106a1c6219ec0c500ba18fc429831d04761ea421187a7039643b4708865b067a0d4603480c51e063c1c42c91af1ab50cf611d805d1c22072c33287a908461e9c31f90ed131a0bb60328069235e44dc30d8984847701a406289771a45072e02e8e11039608ec68383730e02347c32a8d268477072c376806900ba3844062823b0e221c0419e8f071e260bb4725433d80ba384432080c50caa3c0c72188591ab600cc895890a847701940e586ed00d2017470880c51ce238b442c8d43006608ec7368621011e1fbc3748db30dcd08ee32a86fd1ce9072e034805d1c2203140e5833d047639c473688590caa350c8d78e748477017470881cb067a01a4062823b0caa19747818e431e1e21640ff8910847708ec034805d1c2203148948f131e0e0bb642c865705da3c9c0198910867b0ebc1d28d071a06347c32a82d91a4e12bc15d866f18e1072e0e5833d1a0e340c8948d26867b) (ReplayFast.packedGroup 6 0x632150c05105420c8482440bb80a620d421e863b0f75005634480bb08f100160028014829b00140a64489800a20e2240c005116d10d60028d60884f001446f4187800a061a212c0050a5d0cc600283308847001425c41c1800a0702204c0050d550ec600287a0829300140a443af800a44fa1adc0050d510d360029134829f00140a7433b800a21f2195c0050f110bb6002843485d3001488142e7800a12520aec00502b90b960028614805f001401742398c92018c01b82e50472024430f915f0fe10b960318037224108b602a88488097012c11642df89024842167c5290bd1066e08c81970092066a146c00517d6265213cc65b04c225f2133c65121c24792115c0631b6d088e1d38399064d063600280d51b01054e00280d91ee904260028109005e03440a94183800a18e425c41558f921f7464d4031975e2fcc0188bd280370dd43a640058036102c00240c982024452016c8c1115100a61fe82ce8047173c19c400584f2001400d85e908c21c740118005003617a423082790a9a08ac30384270c22108c3b3833b005a0b94014886901923f043bd8fc6819308ac19d84250846253c25784851f5d00b67dd877b1f7900a613c84251e923d2c2578f468047006c30685ff0a26060a00dc22b003500161158005003716241d840058c0e18442f4854d05d21d9c0168023069a063421282790aa6001430685ff0052006c41d84891e3e34fc36282ed021e040c3a68515232605544a98223019240048078f411f0e3fa432682de844708ac20489d8819312bc8028ff11e8a03247c5415584f210947dc8fc71f7a12bc146401b8b4a179c2be86070c2217a42a68767005a008c1a6818d0f4a109421184670aa6006c0aa818304461edc6b582670a2a0d7c1798849064d099e13c84251f723f1c7de84af12a5088e30386110ece17fc212801b08460e5c1ca87fd06ba14547dc8fb31e723e547d68f7300ca234a0c1c22b0656088a002c22b000a0e2c0c182e707620ba400d80290d1a099c4fd8bc686570d34174c22b06550b9e11585888307001430385ff084a108c33e8466800b0bb411583af000a0bb41a6835a800b0ba4176822b0c1a17fc212802d0046108c17383b10a9a119c0c691dd030600141118513907612243628f1f06b5001613c84250846099408780051f3a3e647978f9b1f3e00e48dd400584f2109400285131e6a3ccc79b91291e61144e13c84251b6e1fbc37485131f6e3d3c7d14513804600a48ae80ec800b09e42128f8d1f2600148948f8e85d30bb417443ab81d6144a115c22b07560b9c1d845139ae6269a282c0df054d08ae1d583b10af608ac13c86b90e350b9e3ec8538851b10942118f391f723ecc7d08039242908ae146822b075614e41d842e5820a09e42a484af09623d8a146c3ab0a2508ae11583ab076236942bd422b8bfe109400d842305ca1414233828d000a02b4115428d8a0a18342ff82e70d8a0b9413c801b005214c478f80e9051a40648098f550dee2a6450a80c7132d0a3617382e50a0a0eac1d8828d0e0614e63e48ade851b09e480a828d0de22852146c28d1ff114c617383ab0a71141617383ab076214c430685ff0d8a181c6d48fff0b5619f47ac8d6a85cf15cc172801b07560ec4173802901d227743e4801b005203a44cf8aa3144217e40638f5285cf0eac30183b085cb0eac1d882e505ce09e430685ff003600a42b984610e361b242828bc68ae709e438e42e787560ec400d802905ce0f3c172850501d20434011802908fa10541fb810285cf18342ff86c908461094232846302d60eac1d8827905ca19ec17385810ae612f45018585095e3fdc1468fd48b0b3ff41468fe28b0309e4212901f201612bc4f14573955e2a3c3508a06875717a401180290ae616942c0880f1b3a040c1d5835a8b0315cc2d285ff04f2168c30686c90e360d6a2b9c5e90ae60d3401180290b0217c423083108b0309e42f385cb0b0214542b9834d0046181c30887670bd200a42ac85f102060eac4b285850e1a1bdc80e4585a02e1bf481245818ae60fcc83b45738bd215644b5454984f210947da8f6109663eda1d5c279021e118438e437381c6128213cc60d0c0e09e42c089d105da0eac4ec432b86e60caa205c5590bd109e620589d104ce0bb413c439d873a1052205c5490c1a181c30285730c1a17fc00d802901d21b244e88585076217a420581108c0b203c37545738a92183430383cf08fa1baa2a4c585076217a430b85730c0a2a2c30b89ad0a92206c81b8ce701d618822a4c585076227442a4868d0f822a12310ca8b0b0a0ec44e8801b00521f04542868d1af9185e2c283b10c1a181c1b886ea8c0b274417683aa8817118438f44098812102c7f943118206043a173c425084614f4232831105ce254a301c5050af517e629e831112e117661e491048b0b16142c4c7dd0f922a2a2c2c60d0c0e1bac2f8857a8b0308ec375457b8f921f4c572433982020ce22b9c559044515264c489ff0b0e29a229cc3b10a631f643e98ad88a5341a427d9020875f0ebc1d845158e261d643ad8ac687530f0c1d445138fb20ec21d7c7dd075d144628385608a131adc78f4507904e177a282d0690bfe18448109077082e0fcc4fd915b05da0c441c3450380ba460a273c59909c31cec82544dd87b21ae43da44c387b219fa133c5af04cd))) (q (q (ReplayFast.packedGroup 6 0x1c47d340838f1e3f22038c0831e7201c47dc853508a63eca29acfbd0a6a3d940418f391446135a29ac0831e7201c47dc8fbd1fae11647e140838ad63f0c29a8fb30c56018c7de85f7010606147e3847b09060a148ac80108ad714d47d9862b0ad514d601b85f51f86187c29a45f580e216062288fb888e320f41b0912e80e301c42388f3880e33ef401b85810ca601c48948fc7045619543f887ef212a1ba40d382370f4600422c0cfc30c3e11c479c856b806e14d60678fbc88e33ef43298f671eca11c47e1828709ad11c67b38f6508e2135e0828f4c88e3288c22f8fb2850f1c444394207806e081c7b280b70182380c703820d00fa00bc0a785150226047441a8f7d1f66018420d862b011e06148dd87f1050e3ee483787e522de160c23885f50b02165422a85351f7e16d426b856a8bef08ac87386328bc31bec2f0442f8f1e3eb2003c4830d021be4321861d083612bc3518dd321b6160c217889b000e010c7ca85f71ee647fc7e446a3895e1a04446889111fe23ec6eb86d88d3b1e647df469b8f263efa34bc7991f59099e13388d31e9a14547b9469588b611847d98f390906188c01c806519e11a462cc812d09d9148e1ed8d9289bf0de43b543ad83e207bc2b684de85af13e441a4249837e0cec1d6418387f209ec16b82490f4a0f640c1833b037e34020c1c3d90f4a0fe413d83ad2142060a14ec5c10a45017602e829c8b0b152c2c242bf87d20afa116c05d0459139e09684e68d130b8c514468380c64792094c05d025119fe02e91da8cfb017436d467380ba2122319c0631e9d052e1ea814a83d317240f4449980ba468a00ac4990029012e319804a85ff0f0c17f466993662372332c3cf18bd17ce2e085f28a3306d428c414d87a6053208ac39f10ed00f601e81148cbf0e0449e465d8fb21f24623464f85f21cba322c6450735193623e8a330f8228c2322c3d90cbd18963d28d3a8a0b0f5c282406d8c1e1804107820b054e01b46c741df8c4a077c3e88a808c4b077c53e45e38b9a15642f143ab8756269c7b182bb1eb918564a48615125515ee4eb897903ee2682269c57b12910e6e32e86450c9a134c1cd864f0c4a1f1c4e344d38f8e2b421cdc39b0b4a24fc332439b8b4a0e6c26990708ccb184c30487671a5219340f087a50042009c3e38a8715622b0c1e785f120aa040c51983f30da603cc531875b1ee11916326860f0c1218040108613004e29f446d85f10c4a16943728a2d0206270c55485e701e62b6c2e586d7157e1d9c32246638d263c7a1b3c36705e2355a32fc6b91b1d10461ec84108cbb1f643e48ada81870f5406146578f96266a312c1bd0f4a1892327c7c7150d19363e587db15b507361dd859d0399153e2a785e88c771f2c4e3461583ee24c2306c7cb0faa2b82301c54d0bd115ee49581fd12b91036170840c857f059415f45678f922a1a2a3c2e107450dfe16182bd1fcd077e3ea860c823f16cc0ef404d809a105c1be837f126d013608f804d13e9047e08f804d8f82013208fc11f12d9013602683f70a8e268408f89308aab1e7c48e886b01260d142b386148a8f151c4b6811f13e9151e02683f50a8e155408f89ce8aab0fd44a045478f3e06d402683f507e60fdc1ee85550c0615ec2a383dd12861e7c0da82f11a9a24ea301c63b14bd15ee08f8555009a0fd41f983f707ba180c2a3ca370a8e15ea08fc0a9023d180e02683f307ea0fdc1ee89d50f3e06d417885470c0518ee50b8d551481151e30986090ed2183c3008021004e029c3a785470dd6040c31d8a4f14aa1b5c07986458eae3dc231dc79f036a0bc46a68a051416184636b80f31f05180e6a686028af71f2452c45558b9201341f983dd1242155451b87590f7e1b5c51e4555809a0fcc1ee86110aaa251c49085c90eb21efc36b89508aab01341f9855510da15ec1a085e90a9e279a2aac6010c26297c053874f0aaa17a2308c6110f9218ea320c74f20d118ee1a089e88c231f244ae46038f92283a1dac739148a1d6451b439d84621efa108c75914bd01361ce8019041e00841088027076a0f3c30883b30006013434987b901d10ed61da863b082e1904322860304d224da301c6930e3e180a322c0ab0c75190650b87c1143918ee303811f12ce1f044b643b5800641544fc83b5023e181e4f887c113e90ed61e6892b079218ec015841706ca0ed4010893706ee250c4b38607128e167c3d782f1122a2464435886319f625542a3819112b237442bd89308c7725743e989668c731f044cd411f841a082c08f462587ee0f3c82a462192e647444c8461781522faa30ac2bb0f7d18460dd87a507b64152306c7db15ad181e4a1873912cd18162de85c90b8e334a301c9630d3a259a2ffc39506b117e683885710d21162625f8734814b029410e826a8b0b1d1c81d45818cb21fda2bec3f720ed15ee0b283690eb60fa482142bf8a7e0afa2b9c79d0b2e21ea2a4c5cd092914e61fe810103dd14c64fd84168a370f342d381c70a3640aa297c7c91925146e6e885150a35060e13d908505ae414c0c182a68a530f543db44c18b3204b426044b5918220aa151c47f096a0c74138429d853a0a8c1d94161806e0582041c0390105145605b804f0009144e81e84df872a07720e0c1c10d0e1cfc36440c58c56137c06244b9913e439c89744958b46179a190c17102f6) (ReplayFast.packedGroup 6 0x420c7dc403d9c0a02041168f950d0a3eb40008fb31f7a0834032826700b63d92019c033136e238449c807700b23ee2019cfbd00023ecc01992071f2a18ac02286851efa00f479c846103423efc22c8fb900de01747b284b10882226c8379173227613547e4831f071608ec0ab405d80023ecc48f81051f4e3f1c7a68701095e22d201ec0011f6600cc9038f950c5601143428f7d0cb63814704806100b63d9442082c91f4e03bc01e808f030a3d343f88285016e013c0e9813080b703ac16a40339f5a00cc7dc84550f2e3efa019c0331e720194702805b00fa247c1168fc71f2a192c0b0405b806601667b28f3900ca00047d980391f7a12c43a5808e8067083403b804911c20acc02c811908b200bc07d8fbd1f7202c47b2806b0065016603b88e10566196c4be83f91c0a12647ca8049041a00047d98f7d06ba0bdc01780b108b23ef47dc806f00663d9405b8fa7006f288c7a640338962449c220400180023f0c019845f1e71000601b8fb91f7a00047ca8059114223d40d18fa680b300047ca80331e723ef401b8fb90c8e089c7b281051f4e0a1c7a6400180663ce400080591f9214040c59177064a47fc81680af02ad01660198f3908ba010201bc03308a63ce2019c0591f86160400080591f8600dc7ca92071f5a381402b805b1efa19f47d080630412046422d8fbf041604947018e091c0e107402e8f6500f614540028f4d016202f40198095144a34740b487f10fde142c28688070dd21c241998337066a065431681ed09ea47cc23d80cb019a0f0c13b839280bb00dc7ca80591f863814000805700b63df433e8fa11f4e14ec676405b800201647e1845b1f7e00dc7ca92071f5a02240af81ad00b63ee429b81cb11d23e8412d8b2280b701642288fc2806f01647e1858100b23f0c22d8fbf00ca10fc01b85351f42016c7be81cb01221fc43f79095218243fc220864b1f8e01747b284b11f7901761698fa70daa069c008405b8a6a3e84106800100ca016c23d803700ae0464040802f1b4202c43f887ef0fe6201c84a880b11723ef402e8f650962208c07b84c50bda3e9c171821680bb083428a8fa723b23d3202dc03b000201647e1845b1f7e015c2288fb903163f2402d8fad0c623ef421e84d504be1a147be8537039601941578c230fde1fd486088d5088212f42a2405b8c5200dc6d083072411016602d8fa11f7a017402c8fb91f4e1c4454b405b80e2016c044800100e63e5418d887108fd01ce7de809506c223d4324870d051d01c6000818b1f921e347df84f923e601a629a8f9480bf08ac7ca405d80ba3e5202dc00100be016402d405f8cd602247d68fa104e208e47ca91ff0105016e02e8fb91f5a016c7e386470cd602247ca8273006e247c7b288231f7901767d380591f720004702863f00be3eb402d8fc700d23d34019918d0022108c3c78fc9031645dc395805d0d760b4437340699f721a74323800105ae1a64008405b80b61a7202fc2571b95016e032800109f23ef489b91af0c323d3441a801080b3113c34d40418f1a3efa01dc5351f4100060008fa6806b1e4c7e140018002117402d8fc300023efc01d8f950082106401a404182663f0a01ac78d1f91000679c80011f42016c7e18f73006a00ec7ca8fbd019e186c30c8fc900220a8c1528110800300ec7ca80011eca016c7e180411f8e247c12b87951f59010602d8fc31ee600d401d8f951c0a3ef48dd8128807700047b2805b1f863dcc02080710c3e3e8401d8f3900d2004431b805911e242548fa88d902423d341428fc9093a20d40e085e11f8d01667e1805f00e23e847e180590cce0b4c34386ea80d33ce40388fa11f8601041098707034e20f484a836111e20a3c15786431efa3f1c48f8de106dd00ee7e1803b212a23c4229805f9f72068c7de403ba3ea135a000c05b1f8600047ca861f00763ce42298fb91f7a089c8a086e2807700047ca80711f42016c7e18f730082017c897831900761fc41b08f4d0022425447a8637093a20d446c8121050a3f240e080599f8e190c37d828e807700047ca8f73008211c40d3400180b63f0c7b980b3000200ec01a8f4d1e7201cc31f80591c0a096403b806910b2140c7dc80110cc23f1c25b84e3120a22847e840b38c7e016402d8fc31c0a044c79c81eb04b201dc03485031f7219840358fc7096e3f44059889d1e9a240442c84e3002107ae0898f3900b63f0c039cfa1113e211c450845300e63ee2089c05b1f86381425c8fa1022604a67dc8129089e095c099c6971f7d044e89787ef218201ce1138fbc80b716047de805b1eca01ac7b984b1087e381422f845b1e723efc01a92151f4202343f887ef212a430487984410bda072c04086850cfe3eb48a38f9480b73dcc089807b00e601fc03e8f7d1e723ee47d0803500b615aa089c56b08a23ee47d381331f2a117c79c8e050cfe3e847b9803500c614f47018e091c0e016c0b48f7d0a16143c28680910fde1ba43198fc71f7a018c04887ef2182205c3748709066603b4159843303da07ac15a841d0412016407584ab053609940d781910226044451280c1092e17bc334858b11010a6e8988cfd07a2044407c829b090104ce7de8f730a6a3e847d3865b041a0104318845f08a23ce40888fb900ca46ec099877d1f8e00447e486870e2a20d424e82e70d8115ae22d8fbe8a6b)) (q (ReplayFast.packedGroup 6 0x17a435b89350af21ecc061849e807302b408840358eb60002010c04100720084322804d006a00ec322804d0c2e0dec524838114720bc405483650b4a043c2f280eb14e6217c2f189a8806b191402684d300861852010c03900820834105804f004226a431080350c2a011c135838114920d9451c810f05e203ac42f854f14e5008620b8041009a0f2c32682b3009e00840138311009a0f2c036864d0566183c30482690dd61c72027c00b1b3a013201cc60d0072195a025c0eb10bd011e020820d0416011a01cc1f70c76010c01c4047806a3c6430a40458cf609b2021c5cd22350106303804113ae191402640418f9627d201fc20f041613fc026400b80161834540403d807200ee2b38a7680731f743e58ad0806f031c4878586806b15ec054861480171834005403395c21824309876904220002008c767001b1d5c000400b8f822a1a003c6010c26409c78e8640800b1c74343871e80033e9c0068fa1000e3ce40008fb30072002c47a8361225e3d9403e800508ce11ac333803a801700147e1870f007a00440058fbf001a3e840028fc300023ecc2268fc70cc2187433686471f7202140028fc300023ecc7de80071e7200e401a808f0fe241bc7bf8f4d1c0a3824841801521be1e543c38fad1f9200dc3d880331f2900f60058fbf001a3e840028fc300023ecc2268fc70cc2001c79c80390c3a1c1c33686471f7202147de88f9112e1fe401dc08f006b0184841852b1ef900360038f3900c600047d98039225a00147e18649000247dc7d940079f7a3e9c0038fa1000a3f0c32480011f661c447ee8fd70019001e0028fc3000e191c7dc84571f7e002e0028034800f3e9c0028fc30e1e00047d980051f86187433688ef21823ef47ee8f4d000e115c7dc82270015001e0008fb3000a3f0c003861d0cda3ef47ee8f4d11e241bc479885d212a3e9c7df84630f1a06dc7e48f73007a3e5410c819b05fa02ac0238349023602b440c893907f20acc1ae825d05d5001e0028fc300023ecc01f8043008a3d347b98f9504b247fc42c8fc9002210bc20c8fc9000a3f0c7028e090aea07d47e380071f72115c02040079f7a00147e18001000e3eca01bc31d044100ce83790950b06058c085847b09aa0a146c3400d9e9a002e0828f64800b002c7d08069000a3ce402d80051e7211647dc804b05fa05ac142800b1f4200047d98fbd0066481c20c8f731f92010c0b6888d1122224c8608809102a385c7b281051e9a1214066800d01e900ce3cb8fac800b00147d680011f66002c7d08037009e3dcc02c8f9504ca00cc03182df0c4600ea02cc0630c560b7a027c0051f5a002c7d0920700d100ee86e801080673f1c0028fad00163e8403180331f2a481c7b9906d0fde1ba401d4037800a3eb47df800b1f4211547dc803700663e541328fa70c663f1c86e80110d2a3ef201bc00b1f42211c1b0805f108e0d84421906f00163e840028fad00023ecc90382651ee605b47e487e30d063d32002c00b1f42018c0008fb3007244840058fa100c600047d98039231e00cc7ca800b1f42018c0008fb3007200147dc84551f7e45e47de8fc9007a17b43118237006e004201ec0011f6643140db8483090a3dcc00883571e9900160058fa100c600047d9803921ae002c7d08709066a03b4159889500663e542538817000a004436a8fc7007718cc7d3400580c600047d980390412188c6e690c5000a1fc439040378566002c7d086d513463e9a002c46f0b7e3df410580011f66106c7018e07099610b42ca88d70fd214840db8f73006e01543f280b101e200147b24037899a045c14840338076002e0008fb30016098479c803904be3eb47d3825b1f2a00dc3f887f320de425442e8583034e042c23d8011050a45647e386ff080e002c7d3825b1f2a00047d981731e9a00cc7b982611e723ef402782bd05d500de0198f7300023ecc00582611e7200e47d3825b1f2a083489782af1eca3df428a80371f7900ce0008fb30016098479c825f1f5a096c0738f948017002c79c80011f6600cc7b98e051f7a00f47d680e71f2a016403e868f0ce50166005810e807b002c79c86851efa01840008fb300663dcc021808d0fe241bc0b68fc90c5e00f47a687e31f2a2a7c06280111f7e437422a8fc723763ee201ec0011f66121432881ff08623e5400884d5063a08a435c85fc801700f4086803d1e9a381424c8f95123e3e9c7e38fbd051600047d987010016017201ec1051eca00f402c805d88b23ee202ccf7d00ce00047d98e0509323e54315865b12fa0ccc0198f73087e016402dc4611f7d01660e58afc807b381424c8f9500663dcc3428fad00023ecc23091a91f7d00ce32d820d0002381470480330a1600f479c846100ee25f402484591f7e23841fc81cb0232065c03a8355005e0bb481e82810aee15b42bc83b3017e074c0848323216900f67de80011f6600e401e8f7d00c201647ca91ff1f92189c04687f120de4314241848500220adc7a6405980663ef401e8f7d00c200047d980390a1601647b2891f1f8e46ec27e8fb880b300047d9862b0072023c0c287f10fde1fcc142906f218222e454f90c5002211ec8ac8fc70dfa12cc44784c71f72175c22a8fbe809f00047d980390c56085c14290c508f62a7c00891591f8e013c7b280b71f4e081c074403d8066142c32d8081007a) (ReplayFast.packedGroup 6 0x26e400c8dd90fae29c200cc0d901a200640464075801601d45668a95137e052406c80d1019a006453c41498016106c21082cd03ae28fc1eb873d142213a486683c4819b002c20d841f0182036406880df00b2284429c86a11456124c3ff904480eb01d4076808d8f861f5c54440758836107c6ec80c101b2034406f8019138a26944d786a1092622a4460808c8033016400c402d8252038420d8421083a06d42e180750292058c0a78169019a054c54d802d1bb203040a6851f1196229c4458aac829b05948018a60805b106c210841f024a050c27581311486230c463838d072222ac3f6814d0e7600b42458293061d054e0a481630836108482f902100ae049403884eb02d622f2066c14f01c204a40a4816300ea106c20f8ab9019a417c8108057018201c40b588a502a505ae2e181b50842107420f88c910fe01fc28f416980ea05a455c879b141105a60a4816300ea170c0da841b084210740b4905f2042015c092807109d604c403f8d51117905a620d842114320cac06f9003020e376453080eb024a35b425a84ea829f03840948149029e058e2c6858f1521053e09480e1029201d42e1814f114a22f4472816315362a0c0fd814d0bbd058e20d8421083e417c81080c1024a13ac54881538cc6124a0a7c14900ea170c0da841b0842107420f88c910fe147c0a7815314ce2a6c0fd80571bcd053e20d841d20be053a0a9c41b083a054c810814f829e2a0a0a9c0c1024a01c403f8057029a00b455c414d897a2ab203fc41b083a01fa0a4c0750b8606d4005841b0842107420f8acd156e2a5482f902100ae1654038812509d622f4464887f0a3e01fe6f38ea103c601fc6bc40758b8606d4005841b0842107c3ce8075208e0b34184858b018221fc452888302661f5c508810b152904ce20d841f13fa042c53340758f561e742e181b50842107c0788cc1029221fc03a88bd02ca02341e6819d14a503c60058ab7010a28fa070c129001616c417d8f3d01c2411c82f84051a1204dc078814d137e2b340998ab7147e06d4042414d82a6032e0a680ca81e307741ca815d03de144c0ba80f100b1057607e815c82c3445408c815d81f2009a065c0cb1505054e2db8125083610740da814915722a0c098814f83f6379c6f6844f1bed05260da87d7029105363eb89aa829329c40428a3a8267002c2df8aa6810b1e7420d8421083e165c39e80848263106c210841f0b1a020a094c96f00161f244af412182320fec2d681ef207a06042bc806500e603d208cc0fd220d044e3ee8112822f1f243e98ae282271f24544410b8d42124a084c7c9133903de3ec8adc81eb00ec44c40f18af201ca02bc3db0b6602ec08f8057031610f431b852280330fdc00c909e81df002c3ea8a7881db1f7454140e780162b4a016c41b0842107c2ca848d005a13aa067c5a3127d023620d8421011903365488317129901d6210841d00e9032e3e58ae28187172443f407d866601f2041cb1909d5002e041800b0f961f5457140838016020c02187cb139102ce39d84c080fb1dac3b080008017032c06180b30b9a002c3658dd102be15f403e8603019e06cc3e0879f0842107420f80cc819f167c2cc8ab880eb01d4465851e8187030c05985cd0d962aea061c0c3019714f42f440c381961cdc03e85990166002c20d842109d2180c06140cb801602cc2be8ae28187230448c85cd0366025424a8d9d018616fc55940c395260f1450640b3810617a42ac893280fb002c04180cb019e27144ba90210186049404189b50836108420e85e90c0641a429e855313761cc44dc85bf0eae02cc03e40cf80ce15f44cc40cb8016020c06540899156124a005c0831356002c04189ab0b9a022488d8a828113020c4d585cd0d9629c42cc81b314da17a429e854d011216fc53a40cd95821704466829c81971f0406140c58aa617a2061c9c900ce2672005c00b130d02ce28e88c9117902c623a8032815f02ac0d540838bd214f42a685530ab2020a04ac59701110246230810e811f2ae43e08aba811b1cdc2cb84e88113106c210841f0f3a1cdc042c4e511ad020e210841d12b6255c2e18083119614743ab896e810706d4210841f0ae625a404185950b322534811892c8107107c210857312d2169445f841b09d21cc439d8529128902061e490ee80fb13bc2af84f280f7200c3ee88030fa61f2465b407788de146203ac41f084221ea039c065216e02fa038c13700c901be0bb9115035203e407e8044800f001c0c1406d800e0922035c0070a2901a6003832080cf001c28d4065800e054a031c00703190186003814c80bf001c21a405d800e109a02dc007030d01660038424809f001c198404d800e1022023c0070761011600381488083001c1d7403f800e0d6a01ec007069900ee003814e8073001c19d4033800e0b9a017c00702b900ae00382e4804f001c017402183ae07641ca80198ada07ca008c6d70921002e2e69030800f004400c80070736077a003c00b002201040038019059e00f2003c02b000e34fc106820b13f60112005c01100160066107820b0a0a0132008c0410042004402683cb1b1e1a4c01f80c10c8a182430988b3082e0df40198769000218e41da825480230104010803d0032002c30486132236172c543801114e5006600c80270c1a191401c80e90736169430086132236)))) (q (q (q (ReplayFast.packedGroup 6 0xaac13f82e9044a00aa107c66f0e3908365c88b4f0ac22c5a077cffb1fd60ae47b6405180a203ba040c3f3010101f6285807c828b0f640a2420b84f60752104c3ef0aa9081e1ec86b90f7507fe6a4874e83eb0f0c22141ed87aa00f43db41eb897a047a0f1c67b11c1077e2c38c4e83b70f8457d8b870a8e2cf20ebc7c918d5074e1ea87450f69072e3ee81a6838300e415641bf8f922fc20dbc5d300f5069e3e48b78823f1f246504055845e0154028811e834b1bac42241a3a11a00cc00f41958f9206520d0c7c91781066e3ec87c90fa633920cbc3cb0d72065c38b41998f921f4c624419784ca0aa20cac7d91751064e3ec8bf8831b1f4c3e48baa83171f2463c41878b22163c3e48cca830b2e143e08b86830741c43da85ab222d05ce125817282fb15b48a241738eca0d7a0b6c22320a105ae0df9086800b1c7400286ea82d31f243ec8cb482c7150c65341618b5616120a9cca7190233dc5e6414f8bf6148a0a6c21b205d021e043824f08cd05261f283ef15d1006e0bf801a828b1ae482941438a862e5a098c58d026104ce17b86248263163c661412f962e1f0c58a41298892119208bc7d316ed044e3e48bcc82171f2457d41098f922f6200ac0151a8903de3e48b9e803f007c009815881e3015411740efa092088429140eda0d20b0478f40e7808e1c6a072c7c91959038642683b707c209dc1818d4c81bf1a4c215848e81af1af4357802a819b0bc41b48d5c8197303c3ac8c3e801300243f240c388da129205dc56119390256647876b19de0002047c7d30f923372046c2f3131d02162d9842880ff171c36980f30ac242442c440758d260ca41098298801716ec25e846f0ac203cc36b867880130234042808f1b4a002c3e48aa1001201fc7ff85ab012a01d2004c08f010a002c00481f90afa272203fc0090016164c20d841f0d261ae403f407580161f24042808f1b4a36a47ff87310b5602ec55d890d00ea105c1d08a47063a40ba04ac095001502ee004800b0b26106c2108aa11576287c274883f0b0d02d61e7805e812b150c3e48aba811f045c005408d80161f2407b40898cea1c7a042c113001501fe50f80c70b0e0224410400b801601fc53c87cb15a501fe005809512bd01d60048421016500b60fb8560801300b40058ad3005a002c4c9807f07b600240ed895e8013002c016899300fe41a478f863500ea26fc004853d156e14fc4af8abd204e06243a787270e52064a03fc00b005a033203ac02d00160334005802d132641a43988f1f07b616cc4af8009083610743e58a79062e411c55b905f2042067429f8835024a04dc52d8727157a01fc3ac8075200e1124042407f8836108405a81b50842107c3cf80c2805b04243e4807f005a0022042c0d701ca009a041c06520bd01fe3e987c912de3c74571402d8a862aea010c0ab022100660a182f5059a01940be80970355003e007910f028204dc0ae400f82f244348878021073e0e5407e902b1ae20192004c0090f9201fa004c07f005a002c4af800914f2002c046800b0836108420f902120be45d48138f1d0f36408c09280c100e228fc55b8a9500ea13ac46188c711561fb424986930a461cc4824836714b602744f54009801600b403f8019157a023c4af879f001e00242008445062e26fc55b81b50b92081479e883301064264092812f2042021456640838016106c210841f156e01d4041408f80162af4047895f0b6602ec00580cb208e28fa065c00b06da29e404ac34113d5023e0058acd00162af4077808f137e06d42e4895f00160c5c04a408f8016023a05dc00b01761f2c53c40bb8016032c4df85c9036a06ec20d83cd12be0c5c06f8acd0b66408482f80bb1f6220d478f40bb8f4a106c20e81a51f563ea42928527093602ea06fc00b012b025455b40cd8f822b32065c00b0f9629e4047c44512bd02363e28acc80ff002c56987dd011e00b40468ae300fe2a22035c5cf069e0fdc82f902100d607ca03fc96f2042049482f841b088a0c5c4e48abb036a16f40988f3d00e2015c0be807f1b91023e00c8ac4811b1f4c0734019803200b600581091325006607081290016006418b8f1d2112076c0a28397072a0364068802d011a023c54d858f1599023e00585910b362a52046c0c10016106c210841f011a2b3454a89bf14221e740da85c30d4221fc4528492811b0304210841f0b6e032c0da80ed0f3a1f5c43f88a5026500b648b815d00b207ba00cc12901c200b400c905f204245d4068813700ea023404789b902ba016455d908f0f9e29c2047d02120be0494060841b0842107427588bd118623244558d6f011e26bc44589b4811f408409b905f018245d420d8161011e1d84526888b14a1023e20d8ab311162a82046d021026e04948ba800b0836108420e8ab7137e13ac0b088bd15a6296c46485c10ec2147203ac00b02c62adc2ca8a948033002c00c858b0aba158c660904701e22b3200cc00b0836108420e8019024a050409b8075138a2b3455c816109d6298445e8ae311921d846b74075803204dc0a081250836108420f808f09d6230c46388ab0fda01d406080df011a26bc08589a4811b037c06880c10016057402c908f011a04cc0668a9480eb050c09b8141024a002c3e989bf147e058403a873d14b606641b3841314f101d60ae83ac8033002c03a8ab71572) (ReplayFast.packedGroup 6 0x40dc48e88c119ce03ac0ee8b5100be24fc5b8405f8b920fc43ab81e509ce1efc5ae8b6f0d9a0fe438d82db05ba1a9c125805e838f16945bc83db1e3e446c35385cb16e2083c3ab802f000102e605c81c703b507b65918b1f11ee2c820edc7cb03b6078e3ea8baa83b72bec2c3881b206e0dc458b83e30b4a2e442e381e701d607740ed8b5a83bb0f543db90710e8a1d0402380410e3a196c16d41db8b0e206c81b8371162e0f8c2d28b910b8e079c075881f11822cac0ed893f173d076e11584e710022e5c5b490c703aa1b7402fc39900bd071e0e380378faa00da09ec3d30fce04f403281dc838f0dc488d82cf0bd241a481085cb0e6204943e5853d0b6a2c5c5cb8b91173e06d41f1859508de132c27688bd206e21fc0f38df301d612c408784571bd902163e58b8680ff16940f6406186da0e8a008c0110faa17aa008c03b0022010c5bb80378f962eaa008c03b000600dc5b58b33168a2c241708b8700222dea01bc06103c6169403f81c7048608840ed83d520e21a4c04280370171090e5a887cb16b501fe2d282cf1e3e01fc810905f00ae1a9c0f6813d00ca19bc04d844b08cd018603081e396ee2cec5a68b1517560b840088b8e80c30bf403f8061038f2c1c3e58b1680c30bf40e3806107da078c1b68b3115de2de42c385c9103640dc48e8ce70efe0af43df41e386da2cc45778b79018e09dc2ce879f05fd071e11081c703b72cc45778587103640dc2b08b6c838f1f2c0ed40b98f962cf2042c7cb15f501fe16783db1e3e41a40e39021222e1a9c068801f0dd60884081800503c60eaa01dc06b04862f3c5a4806b000601fc2be8b11017211a45c9808515ea33dc01d881a80ff01ac03f82438be22f3a090c0c71a5901fe5e7807f162215f4035407f966e2f3c5a4806b00fe02e65ab821516c62e943ac8c01171501fe5a483ed036a01fc5b1836905e22e943ac85c9027e2484414886d0f7e339c161834480ff0f3c4598b2480d72dcc3e58ba4807740dc2b08b8a800702e4090800317022e8403f8b8b00762bd41218d9d166d00ee035803b174a2e6403e8b6284ab1f1c5d242438b3a1a7c06385870562121a03fc003162202e409083cf17022e845c5807f08fa2d22090cd19000702e40a78003101e04845a58ba91b3a41dc5898b8d07e6095460041218006203c6ce812104b5000e05384ad0c6a1a4c1e787a50d8a182c345825917062ce45d4879f0be22d2c13b83ef04ba2bdc12181b30786206c81b809305de000c1d983f7171a1584589425d88e617a48ad841684b3096c2f883cf04b21f1c5a78afb07522cf212dc7c7170d0966033847d02422d145848b7b0d122cca090c1210f8e2c5a090c7c70241095e2ce8d9084ab1d645b2414f829e2ea4127c7cb16e904ce13d83f902650926235865908c9091e36986d1172108865a187cb169d01860308b42829f1f6c3e38b78817302e43e8855a824308845a740b9975602063e38ba680c30db459f40498fba325a01dc5b320be1e6c01d811900920344040829f017201840a740f5a072016e1dc83e10819013e25e85108077046409080f9009e03d401d839701b2019402d84d0844b08942ef423987421fea0fac7c903e905668858d2102b1012608083fb207a07bc2b6804883030404658853880930464090818100ca2424083804903b1089625e8c9c81af1d6c5f4400d8ed6003205ac0b502aa035c3e480b50fa617c46654143807a0cba097c5b90b76328205ac0b50b9e0ce406b41178072051205ac0b5022e1f745834117816a035c1fa9077025d02d605a81f903f6035c08b85f1034d045e0a1823b022d050e11287c315f102d61238195016a1f745bc40b581ae08e42de858f07ea41f457d880f167a161c40e88e70bbe06340a185ab041e3ffc35380b4848f035c3e781a70be20632121cb390b0e2bda11cc4bd172108de08782790e3908b63ac8b6684571b7c66a42298f921f7462742238f92088a0f5c1eb0bbd083e36f820e844f1f740b442198e82039a0efc1df179907fe3ee8bcc81af1f245c380d70329064e171827707da11bc36982c482d71f240c94081a0421e941e681bb07e602040b58d3e82631f2410c40d78262072c06b818d044e3c7c83480852042417c3498731024a0304596907d082e0fcc1b289fb16822cfc1de82f1061a219445581fe844f2bac0fc857d160107fe3638b4681af072c0c6857d039606340989077082e0fcc06b81a38f9208920cbc3cf09ba1ae423482ad05521f8c31e831d03fe065a06bcf1f20d2408482f89fb0d4e034404c91170346007c37581030bba035a112cafb03f22c5a10bc4bd1615061e3e48b4e826306540c38217026223140e58099044904c63e48130844b085c2c785930f922f520c3c187042d088e3ec8c56842f1f2410b8b86844301fc5c84217842e065210cc7d917b9085e0e5818d0afa1f2458b81cb031a15f43e4821704322cf42c38afb1e3e417c3498b91041a030441686c6843316f42be846902862e4410684bd0a0d085e40d90370419084625e88b083eb1f4c64340ef81de1c7a0e0c27703ea161a09fc3ef0f3e355204ccf1f0d62021402a90690d4e00cc1e6907d07e6105c82f813f070e01943388247013209ba077c439000901361ae835f074e0bdc17c8245048601340e040d781de0dfc7b582bb1ed100ae01c80d7055a)) (q (ReplayFast.packedGroup 6 0x16cc8238f1d01d9010e10d838102d900be62680c71795007e265853f0165001623786d70171000e04385e90a9a000c0088087000a019c1fb8d9d008604d420a85a10792007c0c24005800600440178087000a06140018087002200bc0028091121a203c0534091810e00bc0088003000a03142f4811b003e0f2423e80ef08c2024403fc07f0221046e11d907d014f0fcc3e0814e803f1f045ac8b9d16762be40de8b94800b17c483b83f3000a2dfc08d8b08800b007c83b83f307ba054434685f1000a2b9c5858b0f16022bfc58281b30b3a0f0c23786d704ee00ec2f98b0d118a2c0a002d07707e60f7425686a7014e17a42a981b502a217c420b80051eb200f4337871d0d9a2c7c2378b23164202e62ca803b8f3e1d5c26584f10f7d00160028386803f41dc1f985f1082e0724239917501a227ec00f83868007021c0178011007604d42d0806700060fdc20a83c902ae10040f08203106e22ec0218d9d0dda17f405c8b8516a62df457884c90e7204b47bb403b8022056401d8b8682b3105c1b2890d101e056201dc087002206442f4803b047611f41e48553017100ee0438011032606442f48553007506f6273883f0805064e0018087002200bc0c8841706ca17a420081c308e6088483e8205173e2e445a780ef07e620cc079920708b6063c3b58b69212a217c0b2875b05e23e147c0862b229d00ee01d80b88323105c1b285f120ee05665a78b9f162e2e441f980f316d2217c178805f96b600ee7ac8b2a805f00bc3018086805f0044017803b1b3a017a0a8c5c10b8a2e220a7cb8f173a2c545a6861116cd046e5bd8b450c222d7a02fc05f0be241dc1f987c717362c4c5c68b4b020718445b2403b805e004401d80818afa017a01dc02f0022021c01d808100bd02163e08ba6810317c425680a705b218d4362860b0ece1b9c3e38b9b162636bc5c68b4b0eae1b5c0798f5b1ee201fe6cb80b7020500ee01d805f8f82020201dc2cf0a621992017c011005e36745d4803b162e2e7c5d485f120ee2d3c37383f3048e063c5b4876b02ca1d6c7c5402f802200bc2be8ba900771f445d5402f80222e1c01787d1175100be5d48b17173e2cf45d58b910b8617c425f8193169d00460088003010e053c5b5802f15de24a4021911b0bd235642da85cb16e21a345988b7900862c1c1f8853d0b4a1d5c01d855316dd00ee3cf80c708de16740d984cb024200ec43d88a516a2248446583d50f7e147483884af0ba900be5bc8b6b038e2de43cf804322360b3c2f4902120d22c1c2e58b6f0a7a2db40928731036a14cc5b84011810a021c0a7805f029e021c0018011008600da008c0110f96046a008c7cb02a22d3c0f185a722360b3c1ed90211e3e41a42e58b97024a1a9c3988b9f0b2a083c825807f005e231c5ad80110fda0d9c5b441518f962cf40f1911b059e417c8108f1f20d2172c5cb80c1024a1a4c3988b9f0b2a411482588ad10a1046e08d8b16824316fc81a411b83ee2bea043cbcf00d701ac2be8a8d00d600345d185f120ee105c1d08197174601ac59b8417010e2d5c1be8b24810f01ac5d2907707e62d8c3ac85f116922c442e483dd036a04fc49087bf0dae2e2a03ec4dd037a1ae43d289cd062a1d040a683a1091219c438f403b8366100c26583a4802340848ba83f91a7e442c0ac811b214e0d8a006c2551741000e001803b00220034407807d0d1a061203ec83b07961a346ce890d082e0e841f98087027a021c3e08b4d171e01f45b3408795f608345d5859d10520f1c40e81cf01820a9c088826316550036008803b001a000a00bc7c1171d003600685f1030a003423e83c906e217c411d8017027a003411d85f108fa0f2400b8151010e206c0f64087801a08ec2f8847d0792005c1f885c9073217a41fa9037123a079c07582dd0d9a1efc2a6822a802f2eac59e8afb16b61a84090400d802e06145c3911b20ee172c1f9800d16fd01f63ac8c00802f105c0ed81dd010e01f400b8389082a0fdc09ec7c11629005e0ed81dd010e01f409e84170bd203bc134810f0222365c05b80e90206005c6e881910a5a1f04116800080fb010c03e911a827b169c03385e700fb2c142e5807d161d021e0ed81dd0bd206d42e483f10382021c09e815101de024407581e7105220740f6c5870f822cea0a8c7c115f104f620b838703ba1e7c88d88c50b961dac000824b04b2161c41281ec810f076c20b81c1070e07741f885c9036a07843cf85e90b4e054409e89fb01de179c22d85cb031e1154230808701d6079c41881ec8383076c0ee83f1036a1e7c20b837d0486096c3e08af916b22d3459d81c116cd096e20b837d0bd2029c2a9800484b31d5c59a4005a22e0012125c75715e5090e20b837d03b607742d381c908e6179c06c80d10b961dac000801f04571f043ab8b9c803f0f3404c9069003e3664002c67b0009077620b8b2b06fa07741108b5b162e2da457d80cd026a16845cb422180ce2c5a0eec1e1082e0df40ee8afb167a33ac10641dd8b4e2d6c5b485e703ca172c5cf41db882e0ddc595841706ee0fcc83b87c1165102e659e8bab16b62bec7f28b96802300ec001801101721a3449440b98076000c008805f8f961f543468baa802300ec001801100be02145b5405f81722cc45bc805f038f1f045bb405f8b4a0dc45838b79038e2bbc2c3881b103e) (ReplayFast.packedGroup 6 0x1ac63b81c70d6e3114054837b047a0c04359826b030219dc009822e803f003c00f802300aa00340358a1317de016c1598c190d6e16ac1bd8d6520b602dc03481910f7634c41cb85fe80c30bdc09d84d080b7172413b81b3066632642ce8c19193e1b5c02d87bf0eae32a40bf854b0349016e23786d701e617243cf8921124a249c43d88550fd620bc16384bb03d2145c22340558f96008e6598bf706da07dc0c9805a803f003c0358f1d1759003e035800d001e007c2be83cf082e369483b847d033a0d041b283dd18162ec45dc8c45004631b46318c73018e0146178811a804709dc3cf83bd18220bc40498861026a30d200fcd11003e0c14007806b077a014402a8ca51796322439d812d03660bc4186818310c232a4886802319660f74634879f04ee024a02ac7cb00d6003c00f8b1d1922336405c80c120b63112028c3bd003e0c14007800d00a232946598bef1796322439d812d07d617241788759061a046c430802f123a32643df86b70461014600f800f163a2c6c0fb87cb1922033466c401f9a2201ac028801f01922b2200fc051001e01ac0068bb100aa16bc35b801f194a31a46598bef17961e7c2e4809d195205fc0788c1880430e140608020803f1f2c5ed8bf719b231dc0fb836d0e76007c6998cdb188a0bbc0bf837b0625015600681c71a4a1f2c4098c1880a3003c035800d0566014488a817711d60fec0c481190ada015435b893510f205f43d983970542041488b808702550146007806b001a2ec4030879f00a216bc35b89350f660e5c1ca85fb0f9632945f78bcb0b920274654817f183202a41bd871f06ba1d8c146409d8b32031427384cb018222f4061887e80a3003c03082b300d6003402887cb183202a41bd85510cf611ac23f8272810f0dec0d2845b04e501560e387cb194a015464c406194260ef46598bdb17ee336417081f706da2222028c051029e329402acbcb005e03b2028c03117a632f400f8cc4801f01ac2d983db2042417c09280c1001e105c1a08fff08fa06741b286931816300c1de8c1105e2021c4308865109e0704622400f80d6070c007815918fd003e035902300aa0274182905f0182408409283db03761e941de82f100a2071c564879f07d609dc8348f1f0e6206c414f830d07662184433806107fe024c4568ca5001e158c2708ca880a30144035409d99120024646405580aa01ac811905f204201c404e81c99832002461241c79966002466341c184ee0a5c3ac8208837b1adc0c041b9959631320c0c063030106b65e5802f0b3a07420c9c887206e2f7a006c1931882252c0c98caf068200320c9c19304aa0d044f041a581524102025c2f100950646054837b035a13ec0d44095812a06443b580351921064e3e38c4483231dac4de8000830b155c2bf418389ce21d409a41818946129421d8477004d059e07986d31ada215c88c4087861a1cec61a405587b616cc7a18054805734340158b1a808700240a7808700062a9468687cb03ee334c0168829103a073412b81250182010c622408d8fbe09fc3a0828c80570464179837507f602340158245051105460558912829f278400484c30b560bf426e86b907b2060c3e58c4505fa17ec0d2412ba30a09441b1404d87b223ac026856d040d01361fd818902ee0dec037804d222e4612093c56d0985021e3cd8b1c8013000c043800880eb0bbc1c783d500ea1ed2043cacb0f96021a014c86d10de201449182750f7e1b340144087988a021c09383e303ee161c40d90370c0a05440f3412797ee04046b240878f96021a078c0a906f608f435981a904d619dc078408797b601462d983db2056417c038809721150026552800313c2014400487cb190a021c62240e185ea05e488780fd01f20574048809f0aa206aa043d02717b60f8462a82e119220dac1d181f717ee031c0d983d504ee0ee405483811cae3d4404382ef19ea03e48878d14810f024c425829504262b52004cacb00a2000c04387cb0011029e36b85f280133244178800307c20bf413b82e1029e07dc5fb8acf018e16740e181b3076e02e466c85ab014e03840498393242e21b440d869303a241c40958127072a311488680a919b633bc3b58cd307be3cfc237815f02ce07bc00480eb0371029e6488c45015235040538d9702f2443c2a580f9008a06aa053ccef0ed639f2043c7cb076e2f6c64885b31e3a0f6c815905f19b20494060808700c309dc1708865109e198c14b4051800601440308acb0f9632141798375014e2fdc08c8177222a0fec4c7816d81f202a404881a8814f029c669406195961f2c03040e185c20eec0d9881d01c20742030c3e105c201840fb8bf70312336c06380c519b23114037c0a906f601ba028c00300a2000c0accb1d204e3432028cb1d05fa16cc1ed902b20be0144038809d14d505460758d64829f0c141d140f581ea15820a3cc8319ee32f2045c27b011505060a081d88273184464f402b86f60f6410d82f30d5a0c9c3a081390055012e025810e826b0efc63d411b877e0e1439d891a81df0ab408383a704fa34c41ac40ed995203161c2883f09cd022e29c80c907fa04040b78175030200e404540a5847a0c04105837b01fe03ec0528026817302e48318384817304b404340a783ee33ac016408b8152041a004c0090115024609c8147004d021e39d836680cf))) (q (q (ReplayFast.packedGroup 6 0x31c1658f5700260cfc6cb8381049a3fb2018c7dd0062069c1ea91048063174c2ec807a805b0fec179911506ea05dc4c7811902d9003e82382cd01b20344007402b8422161a00dc2f107ce35342544011800a01ea006c0a30136009a003c9cd0d72086426e4005800a08d4002800d07b2000c0038883068208e420a40098aa204a2003c005001a000c00380110011004e0e88125081d004635c814d01520e040468282800f00140068013000a00440068007028a03040154007800e03fc08b806d02650046008800998321f2c0044011800a003400980110182006c002802b8f3600243e5802c8023000c002800d0d720f6415582ad043a0e8413e8011005600c402c812703e500c6002879b006200ec5f7402b8022001400686b907b20ab413a8009003605243cd879f03c206d42e480310086327c6348c7f179632243ac86d7077e136a008c005001a1ae41ec82ad0742006c0018095002244345f7803b17e5004600280110019006e00180a9000a1e6c0068009009a0dec00d85c907e200f406080d3007200ac01881a90086049464f8c6918fe2f2c36b83bf0b3a074440d891d0f7e1d4c6bb8d3106bd00ae0028003001a013400d8011802220a440e802b002716ac26140118012339c0098010807305ec01c4013800a1e6c0218bd3002631b201ec00306f60014006804d01521ae41ec82ad074209f4083807901dd00ae002879b0056010c0a38bd2807305c401c403b829e2f9200dc01b17dd00ae6528c7f19ee2f2a006c005046a278400480030682272a004c02b001200140068cb30be200be20b8351032d00b65e58c89194a0c140288c7e801b000c4f08341188900260158005001210044f080030d72331c045814f190a003406980db0986003e02c856f0ada07cc0f8839f01fa057402e8122801b00144bd8c448013001411a800f080200144f086b90f3600341dd8bf7198e0024648859d00860dac2088145042603046c8881f10c61374398863d06160864642400f801e00ae11a8004801f001401581e10802000c064800f198d00ae00282350006331c01584010086006a015c005014a311200dc003080200145f9800f829e00aa006c0050f362f6a002c00d001e0f5449a80048023327c0798c68801332cc5ed81f717ed00160028c51001e000c441800918990016002800f1106000a002c05b0022003c1ea8003118a329400282f5221a443c1cf815d0cbe0722002c00f07aa000c00d8c8919661d64500879f1932409c5e5859d036632a4265800518d214e464f815f08de23344e940059952003c00183d50036322465983eb1402409c5e581b31932001464f401b85e644540bb811906ea03e4048802c8023016c64c800f118a32942ca800d003631a40088c8917de32cc3ac85c90f3e0fa40da83d50006409c5e5802f0786327c237803b0f7e248440e88a710f6074426c84930d26074c10c87b480770034644800f0006326401d8ca905ea1b3402380fb01fe0244013809f007a0034007871d0e36044442d86a70cde0f5408a8142807b0f5410f8241065a0b243a0803d008217e2023c00d046e0b6a01dc00f118a32942ca8cb30b921e7c0da84cb144e232c442887a8037016c5f78011191232cc3ac800f0006409c2e483e9027232a44c58c99179616741e1802f124220740e88125183202a41c08551035d004602d8bef193200445e5859d001a003c65983f10b920bcc0da83d50006052c1ba8ca5009631a41fc8c9f08de00ec654801b02fe05cc3b1802d0d6a010404881d3008e01a201dc3f906ea1e7c1798757099600ec43d86cd1196338403489d30122057c016404b99320044001800f06ea012c654817f02a1012e13b800f029632941ba8bcb078600bc65983f10b921e7c17981b507aa1d5c025812521ca00b4109815f2052233c468892710a220c43df8295057a07a2025cbcb0b3a0f0c01781ad1036208440f8093109e230403a8731209500b60d480a919ad004600790270021008e1de8277014d004e0168cb8801f01ac007801306822fea009c1b9001f01ac00780130682302a009cd11001f003c2d5806b1e3a00343768013080215f41e784171b4a41dc23e8fff033a0d041b283dd1772311460886931e3a2ec40118c028053152c05740238eb20bc43cf83bd04ee04fc049892110da2f84612884b068a1724063829704660d0c3df401380d6003c78e8013060a008c0258bcb191206cc65982f1077a1e7c1f58a010eb20154634853902be00a41a340558eb228041f58054809701ac011800f001a016c53586b70152359482d80f901fa0374022809d00b2245c0d581a9072e0e7c0cf8bb709ee05f2011c01300d6003c78e800d1762008c5f78c8907d2012c35b8cb30b92018400f8c6880c31d6409f89210739012e009802317de01ac007830500c2072464480a91e3a16ac0258ca90a96133c82d810f01f6021a030c06b001e3c74011801317de2ec46348c8907d2071c2e4875900ab04fc490898a8047003c006805b00aa01ac0078f1d0f962f6c0118c768027003c035800d002605dc037811900c2072404ec5ab0379016e3e581c680ab1adc00fc5ab00b5004e009801f18d201ac00680551831021e6cb80e9008a24ba034c0fb2299016e3d987430e7e039a02ac0a906f608f4359826b0cee1a3c11740138f96007c006800f0b56) (ReplayFast.packedGroup 6 0x312c6b6400981d62042003c387082d0006004800700020d040ca4009800e00041a0800f00ca369400440018002105c0034009816a03da000c65d000e000400480b51b4a0662004c007033217c40178da50002111402b8da50011000600780f7000e003c047857d002636942e9900d09be006400581f90196000200cd069003a3c7a009c00f0075002e0078108800f1f740d385d300ba01ec00780e5000e047c0058935072a1424674910d0f922fc401987c90226004c2e9805d00aa054c066881b1916307481b88130ac231aa005c5d300f601740038935072a1424089800f01ca019c88681a6800f003c07285d300f601740aa80190036004c0058007118a409c19e822900aa044c87a80670a86008408f401b801e00640aa80e50ba601ec02e801b0f92008c5e68025005216ac5f884c300a2206c81b811f0ba601ec02e85ab098608a43e485610eda31ac349801e804b1f245e682fd0b1e01540b18153016620742b280588037003c00c815501ca174c03d805d0f92008c5e6801b221a00a40c483950742015464582f106d2046c06080c720f608a2011c00f003203942e9800900f5006605a8b70801f174c00c800f00ba17c40cd40218b2600aa007c019001e065200ac3e90049003e3ec80190042003c0ce83cf0335003e00c80150a1604c43b5852f0046003c0b581f90069008e00c852f002a04c4011816b03f20792011c019031614bc0108015026206cc1a08d9d1382088c0118c4680430064113401b808e07e45e64019804200642f8804a8033008400c802f00950066010801b1106006200dc02100960f3c00d900d11661f24595401b8042012c2be8da5002a006c02081a30a8200e4024804503ca010a00dc0210afa142c1a0876b00360004018802d0f920794609402d8a161dac00087c901ad006e00a801b009a07e4016404d8f922f9a00dc01500361f245f1401b83f206843e48bbf00362f12025c18d00420d040cc40398b6e00e42ef404996aa12f45a94045809a2d7a01cc8e511ce40dc40e804b009100860e587dd008a06dc0108ce902aa231400a8bd105fa16dc2858ca302260184114800700b600e408f804f037d018667481550b0e207402cc8e703d5011600a80450f9e07f40ff404580420bf400a811300ce003c080804480431f7401081a6806716ac35b87b3086e11d41298032804306dc00a80210b56130c089822900b202ac2ab8155018e01a42c38821115601ac2eb80610cf61c7c06f846a80d7005408981b7004201640aa85ab098608a42ab80690b0e207447385930b6e07aa034c0150226142c2ed85dd00ce0184037876b20221d5c3ad8c8a80c31f2460e4021836e005428580610b5e1adc3d987311946015408984cb00261a444638825004101860db806104520f6426e86b90bf6445c38d871f0cf633fc375406783f21f240234061802a044c02a8155018e1f240628c8080ab1f246534015802a065400a80650f360152012c2e302cd00560328f1f20d216cc3d281bb0a16174c28480250afa14c483a909f003a026469f811d00290076353801c804b1f74032802500d2019c2848b7916862dac5b6858f00c201da034c06703c2019478f86a70a1241a428585d3003b174400e40678fba069c3ee81bf00ca408409b917502ba0112032c5d300f6105c0c683830331013e2c7804e80c312f45b54055a046019a012c7dd004a018478f86a707b624d483480550476142c2e985d1034e007678e90270039009611d81b6803b18d42d981bb0e9e42ec23c801d004a020a030c23b044d015611d80550395012e400804a80bb089c4f0401985fa0062005c2fd0015016e045800e80af02ac03f80448013408482f8071012e3c7402b8008803706d40b2801a80b302ac2ab8437049216a435b80b103090116055810e80370f9c17885b706d215043ad801b068e15a48354029a21e03f407c804502f200a202ac3390a7204042b6857902ea05bc03280730282009a023cbf103fa2eca006c047001901460ef8c9a809b12f45b0404b96be2bb42c38b2e80932c24573858715fd011e14080fb08ee035405f400d801a043c08880ff00c501062c9858f15e100fe107803f0112039a00cc00f00320102021c217161100660c68043003207e4298810a808700640fd81a68083002c00781cb031a231400c82150f922e5c15f8b6880331f2458b400b8016006444180f680771f245fa40198032220c00540198016065405a8da50319002e3ee80190b1e002c01d800f17da16f45b887d31956409c4628bc9194607e405d903711ca089200cc00b00820122005c7dd0086010405a803b0ba6002c0b0807a801702d400581f90032044a005cc9502aa16f408f84bd0016158465390370a86028200cc5510031010e3ee800f037d01061138ce9036d00f60868725022100ee01c87c918b900e60c388830071003e3ee800f0076010401e8c5880832ed40eb403d8afa1f4c62d403b801e061a01cc7dd03ad003e00780390afa07d201cc00f0fba004a018c7570eb631f2016c7c91785004e3e48c80801f1f740188bb502d200b43e48c8b01c21dac656875b00023284097800f179a164c0d985d300f617741ea88c5126a329c64d846f1dda048440d801300fa3072009cca7191632b43ad8bcd0366132c3b58eed10f6232c4e9815f19360f9c62783c304ee)) (q (ReplayFast.packedGroup 4 0x2c5d58da5002a2ea2005c00b16d23414595400b8046009c5a78b91003a2c5c079800f167a09dc00180cf173e002c02f400f803a2c5c00180270046038c08681e1007a02f4007811108ba17a2013c00d0045005601180030b46003420b893f169e2e7c00a8b6906ee2caa00ec0230a92000a00dc0371251002e1f4800a800f001c00c40179b4a005a009c34100361f04000c001003a004c010401d800200841a0801c8033056c00c400d881600161fa8415072e0dc40068029000a08fc01380030b46125449f80250aee063c250812300c5009e1fa8415001a001411f8029072e203c83e8371015a180c0878111031e03ec029802701d2048c2bb8494805317a41fa907d22c600c2006c3f5040200a4016900d20fa105c1a9834b005e15dc2f4800d0063154c0ab400d82460034001402f892a000a016c417005a0ddc000801c8053105c1bb837907ea41dc0148b28805b105c1bb87c1003500a610087ab082e0de41bb8003005612542f4857700521f44593402b8f82008a014c03f0aa617f432740258ae223b200cc0010389001e3e380010fa20062002d163000d0006000800480070004001402380022e92010c001174500760008c428037000462240198002338a008c0010021004e000840b0021003e2d18372801706d41e0879d05e2) (q (ReplayFast.packedGroup 3 0x1f04004400f8012000c0058da5000e152409e400d8012000c00b800b801a002a003c00700560082003c0031b4a001a006c7c70011002e004824f000600640678019171a2e6c0408b13001a2d2c08183f320ee0212004c009003a2c5a004c00b16f2002459e8003046a078a004c00b0036002c5bc8003001e2d3c00a8b910b8e408c57d802317521adc674893516b60e6400f8b9719ee033440d8b69165640dc00481d48047002c3ed8b78802b002c5bc800303ee408c57d400f80162de4001902315f607dc0078ce916b60db407a8b90801f002c5bc800320462bec0fb8ba90d122e42005c0031722003c59e801d162e) (ReplayFast.packedGroup 2 0x5000e002c0018000800f156400040058bd20006000802b00260042001c5590012153400280030f962dc2001c5590006001c35b80252166116c38f40078a16006c002c00f001a0024001800b1b4a001c00287c11739001600180050012369400a8b4d0c222d9c6828b28802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31962 : (runProg 6 (evenMask 217) (s31962,get4 s31962 0) p31962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h80 h88 h100 h103 h104 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3366,Z7703,(R u1 Z3 1)⟩,⟨(R (R Z799 u8 8) u12 12),Z4334,(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,⟨Z1606,(R (R Z5332 u20 20) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z6340 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3595,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z4546,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1935,(R Z5607 u127 127),Z1935,Z1935⟩,⟨(R u49 Z2682 49),Z6494,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3821,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1310,(R Z4923 u12 12),Z1310,Z1310⟩,⟨Z2182,Z5978,Z2182,Z2182⟩,⟨Z2850,Z6654,Z2850,Z2850⟩⟩,⟨⟨Z550,Z4134,Z550,Z550⟩,⟨Z1453,(R Z5024 u12 12),Z1453,Z1453⟩,⟨(R u109 Z2323 109),(R Z6138 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3060 60),Z7318,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3455,Z7825,(R u65 Z26 65)⟩,⟨Z925,(R Z4368 u127 127),Z925,Z925⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5383 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6378,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3649,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1138,(R Z4619 u127 127),Z1138,Z1138⟩,⟨(R Z1972 u104 104),(R (R Z5731 u103 103) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2754,Z6535,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1351,(R (R Z4945 u12 12) u20 20),Z1351,Z1351⟩,⟨Z2212,Z6010,Z2212,Z2212⟩,⟨Z2893,Z6690,Z2893,Z2893⟩⟩,⟨⟨Z605,(R Z4190 u20 20),Z605,Z605⟩,⟨(R u93 Z1490 93),(R Z5047 u12 12),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6194,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7421 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,Z4462,Z969,Z969⟩,⟨(R Z1787 u36 36),(R Z5408 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2575,Z6426,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1165,Z4687,Z1165,Z1165⟩,⟨Z2038,Z5800,Z2038,Z2038⟩,⟨Z2781,(R Z6570 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z496,(R Z4066 u12 12),Z496,Z496⟩,⟨Z1377,(R Z4967 u12 12),Z1377,Z1377⟩,⟨(R u60 Z2248 60),(R Z6055 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2979,Z6854,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4236,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5114 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z6244,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7475 u80 80),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3563,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1025,Z4507,Z1025,Z1025⟩,⟨(R u100 Z1864 100),Z5526,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2614 113),(R Z6460 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3741,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1203,(R Z4730 u127 127),Z1203,Z1203⟩,⟨Z2152,(R Z5865 u127 127),Z2152,Z2152⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6610 u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z525,(R Z4104 u12 12),Z525,Z525⟩,⟨Z1411,(R (R Z4994 u12 12) u103 103),Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z6086,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3018,(R Z7073 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z724,(R (R Z4282 u20 20) u103 103),Z724,Z724⟩,⟨(R u29 Z1555 29),(R Z5203 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6302 u80 80) u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3318,(R Z7544 u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3375,Z7761,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4343,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1625 64),(R Z5345 u20 20),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2514 113),(R Z6344 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z141,Z3615,Z141,Z141⟩,⟨Z1101,(R Z4551 u127 127),Z1101,Z1101⟩,⟨Z1943,Z5658,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z6504 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3837,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1327,(R Z4928 u12 12),Z1327,Z1327⟩,⟨Z2187,Z5986,Z2187,Z2187⟩,⟨(R u64 Z2855 64),Z6662,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z557,Z4148,Z557,Z557⟩,⟨(R Z1464 u124 124),(R (R Z5030 u12 12) u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2328 109),Z6148,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7390,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,Z7846,(R u65 Z30 65)⟩,⟨Z931,(R Z4392 u103 103),Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5388 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z6394,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z184 72),Z3674,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1143 u88 88),(R Z4634 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1976 u104 104),Z5738,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2763,Z6542,Z2763,Z2763⟩⟩,⟨⟨Z466,Z3886,Z466,Z466⟩,⟨Z1355,(R (R Z4950 u12 12) u20 20),Z1355,Z1355⟩,⟨Z2223,Z6018,Z2223,Z2223⟩,⟨(R u113 Z2927 113),Z6704,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4210,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5053 u12 12) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),(R Z6202 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7434 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,Z4470,Z979,Z979⟩,⟨(R u100 Z1800 100),(R (R Z5417 u20 20) u127 127),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2579 49),Z6434,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3716,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1186,Z4694,Z1186,Z1186⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z5813 u127 127),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2785,Z6580,Z2785,Z2785⟩⟩,⟨⟨Z500,(R Z4078 u12 12),Z500,Z500⟩,⟨Z1388,(R Z4974 u12 12),Z1388,Z1388⟩,⟨(R u100 Z2270 100),Z6062,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z2993 u124 124),(R (R Z6938 u80 80) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z685,(R Z4251 u127 127),Z685,Z685⟩,⟨(R u93 Z1527 93),Z5142,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z6255,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7486 u80 80),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3570,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1035,Z4520,Z1035,Z1035⟩,⟨(R (R u100 Z1869 100) u104 104),Z5537,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2626,(R Z6468 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z298,Z3763,Z298,Z298⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4905 u12 12) u20 20),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2157,(R Z5907 u88 88),Z2157,Z2157⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6620 u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4115 u12 12),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u60 Z1417 60),(R (R Z5001 u12 12) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2307 45),Z6096,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7099 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z750,(R Z4294 u20 20),Z750,Z750⟩,⟨(R u29 Z1565 29),(R Z5257 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z6312 u80 80),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩,⟨Z3333,Z7603,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3410,(R Z7801 u104 104),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4351,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5358 u20 20),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2518 113),Z6362,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3635,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1112,Z4595,Z1112,Z1112⟩,⟨Z1948,(R Z5701 u127 127),Z1948,Z1948⟩,⟨Z2731,Z6512,Z2731,Z2731⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3866,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1335,(R Z4932 u12 12),Z1335,Z1335⟩,⟨Z2197,Z5994,Z2197,Z2197⟩,⟨Z2859,Z6674,Z2859,Z2859⟩⟩,⟨⟨Z562,Z4170,Z562,Z562⟩,⟨(R u29 Z1479 29),(R (R (R Z5035 u12 12) u103 103) u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2332 45),Z6156,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3068 60),(R (R Z7403 u80 80) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z35,Z35⟩,⟨Z936,Z4414,Z936,Z936⟩,⟨(R Z1734 u36 36),(R (R Z5395 u20 20) u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2551 113),Z6410,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3684,Z194,Z194⟩,⟨(R Z1147 u88 88),(R (R Z4646 u103 103) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1984,Z5745,Z1984,Z1984⟩,⟨Z2771,Z6550,Z2771,Z2771⟩⟩,⟨⟨(R Z481 u12 12),(R Z4054 u12 12),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1359,(R Z4955 u12 12),Z1359,Z1359⟩,⟨Z2236,Z6030,Z2236,Z2236⟩,⟨Z2946,(R (R Z6781 u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4220,Z618,Z618⟩,⟨(R u93 Z1498 93),Z5068,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6212,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3201,(R Z7446 u80 80),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,(R Z4483 u103 103),Z985,Z985⟩,⟨(R u100 Z1847 100),Z5476,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2590 49),Z6442,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3724,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1192,(R Z4706 u127 127),Z1192,Z1192⟩,⟨(R u109 Z2116 109),(R (R Z5827 u103 103) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2796,Z6588,Z2796,Z2796⟩⟩,⟨⟨Z504,(R (R Z4090 u12 12) u103 103),Z504,Z504⟩,⟨Z1395,(R Z4980 u12 12),Z1395,Z1395⟩,⟨(R u100 Z2277 100),(R Z6070 u104 104),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z2998 u124 124),(R Z6971 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z696,(R Z4260 u20 20),Z696,Z696⟩,⟨(R u93 Z1531 93),Z5158,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6262 u104 104),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7523 u104 104),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1040 u88 88),Z4527,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1880 45),(R Z5562 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2661,(R Z6476 u88 88),Z2661,Z2661⟩⟩,⟨⟨Z316,Z3794,Z316,Z316⟩,⟨(R u29 Z1255 29),(R Z4912 u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2161,Z5954,Z2161,Z2161⟩,⟨(R u64 Z2842 64),Z6630,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z541,(R (R Z4120 u12 12) u127 127),Z541,Z541⟩,⟨Z1440,(R Z5006 u12 12),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6118,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3051 u127 127),Z7168,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4306 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1569 29),(R Z5267 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2493 49),(R (R Z6318 u80 80) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3352,Z7628,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R Z7808 u104 104),(R u65 Z22 65)⟩,⟨(R Z907 u20 20),Z4363,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5368 u20 20),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2523 49),(R Z6370 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3642,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1120,Z4608,Z1120,Z1120⟩,⟨Z1960,Z5720,Z1960,Z1960⟩,⟨Z2746,Z6520,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,(R (R Z4937 u12 12) u20 20),Z1344,Z1344⟩,⟨Z2205,Z6002,Z2205,Z2205⟩,⟨(R (R Z2889 u88 88) u104 104),Z6681,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z594,Z4183,Z594,Z594⟩,⟨(R u93 Z1486 93),(R Z5042 u12 12),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),(R Z6186 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u60 Z3072 60),(R Z7413 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z960 u20 20),Z4426,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u100 Z1751 100),(R Z5401 u20 20),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2555 113),(R Z6418 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3691,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1154,Z4667,Z1154,Z1154⟩,⟨Z2001,(R Z5791 u103 103),Z2001,Z2001⟩,⟨Z2775,Z6558,Z2775,Z2775⟩⟩,⟨⟨Z488,(R (R Z4060 u12 12) u20 20),Z488,Z488⟩,⟨Z1368,(R Z4962 u12 12),Z1368,Z1368⟩,⟨Z2240,Z6046,Z2240,Z2240⟩,⟨(R u60 Z2959 60),(R Z6791 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4227,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5083 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),Z6220,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3208 u128 128),(R Z7459 u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3543,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,Z4494,Z1018,Z1018⟩,⟨(R u100 Z1854 100),Z5510,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2604 113),(R Z6452 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3735,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1196 u88 88),Z4716,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2145,(R Z5846 u127 127),Z2145,Z2145⟩,⟨Z2808,Z6596,Z2808,Z2808⟩⟩,⟨⟨Z509,(R Z4098 u12 12),Z509,Z509⟩,⟨Z1407,(R Z4989 u12 12),Z1407,Z1407⟩,⟨(R u100 Z2286 100),Z6078,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u60 Z3006 60),Z7029,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4272 u20 20),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5182 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2453,Z6278,Z2453,Z2453⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7540 u104 104),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1056 29),Z4535,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1920 u103 103),(R Z5583 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u100 Z2670 100),(R Z6484 u88 88),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R u72 Z328 72),Z3811,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1293 93),(R Z4919 u12 12),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,Z5964,Z2177,Z2177⟩,⟨Z2846,Z6638,Z2846,Z2846⟩⟩,⟨⟨Z545,(R Z4126 u20 20),Z545,Z545⟩,⟨Z1445,(R (R Z5011 u12 12) u127 127),Z1445,Z1445⟩,⟨(R u109 Z2319 109),Z6131,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3056 60),Z7285,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z781,Z4314,Z781,Z781⟩,⟨(R u93 Z1590 93),(R Z5309 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R Z6324 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R (R Z7661 u88 88) u104 104),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3368,Z7725,(R u1 Z4 1)⟩,⟨(R (R Z802 u8 8) u12 12),Z4336,(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨Z1620,(R Z5335 u20 20),Z1620,Z1620⟩,⟨(R u113 Z2511 113),(R Z6341 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3596,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1091,Z4547,Z1091,Z1091⟩,⟨Z1936,Z5620,Z1936,Z1936⟩,⟨(R u49 Z2687 49),Z6496,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3823,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1315,(R Z4924 u12 12),Z1315,Z1315⟩,⟨Z2183,Z5980,Z2183,Z2183⟩,⟨(R u64 Z2851 64),Z6656,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z551,Z4136,Z551,Z551⟩,⟨Z1456,(R Z5025 u12 12),Z1456,Z1456⟩,⟨(R u109 Z2324 109),(R Z6140 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3061 60),Z7323,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3456,Z7835,(R u65 Z27 65)⟩,⟨Z926,Z4386,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5384 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z6382,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3651,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1139,(R Z4620 u127 127),Z1139,Z1139⟩,⟨(R Z1973 u104 104),Z5732,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2755,Z6536,Z2755,Z2755⟩⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,⟨Z1352,(R (R Z4946 u12 12) u20 20),Z1352,Z1352⟩,⟨Z2214,Z6012,Z2214,Z2214⟩,⟨(R u49 Z2895 49),Z6692,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z606,(R Z4192 u20 20),Z606,Z606⟩,⟨(R u93 Z1491 93),(R Z5049 u12 12),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6196,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7425 u80 80) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z970,Z4463,Z970,Z970⟩,⟨(R Z1788 u36 36),(R Z5410 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2576 49),Z6428,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z256,Z3712,Z256,Z256⟩,⟨Z1167,(R Z4690 u127 127),Z1167,Z1167⟩,⟨Z2044,(R Z5801 u127 127),Z2044,Z2044⟩,⟨Z2782,(R Z6572 u104 104),Z2782,Z2782⟩⟩,⟨⟨Z497,(R Z4070 u12 12),Z497,Z497⟩,⟨Z1380,(R Z4968 u12 12),Z1380,Z1380⟩,⟨(R u60 Z2254 60),(R Z6056 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2989,Z6876,Z2989,Z2989⟩⟩,⟨⟨Z671,Z4238,Z671,Z671⟩,⟨(R u29 Z1508 29),(R Z5126 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R Z6246 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3267 64),(R Z7477 u80 80),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,(R Z4510 u127 127),Z1029,Z1029⟩,⟨(R (R u100 Z1865 100) u104 104),Z5527,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2615 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3756,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1205,(R Z4731 u127 127),Z1205,Z1205⟩,⟨Z2154,(R Z5868 u127 127),Z2154,Z2154⟩,⟨(R Z2835 u127 127),(R Z6612 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z528,(R Z4106 u12 12),Z528,Z528⟩,⟨Z1412,(R Z4997 u12 12),Z1412,Z1412⟩,⟨(R u45 Z2301 45),Z6088,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3041,(R Z7078 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z729,(R (R Z4284 u20 20) u103 103),Z729,Z729⟩,⟨(R u29 Z1556 29),(R (R Z5207 u20 20) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6306 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3319,Z7548,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3382,Z7777,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4346,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1626 64),(R Z5347 u20 20),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3620,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1107,(R Z4552 u127 127),Z1107,Z1107⟩,⟨Z1945,(R Z5662 u127 127),Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6506,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3854,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1329,(R (R Z4929 u12 12) u103 103),Z1329,Z1329⟩,⟨Z2189,Z5988,Z2189,Z2189⟩,⟨Z2856,Z6664,Z2856,Z2856⟩⟩,⟨⟨Z559,Z4156,Z559,Z559⟩,⟨(R Z1465 u124 124),(R (R Z5031 u12 12) u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2329,Z6150,Z2329,Z2329⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7393,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z4403,Z932,Z932⟩,⟨Z1712,(R (R Z5389 u20 20) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z6402 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3675,(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨(R Z1144 u88 88),(R Z4636 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1978,Z5741,Z1978,Z1978⟩,⟨Z2764,Z6544,Z2764,Z2764⟩⟩,⟨⟨Z476,(R Z4050 u12 12),Z476,Z476⟩,⟨Z1356,(R (R (R Z4951 u12 12) u20 20) u127 127),Z1356,Z1356⟩,⟨Z2224,Z6020,Z2224,Z2224⟩,⟨(R u113 Z2928 113),Z6766,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4211,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5056 u12 12) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R Z6204 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,(R Z7435 u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,Z4472,Z980,Z980⟩,⟨(R u100 Z1801 100),(R Z5423 u103 103),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2587 49),Z6436,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3718,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1187,Z4696,Z1187,Z1187⟩,⟨(R u45 Z2084 45),(R Z5816 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2786,Z6582,Z2786,Z2786⟩⟩,⟨⟨Z501,(R Z4080 u12 12),Z501,Z501⟩,⟨Z1390,(R Z4975 u12 12),Z1390,Z1390⟩,⟨Z2272,Z6064,Z2272,Z2272⟩,⟨(R Z2994 u124 124),(R Z6942 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z686,(R Z4254 u20 20),Z686,Z686⟩,⟨(R u93 Z1528 93),Z5143,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6256,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z7493 u104 104),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1036 u88 88),(R Z4522 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5541 u127 127),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2628,(R Z6470 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4907 u12 12),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2158,(R Z5923 u104 104),Z2158,Z2158⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6622 u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4116 u12 12),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u60 Z1420 60),(R Z5003 u12 12),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2312 45),Z6102,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7110 u88 88) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z767,(R Z4295 u20 20),Z767,Z767⟩,⟨(R u29 Z1566 29),Z5259,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),(R Z6314 u80 80),(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩,⟨Z3335,(R Z7608 u104 104),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R Z7803 u104 104),(R u65 Z19 65)⟩,⟨Z883,Z4354,Z883,Z883⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5362 u20 20) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2519 113),Z6366,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3637,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1114,Z4599,Z1114,Z1114⟩,⟨Z1949,(R Z5704 u127 127),Z1949,Z1949⟩,⟨Z2734,Z6514,Z2734,Z2734⟩⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,⟨Z1337,(R Z4933 u12 12),Z1337,Z1337⟩,⟨Z2198,Z5996,Z2198,Z2198⟩,⟨(R u64 Z2860 64),Z6676,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z563,Z4171,Z563,Z563⟩,⟨(R u29 Z1483 29),(R Z5037 u12 12),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),(R Z6174 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7407 u80 80),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3470,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z953,(R Z4418 u127 127),Z953,Z953⟩,⟨(R Z1735 u36 36),(R (R (R Z5396 u20 20) u103 103) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2552 113),Z6412,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3688,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,(R (R Z4647 u103 103) u127 127),Z1148,Z1148⟩,⟨Z1987,(R Z5746 u127 127),Z1987,Z1987⟩,⟨Z2772,Z6552,Z2772,Z2772⟩⟩,⟨⟨(R Z483 u12 12),(R Z4055 u12 12),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1360,(R Z4957 u12 12),Z1360,Z1360⟩,⟨Z2237,Z6034,Z2237,Z2237⟩,⟨Z2952,(R Z6784 u80 80),Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4222 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),(R Z5072 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),Z6214,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3205 u128 128),(R Z7451 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,Z4487,Z986,Z986⟩,⟨(R u100 Z1848 100),Z5477,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2591 49),Z6444,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3725,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1193,(R Z4707 u127 127),Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R (R Z5831 u103 103) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2797,Z6590,Z2797,Z2797⟩⟩,⟨⟨Z506,(R (R Z4092 u12 12) u103 103),Z506,Z506⟩,⟨Z1396,(R Z4982 u12 12),Z1396,Z1396⟩,⟨(R u100 Z2279 100),(R Z6072 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z2999,(R Z7009 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z714,(R Z4261 u20 20),Z714,Z714⟩,⟨(R u93 Z1532 93),Z5160,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,Z6270,Z2435,Z2435⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7531 u104 104),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),Z4530,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1886 45),Z5567,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u100 Z2664 100),(R Z6478 u88 88),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z320,Z3795,Z320,Z320⟩,⟨(R u93 Z1281 93),(R Z4915 u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2162,Z5956,Z2162,Z2162⟩,⟨Z2843,Z6632,Z2843,Z2843⟩⟩,⟨⟨Z542,Z4122,Z542,Z542⟩,⟨Z1441,(R Z5007 u12 12),Z1441,Z1441⟩,⟨(R u109 Z2316 109),(R Z6122 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7200 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4308 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),Z5280,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),(R (R Z6319 u80 80) u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3353,(R (R Z7635 u88 88) u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R Z7810 u104 104),(R u65 Z23 65)⟩,⟨Z920,Z4364,Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5371 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6371 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3644,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1127,Z4615,Z1127,Z1127⟩,⟨Z1968,(R Z5724 u127 127),Z1968,Z1968⟩,⟨Z2748,Z6524,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,(R (R Z4939 u12 12) u20 20),Z1347,Z1347⟩,⟨Z2209,Z6004,Z2209,Z2209⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6682,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z595,(R Z4186 u127 127),Z595,Z595⟩,⟨(R u93 Z1487 93),(R Z5043 u12 12),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),(R Z6188 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u60 Z3076 60),(R Z7414 u80 80),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z962,Z4427,Z962,Z962⟩,⟨Z1756,(R Z5403 u20 20),Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z6420 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3692,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,(R Z4671 u127 127),Z1155,Z1155⟩,⟨Z2003,(R Z5792 u103 103),Z2003,Z2003⟩,⟨Z2776,Z6560,Z2776,Z2776⟩⟩,⟨⟨Z489,(R Z4062 u12 12),Z489,Z489⟩,⟨Z1369,(R Z4964 u12 12),Z1369,Z1369⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,⟨(R u60 Z2962 60),(R Z6798 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4231,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5086 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6224,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,(R (R Z7462 u80 80) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z87,Z3545,Z87,Z87⟩,⟨Z1019,Z4495,Z1019,Z1019⟩,⟨(R u100 Z1858 100),Z5519,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2605 113),(R Z6454 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3737,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1197 u88 88),(R Z4718 u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2146,(R Z5856 u127 127),Z2146,Z2146⟩,⟨Z2810,(R Z6604 u104 104),Z2810,Z2810⟩⟩,⟨⟨Z510,(R Z4099 u12 12),Z510,Z510⟩,⟨Z1408,(R (R Z4990 u12 12) u127 127),Z1408,Z1408⟩,⟨(R Z2291 u124 124),Z6080,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u60 Z3009 60),Z7032,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4277 u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5186 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u64 Z2454 64),Z6288,(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7541 u104 104),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),Z4536,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨(R u100 Z2673 100),(R Z6486 u88 88),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨(R u72 Z329 72),Z3813,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1304,(R (R Z4920 u12 12) u127 127),Z1304,Z1304⟩,⟨Z2178,Z5966,Z2178,Z2178⟩,⟨Z2847,Z6640,Z2847,Z2847⟩⟩,⟨⟨Z546,(R Z4128 u20 20),Z546,Z546⟩,⟨Z1447,(R (R Z5021 u12 12) u103 103),Z1447,Z1447⟩,⟨(R u109 Z2320 109),Z6132,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7298 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z787,Z4316,Z787,Z787⟩,⟨(R u93 Z1591 93),(R Z5322 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),(R Z6328 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3361,(R (R Z7663 u88 88) u104 104),Z3361,Z3361⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3370,Z7728,(R u1 Z5 1)⟩,⟨(R (R Z803 u8 8) u12 12),(R Z4338 u103 103),(R (R Z803 u8 8) u12 12),(R (R Z803 u8 8) u12 12)⟩,⟨Z1623,(R Z5336 u20 20),Z1623,Z1623⟩,⟨(R u113 Z2512 113),(R Z6342 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z4548,Z1095,Z1095⟩,⟨Z1937,(R Z5646 u127 127),Z1937,Z1937⟩,⟨(R u49 Z2688 49),Z6498,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3824,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1321,(R Z4925 u12 12),Z1321,Z1321⟩,⟨Z2184,(R Z5982 u88 88),Z2184,Z2184⟩,⟨Z2852,Z6658,Z2852,Z2852⟩⟩,⟨⟨Z554,Z4146,Z554,Z554⟩,⟨(R Z1462 u124 124),(R Z5027 u12 12),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2325 109),Z6144,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3062 60),Z7360,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,Z7838,(R u65 Z28 65)⟩,⟨Z928,Z4388,Z928,Z928⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5385 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z181,Z3671,Z181,Z181⟩,⟨Z1140,(R Z4630 u103 103),Z1140,Z1140⟩,⟨(R Z1974 u104 104),Z5733,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2757,(R Z6538 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨Z1353,(R (R Z4947 u12 12) u20 20),Z1353,Z1353⟩,⟨Z2217,Z6014,Z2217,Z2217⟩,⟨Z2916,Z6694,Z2916,Z2916⟩⟩,⟨⟨Z607,Z4195,Z607,Z607⟩,⟨(R u93 Z1492 93),(R (R Z5050 u12 12) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6198,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7430 u80 80) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R Z4466 u127 127),Z971,Z971⟩,⟨(R Z1789 u36 36),(R (R Z5411 u20 20) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2577 49),Z6430,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z265,Z3713,Z265,Z265⟩,⟨Z1172,(R Z4691 u127 127),Z1172,Z1172⟩,⟨(R (R Z2053 u8 8) u36 36),Z5802,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2783,Z6576,Z2783,Z2783⟩⟩,⟨⟨Z498,(R Z4071 u12 12),Z498,Z498⟩,⟨Z1382,(R Z4970 u12 12),Z1382,Z1382⟩,⟨(R (R Z2264 u12 12) u36 36),Z6058,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z2990,Z6879,Z2990,Z2990⟩⟩,⟨⟨Z682,Z4247,Z682,Z682⟩,⟨(R u29 Z1509 29),(R Z5137 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2396 45),Z6252,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3268 64),(R Z7481 u80 80),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3568,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1030,(R Z4512 u127 127),Z1030,Z1030⟩,⟨(R (R u100 Z1866 100) u104 104),Z5528,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2616 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z3758,Z291,Z291⟩,⟨Z1210,(R Z4732 u127 127),Z1210,Z1210⟩,⟨Z2155,(R Z5871 u127 127),Z2155,Z2155⟩,⟨(R Z2836 u103 103),(R Z6614 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z531,(R Z4108 u12 12),Z531,Z531⟩,⟨Z1413,(R Z4998 u12 12),Z1413,Z1413⟩,⟨(R u45 Z2302 45),Z6090,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3045,(R Z7080 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z747,(R Z4288 u20 20),Z747,Z747⟩,⟨(R u29 Z1557 29),Z5242,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6310 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3320,Z7559,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3385,Z7789,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4347,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1627,(R Z5354 u20 20),Z1627,Z1627⟩,⟨(R u113 Z2516 113),(R Z6354 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3632,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1108,(R Z4590 u103 103),Z1108,Z1108⟩,⟨Z1946,Z5675,Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z6508,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3858,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1330,(R Z4930 u12 12),Z1330,Z1330⟩,⟨Z2191,Z5990,Z2191,Z2191⟩,⟨(R u64 Z2857 64),Z6666,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z560,(R Z4158 u103 103),Z560,Z560⟩,⟨(R u29 Z1472 29),(R (R Z5032 u12 12) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2330 45),Z6152,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3066 60),(R (R Z7399 u80 80) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z4406,Z933,Z933⟩,⟨Z1729,(R (R Z5391 u20 20) u103 103),Z1729,Z1729⟩,⟨(R u113 Z2549 113),(R Z6404 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z3677,(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨(R Z1145 u88 88),(R Z4643 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1982,(R Z5742 u127 127),Z1982,Z1982⟩,⟨Z2768,Z6546,Z2768,Z2768⟩⟩,⟨⟨Z478,(R Z4051 u12 12),Z478,Z478⟩,⟨Z1357,(R Z4952 u12 12),Z1357,Z1357⟩,⟨Z2225,Z6022,Z2225,Z2225⟩,⟨(R u113 Z2933 113),Z6770,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4212,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5057 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6208,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3169 64),(R Z7442 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z983,Z4479,Z983,Z983⟩,⟨(R Z1817 u103 103),Z5459,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z6438,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3719,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1190,Z4703,Z1190,Z1190⟩,⟨(R u45 Z2090 45),(R Z5817 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2787,Z6584,Z2787,Z2787⟩⟩,⟨⟨Z502,(R Z4087 u12 12),Z502,Z502⟩,⟨Z1391,(R Z4977 u12 12),Z1391,Z1391⟩,⟨(R u100 Z2273 100),Z6066,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z2995 u124 124),(R Z6944 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z694,(R Z4256 u20 20),Z694,Z694⟩,⟨(R u93 Z1529 93),(R Z5147 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),Z6258,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3273 64),(R (R Z7504 u88 88) u104 104),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3574,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1037 u88 88),(R Z4523 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1871,Z5554,Z1871,Z1871⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z6472 u88 88),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z314,Z3767,Z314,Z314⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4909 u12 12),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2159,Z5935,Z2159,Z2159⟩,⟨Z2840,(R Z6623 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4118 u12 12) u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u60 Z1426 60),(R (R Z5004 u12 12) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2313 109),(R Z6110 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3049 u124 124),(R Z7148 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z768,(R Z4296 u20 20),Z768,Z768⟩,⟨(R u29 Z1567 29),Z5262,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),(R Z6315 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R Z7610 u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R Z7804 u104 104),(R u65 Z20 65)⟩,⟨(R Z904 u20 20),Z4356,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5364 u20 20),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2521 113),Z6368,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z3639,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1116,Z4603,Z1116,Z1116⟩,⟨Z1950,Z5718,Z1950,Z1950⟩,⟨Z2736,Z6516,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,(R Z4935 u12 12),Z1342,Z1342⟩,⟨Z2199,(R Z5998 u104 104),Z2199,Z2199⟩,⟨Z2867,Z6678,Z2867,Z2867⟩⟩,⟨⟨Z564,Z4172,Z564,Z564⟩,⟨(R u93 Z1484 93),(R Z5040 u12 12),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z6178,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7409 u80 80),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3471,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z957 u20 20),(R Z4420 u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1736 u36 36),(R Z5398 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2553 113),Z6414,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z218,Z3689,Z218,Z218⟩,⟨Z1149,(R (R Z4648 u103 103) u127 127),Z1149,Z1149⟩,⟨Z1994,(R Z5749 u127 127),Z1994,Z1994⟩,⟨Z2773,Z6554,Z2773,Z2773⟩⟩,⟨⟨(R Z485 u12 12),(R Z4056 u12 12),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1362,(R Z4960 u12 12),Z1362,Z1362⟩,⟨Z2238,Z6036,Z2238,Z2238⟩,⟨Z2956,(R (R Z6785 u80 80) u104 104),Z2956,Z2956⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4223 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,(R Z5073 u20 20),Z1500,Z1500⟩,⟨Z2382,Z6216,Z2382,Z2382⟩,⟨(R Z3206 u128 128),(R (R Z7453 u80 80) u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z988,Z4490,Z988,Z988⟩,⟨(R u100 Z1852 100),(R Z5502 u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2602 113),(R Z6450 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3729,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1194,(R Z4708 u127 127),Z1194,Z1194⟩,⟨Z2136,(R (R Z5834 u103 103) u127 127),Z2136,Z2136⟩,⟨Z2803,Z6592,Z2803,Z2803⟩⟩,⟨⟨Z507,(R Z4094 u12 12),Z507,Z507⟩,⟨Z1400,(R (R Z4983 u12 12) u103 103),Z1400,Z1400⟩,⟨Z2281,Z6074,Z2281,Z2281⟩,⟨(R u60 Z3000 60),(R Z7011 u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z715,(R Z4262 u20 20),Z715,Z715⟩,⟨(R u93 Z1533 93),(R Z5164 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2450,Z6272,Z2450,Z2450⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7532,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z4531,Z1042,Z1042⟩,⟨(R u109 Z1905 109),Z5568,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u100 Z2666 100),(R Z6480 u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R Z321 u8 8),Z3799,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1286 93),(R Z4916 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,Z5958,Z2171,Z2171⟩,⟨Z2844,Z6634,Z2844,Z2844⟩⟩,⟨⟨Z543,Z4123,Z543,Z543⟩,⟨Z1442,(R Z5008 u12 12),Z1442,Z1442⟩,⟨(R u109 Z2317 109),Z6126,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3054 60),(R Z7207 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4310 u20 20) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5302 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),(R (R Z6320 u80 80) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3355,(R Z7641 u88 88),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R Z7813 u104 104),(R u65 Z24 65)⟩,⟨Z921,(R Z4366 u127 127),Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5372 u20 20) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6372 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z175,Z3645,Z175,Z175⟩,⟨Z1128,Z4616,Z1128,Z1128⟩,⟨Z1969,(R Z5726 u103 103),Z1969,Z1969⟩,⟨Z2749,Z6528,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z441 65),Z3880,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,(R (R Z4943 u12 12) u20 20),Z1348,Z1348⟩,⟨Z2210,Z6006,Z2210,Z2210⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6683,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z599,(R Z4187 u127 127),Z599,Z599⟩,⟨(R u93 Z1488 93),(R Z5045 u12 12),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),Z6190,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7415 u80 80) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z967,(R Z4438 u103 103),Z967,Z967⟩,⟨Z1763,(R Z5404 u20 20),Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z6422,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3707,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1158,Z4675,Z1158,Z1158⟩,⟨Z2032,Z5797,Z2032,Z2032⟩,⟨Z2778,Z6562,Z2778,Z2778⟩⟩,⟨⟨Z491,(R Z4064 u12 12),Z491,Z491⟩,⟨Z1370,(R (R Z4965 u12 12) u127 127),Z1370,Z1370⟩,⟨Z2242,Z6052,Z2242,Z2242⟩,⟨Z2965,Z6809,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4234,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5087 u20 20) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6228,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3216 64),(R (R Z7466 u80 80) u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨Z88,Z3547,Z88,Z88⟩,⟨Z1023,Z4500,Z1023,Z1023⟩,⟨(R u100 Z1859 100),(R Z5520 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2612 113),(R Z6456 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3738,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1198 u88 88),(R Z4719 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,(R Z5862 u127 127),Z2150,Z2150⟩,⟨Z2817,(R Z6606 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z511,(R Z4102 u12 12),Z511,Z511⟩,⟨Z1409,(R Z4991 u12 12),Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z6082,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3012,(R Z7069 u80 80),Z3012,Z3012⟩⟩,⟨⟨(R Z721 u80 80),(R Z4278 u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,(R Z5189 u127 127),Z1553,Z1553⟩,⟨(R u64 Z2455 64),(R Z6294 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7542 u104 104),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z4538,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1925,(R Z5597 u127 127),Z1925,Z1925⟩,⟨(R Z2676 u124 124),(R Z6487 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u72 Z331 72),Z3816,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1307,(R (R Z4921 u12 12) u20 20),Z1307,Z1307⟩,⟨Z2180,(R Z5970 u80 80),Z2180,Z2180⟩,⟨(R u64 Z2848 64),Z6644,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z547,Z4130,Z547,Z547⟩,⟨Z1450,(R Z5022 u12 12),Z1450,Z1450⟩,⟨(R u109 Z2321 109),Z6134,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7305 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z793,Z4327,Z793,Z793⟩,⟨(R u93 Z1593 93),(R Z5328 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R Z6330 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3363,(R Z7669 u88 88),Z3363,Z3363⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,Z7739,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4340 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1624 64),(R Z5343 u20 20),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2513 113),(R Z6343 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z139,Z3614,Z139,Z139⟩,⟨Z1096,(R Z4550 u127 127),Z1096,Z1096⟩,⟨Z1940,(R Z5652 u127 127),Z1940,Z1940⟩,⟨(R u113 Z2708 113),Z6500,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3830,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1322,(R Z4926 u12 12),Z1322,Z1322⟩,⟨Z2185,(R Z5984 u88 88),Z2185,Z2185⟩,⟨Z2853,Z6660,Z2853,Z2853⟩⟩,⟨⟨Z555,Z4147,Z555,Z555⟩,⟨(R Z1463 u124 124),(R (R Z5028 u12 12) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2326 109),Z6146,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7368,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,Z7844,(R u65 Z29 65)⟩,⟨Z930,(R Z4390 u103 103),Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5386 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6390,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3672,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1142 u88 88),(R Z4631 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,(R Z5737 u127 127),Z1975,Z1975⟩,⟨Z2762,(R Z6540 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z465,Z3885,Z465,Z465⟩,⟨Z1354,(R (R Z4948 u12 12) u20 20),Z1354,Z1354⟩,⟨Z2220,Z6016,Z2220,Z2220⟩,⟨(R u113 Z2921 113),Z6696,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z611,Z4196,Z611,Z611⟩,⟨(R u93 Z1493 93),(R Z5052 u12 12),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z6200,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7432 u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z972,(R Z4467 u127 127),Z972,Z972⟩,⟨Z1791,(R (R Z5414 u20 20) u127 127),Z1791,Z1791⟩,⟨(R u49 Z2578 49),Z6432,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,Z3715,Z267,Z267⟩,⟨Z1174,(R Z4692 u127 127),Z1174,Z1174⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z5810 u127 127),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2784,Z6578,Z2784,Z2784⟩⟩,⟨⟨Z499,(R Z4074 u12 12),Z499,Z499⟩,⟨Z1383,(R (R Z4971 u12 12) u103 103),Z1383,Z1383⟩,⟨Z2269,Z6060,Z2269,Z2269⟩,⟨Z2991,(R Z6937 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z684,(R Z4250 u127 127),Z684,Z684⟩,⟨(R u29 Z1510 29),Z5139,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2397 45),Z6254,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z7484 u80 80),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3569,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1031,Z4519,Z1031,Z1031⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5531 u127 127),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2617 113),(R Z6466 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z293,Z3759,Z293,Z293⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4904 u12 12),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2156,Z5899,Z2156,Z2156⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6616 u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z532,(R Z4114 u12 12),Z532,Z532⟩,⟨Z1414,(R Z5000 u12 12),Z1414,Z1414⟩,⟨(R u45 Z2305 45),Z6092,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7087 u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z748,(R Z4290 u20 20),Z748,Z748⟩,⟨(R u29 Z1564 29),(R Z5246 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R Z6311 u80 80),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,⟨Z3328,(R (R Z7570 u88 88) u104 104),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3408,Z7792,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4350,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5357 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6358,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3633,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1111,(R Z4592 u103 103),Z1111,Z1111⟩,⟨Z1947,Z5693,Z1947,Z1947⟩,⟨(R u113 Z2720 113),Z6510,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3861,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1332,(R Z4931 u12 12),Z1332,Z1332⟩,⟨Z2194,Z5992,Z2194,Z2194⟩,⟨(R u64 Z2858 64),Z6668,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z561,(R Z4160 u103 103),Z561,Z561⟩,⟨(R u29 Z1477 29),(R (R Z5034 u12 12) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6154,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3067 60),(R Z7402 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z4408,Z934,Z934⟩,⟨(R Z1733 u36 36),(R (R Z5393 u20 20) u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2550 113),Z6408,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3682,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1146,(R Z4644 u103 103),Z1146,Z1146⟩,⟨Z1983,Z5743,Z1983,Z1983⟩,⟨Z2769,Z6548,Z2769,Z2769⟩⟩,⟨⟨(R Z480 u12 12),(R Z4052 u12 12),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1358,(R Z4954 u12 12),Z1358,Z1358⟩,⟨Z2235,Z6024,Z2235,Z2235⟩,⟨Z2942,(R Z6780 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z617 u80 80),Z4219,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1497 93),Z5064,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z6210,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,(R Z7444 u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z984,(R Z4482 u103 103),Z984,Z984⟩,⟨(R u100 Z1846 100),(R Z5463 u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2589 49),Z6440,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3722,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1191,(R Z4705 u127 127),Z1191,Z1191⟩,⟨(R u109 Z2110 109),(R Z5824 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2795,Z6586,Z2795,Z2795⟩⟩,⟨⟨Z503,(R Z4088 u12 12),Z503,Z503⟩,⟨Z1394,(R (R Z4978 u12 12) u127 127),Z1394,Z1394⟩,⟨Z2275,Z6068,Z2275,Z2275⟩,⟨(R Z2996 u124 124),(R Z6951 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z695,(R Z4258 u20 20),Z695,Z695⟩,⟨(R u93 Z1530 93),(R Z5157 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),Z6260,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3274 64),(R Z7514 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1038 u88 88),(R Z4524 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1873 45),Z5555,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u100 Z2660 100),(R Z6474 u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z315,Z3793,Z315,Z315⟩,⟨Z1254,(R Z4910 u12 12),Z1254,Z1254⟩,⟨Z2160,Z5939,Z2160,Z2160⟩,⟨Z2841,(R Z6624 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z539,(R (R Z4119 u12 12) u127 127),Z539,Z539⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5005 u12 12),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2314 109),Z6114,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7165,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4300 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1568 29),Z5263,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2491 49),(R Z6316 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3351,Z7625,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R Z7806 u104 104),(R u65 Z21 65)⟩,⟨(R Z906 u20 20),Z4362,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5365 u20 20) u103 103),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2522,(R Z6369 u104 104),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z172 72),Z3641,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1119,Z4604,Z1119,Z1119⟩,⟨Z1957,Z5719,Z1957,Z1957⟩,⟨Z2742,Z6518,Z2742,Z2742⟩⟩,⟨⟨Z429,Z3875,Z429,Z429⟩,⟨Z1343,(R (R Z4936 u12 12) u127 127),Z1343,Z1343⟩,⟨Z2204,(R Z6000 u104 104),Z2204,Z2204⟩,⟨(R (R Z2888 u88 88) u128 128),Z6680,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z593,Z4176,Z593,Z593⟩,⟨(R u93 Z1485 93),(R (R Z5041 u12 12) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6182,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R (R Z7411 u80 80) u88 88),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3472,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z959 u20 20),Z4422,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u100 Z1749 100),(R Z5399 u20 20),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2554 113),Z6416,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3690,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1153,Z4655,Z1153,Z1153⟩,⟨Z1996,(R Z5752 u127 127),Z1996,Z1996⟩,⟨Z2774,Z6556,Z2774,Z2774⟩⟩,⟨⟨Z486,(R (R Z4058 u12 12) u20 20),Z486,Z486⟩,⟨Z1365,(R Z4961 u12 12),Z1365,Z1365⟩,⟨Z2239,(R Z6042 u80 80),Z2239,Z2239⟩,⟨(R u60 Z2958 60),(R Z6789 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4224 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5079 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6218,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3207 u128 128),(R Z7457 u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1017,Z4492,Z1017,Z1017⟩,⟨(R u100 Z1853 100),(R Z5505 u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2603 113),(R Z6451 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,Z3733,Z282,Z282⟩,⟨(R Z1195 u88 88),Z4714,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2138,Z5843,Z2138,Z2138⟩,⟨Z2807,Z6594,Z2807,Z2807⟩⟩,⟨⟨Z508,(R Z4095 u12 12),Z508,Z508⟩,⟨Z1406,(R Z4986 u12 12),Z1406,Z1406⟩,⟨(R u100 Z2283 100),Z6076,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u60 Z3005 60),(R Z7014 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4270 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),Z5172,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 Z2452 64),Z6274,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3280 64),(R Z7539 u104 104),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3586,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z4534,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R Z5580 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2667,(R Z6482 u88 88),Z2667,Z2667⟩⟩,⟨⟨(R Z323 u8 8),Z3800,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1292 93),(R Z4917 u12 12),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2176,Z5962,Z2176,Z2176⟩,⟨(R u64 Z2845 64),Z6636,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z544,Z4124,Z544,Z544⟩,⟨Z1444,(R Z5010 u12 12),Z1444,Z1444⟩,⟨(R u109 Z2318 109),Z6130,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3055 60),(R Z7269 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z780,(R (R Z4312 u20 20) u127 127),Z780,Z780⟩,⟨(R u93 Z1582 93),(R Z5306 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),(R Z6323 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(R Z7653 u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,Z7823,(R u65 Z25 65)⟩,⟨Z923,(R Z4367 u127 127),Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5382 u20 20) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z6374,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3647,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1131,(R Z4618 u127 127),Z1131,Z1131⟩,⟨(R Z1971 u104 104),(R Z5727 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2750,Z6534,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R (R (R Z4944 u12 12) u20 20) u103 103),Z1349,Z1349⟩,⟨Z2211,Z6008,Z2211,Z2211⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6684,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z601,(R Z4188 u127 127),Z601,Z601⟩,⟨(R u93 Z1489 93),(R (R Z5046 u12 12) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6192,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7419 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z968,Z4451,Z968,Z968⟩,⟨Z1765,(R (R Z5407 u20 20) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6424,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨Z1160,Z4678,Z1160,Z1160⟩,⟨Z2033,Z5798,Z2033,Z2033⟩,⟨Z2780,Z6564,Z2780,Z2780⟩⟩,⟨⟨Z492,(R Z4065 u12 12),Z492,Z492⟩,⟨Z1374,(R Z4966 u12 12),Z1374,Z1374⟩,⟨(R u60 Z2245 60),(R Z6054 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2978,(R Z6827 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4235,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5101 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2393 45),Z6238,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3237,(R Z7472 u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3550,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1024,Z4506,Z1024,Z1024⟩,⟨(R u100 Z1860 100),Z5521,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2613 113),(R Z6458 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3739,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1199 u88 88),(R Z4720 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,Z5864,Z2151,Z2151⟩,⟨Z2820,(R Z6608 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z512,(R Z4103 u12 12),Z512,Z512⟩,⟨Z1410,(R Z4993 u12 12),Z1410,Z1410⟩,⟨(R u45 Z2298 45),Z6084,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3015,(R (R Z7070 u80 80) u88 88),Z3015,Z3015⟩⟩,⟨⟨Z722,(R Z4280 u20 20),Z722,Z722⟩,⟨(R u29 Z1554 29),(R Z5199 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2457,(R Z6298 u80 80),Z2457,Z2457⟩,⟨Z3317,(R Z7543 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),Z4540,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1931,Z5603,Z1931,Z1931⟩,⟨Z2681,(R Z6488 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z332 72),Z3818,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1309,(R Z4922 u12 12),Z1309,Z1309⟩,⟨Z2181,Z5974,Z2181,Z2181⟩,⟨(R u64 Z2849 64),Z6648,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z548,Z4132,Z548,Z548⟩,⟨Z1451,(R Z5023 u12 12),Z1451,Z1451⟩,⟨(R u109 Z2322 109),Z6136,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7312 u104 104),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R (R Z798 u8 8) u12 12),Z4328,(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨(R Z1604 u127 127),(R Z5331 u20 20),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2509 113),(R Z6334 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3365,(R Z7680 u88 88),Z3365,Z3365⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31962 ok31962)
