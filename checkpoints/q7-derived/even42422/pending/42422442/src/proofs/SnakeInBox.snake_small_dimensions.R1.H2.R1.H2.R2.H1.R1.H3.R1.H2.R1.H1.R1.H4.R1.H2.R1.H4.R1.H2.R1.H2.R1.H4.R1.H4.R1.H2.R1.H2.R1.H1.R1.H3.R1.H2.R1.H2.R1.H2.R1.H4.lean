import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s28684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 8560226107782356140102) (lf 57349)) (node (lf 303139) (lf 7896071238244798824472) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 7822284277342989189172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 130850474541083) (lf 16443613413) (lf 16443613413))) (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 15906218125) (lf 6715425576528734748700) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162573) (lf 8855355995265201438784) (lf 59928820162573) (lf 59928820162573)) (node (lf 110621361578709332567834670) (lf 8781388846397831544844) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7748434236364146507923) (lf 1080953531370700830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 8855220868584682405918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 85221279006728) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798700558169410289718) (lf 6789140491931134230550) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48929945346069) (lf 6346382606463792283672) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564843) (lf 7379562415175108132908) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 90168208588836) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 9003056033251550101540) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3375437) (lf 1062963869859545168) (lf 1597575)) (node (lf 1026919682161262724) (lf 9371864807339775852568) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646665) (lf 123157382692916) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 738665111585325064) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 16040452263) (lf 8264961085922410414108) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132676) (lf 9372026958916594040896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 70926084202605) (lf 1071933685718958092) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117108525703317) (lf 13087719478) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091751) (lf 8855256897381701435422) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 738675560569667598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896681) (lf 6789149506826970382372) (lf 16577896681) (lf 16577896681))) (node (node (lf 84122774184073) (lf 6715326495137909162008) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 117659287601196) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 1071947981182058534) (lf 17114587295) (lf 17114587295)) (node (lf 3162391) (lf 891803994274971686) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 7046750245) (lf 6346391615862070296604) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 8265006136212335362102) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145189) (lf 7305793433487435923464) (lf 16175145189) (lf 16175145189))) (node (node (lf 11611119757) (lf 900827138058944536) (lf 11611119757) (lf 11611119757)) (node (lf 12282388627) (lf 7822338307344378200092) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 8265105227498765598796) (lf 15101206733) (lf 15101206733)) (node (lf 16175177937) (lf 882783598196326414) (lf 16175177937) (lf 16175177937))) (node (node (lf 47832447000599) (lf 954873085252239432) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558581) (lf 9371864810638310735902) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 747682760227078164) (lf 761883) (lf 761883)) (node (lf 134156258083004) (lf 9002839860469435924516) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1269899) (lf 8264916047727113371672) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 7379517380278345973806) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 1071964473856475204) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 882806690624864312) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 8265096208204882935862) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177963) (lf 8707908112678497615880) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745353871) (lf 954852741669879836) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 9371954881531346681884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610181) (lf 698134917183275016) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662517) (lf 8707601874500905631764) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782161559) (lf 17047249022) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 7379481350381815316524) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 891797948437413910) (lf 1728667) (lf 1728667)) (node (lf 70927023611969) (lf 8781541981979301953572) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 999903581552459918) (lf 98966247473176) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 123156980039726) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 129752774836312) (lf 1990851) (lf 1990851)) (node (lf 3473717) (lf 891820486949388356) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 108860241805382) (lf 155659)) (node (lf 1351843) (lf 7527172385566955733016) (lf 1351843) (lf 1351843)) (node (lf 12027736550504451858498) (lf 9371810779537410097204) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 5534689829625983565832) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268778631) (lf 3211639) (lf 10268778631) (lf 10268778631)) (node (lf 1433647) (lf 98966515908636) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 123158187999296) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203907735783) (lf 828739305840508940) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801155093) (lf 11544059948) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 7527082316872943042590) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 738675560435449868) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 738672808166719510) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301641) (lf 7084252369413516525592) (lf 31337759301641) (lf 31337759301641)) (node (lf 1400987) (lf 7896071249239915102252) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 1071946881670430756) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 9003074047650059616292) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3490125) (lf 1071986461069115480) (lf 1335443)) (node (lf 3691307015) (lf 131951596797976) (lf 3691307015) (lf 3691307015)) (node (lf 40136939708425) (lf 8855392017465150701620) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 6789149491433807593480) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 3211649) (lf 1155085) (lf 1155085)) (node (lf 1433773) (lf 105563585773596) (lf 1433773) (lf 1433773)) (node (lf 8707854107422429315212) (lf 123158724870216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 6789140487533087719438) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339626117) (lf 954868685058244672) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 7822284265248361283614) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 891797947900542990) (lf 53332287348809) (lf 53332287348809)) (node (lf 16510779624) (lf 747687704002871332) (lf 16510779624) (lf 16510779624))) (node (node (lf 828746454143238280) (lf 86871619387416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548445) (lf 8265096202707324796972) (lf 1548445) (lf 1548445)) (node (lf 6510288977) (lf 936849887965347896) (lf 6510288977) (lf 6510288977)) (node (lf 3391773) (lf 1044926379995103270) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 13221568645) (lf 13221568645)) (node (lf 3825508361) (lf 7084261378811794538524) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745161) (lf 109963377180726) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 882780302345797640) (lf 1925227) (lf 1925227))) (node (node (lf 112710479093893) (lf 1008889885857701912) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579237) (lf 9371864809538799108124) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948553) (lf 139652204838996) (lf 16174948553) (lf 16174948553)) (node (lf 7986913395) (lf 9076861011850404134926) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517438318590189256710) (lf 13691543628) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953558553) (lf 131951999451166) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 85222083985428) (lf 680011) (lf 680011)) (node (lf 115457138711704186634747966) (lf 7674728330355460833316) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 103914386137229) (lf 6715398552731947221016) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 9371765740242601426990) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 108862053744710) (lf 1892581) (lf 1892581)) (node (lf 3440941) (lf 936849886153408568) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (node (lf 11068532857727317475340) (lf 8855211860285916020764) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663051) (lf 9372026953419035902006) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 1062924287440945160) (lf 16175177957) (lf 16175177957))) (node (node (lf 1712271) (lf 1008913529384468508) (lf 1712271) (lf 1712271)) (node (lf 134702322573461) (lf 7822194193255813709854) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 738675560167014408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007253) (lf 7674593213570546450452) (lf 2007253) (lf 2007253))) (node (node (lf 118208171532423) (lf 1008922877850550356) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992472) (lf 9371729710346070769708) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321749) (lf 1071941933532561430) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 936838888352776228) (lf 3162371) (lf 3162371))) (node (node (lf 6509813789) (lf 7084369463003828371480) (lf 6509813789) (lf 6509813789)) (node (lf 1663171) (lf 8265105211006091182126) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 135250333057112) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 8781587035567761784900) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1062963868517204048) (lf 1106053)) (node (lf 1351717) (lf 8265042148516679974936) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 8855337974269622157364) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 7231790284410349322248) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004101) (lf 3342711) (lf 13490004101) (lf 13490004101)) (node (lf 11142328850567594852390) (lf 8855247889082935050268) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871749) (lf 8265096213702441074752) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 936825694213242892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840616371656237060) (lf 1008900885470511148) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93694038668630720082395158) (lf 8264952079822667284510) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 882790748511567884) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783927) (lf 9002749780780306956310) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825410069) (lf 7822122132363240767512) (lf 3825410069) (lf 3825410069)) (node (lf 4362575901) (lf 109962706092076) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 828753601303609382) (lf 8523604055) (lf 8523604055)) (node (lf 3326221) (lf 1071946879858491428) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3342673) (lf 134149009473624) (lf 872488965)) (node (lf 127005875298439) (lf 8855392002071987912728) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745223) (lf 8855446060660679245876) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 8707610875103090622472) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121270128132100) (lf 878287699444989976) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1974445) (lf 8855301932278463594524) (lf 1974445) (lf 1974445)) (node (lf 62127843418185) (lf 8855392028460266979400) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577380161132323242064) (lf 738668410120208398) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7822122132367603810436) (lf 1008911880586788928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 9371810767442782191646) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972287513) (lf 1062934733740933134) (lf 48933972287513) (lf 48933972287513)) (node (lf 16510681272) (lf 747687706687225892) (lf 16510681272) (lf 16510681272))) (node (node (lf 101165338640520) (lf 8855148807692109463576) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362592287) (lf 8855446056262632734764) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095056) (lf 1071957876786708536) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522845) (lf 1044926381605847078) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3342681) (lf 11074183301) (lf 11074183301)) (node (lf 1333122668064718884) (lf 7895918118056491204636) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 128107132035271) (lf 9371846809433940754486) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 9076689871766028861448) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448981879698046982) (lf 783715955829489692) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64324987412501) (lf 131951865233436) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430150867) (lf 131956428636256) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 675621313871790100) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301523) (lf 1008918479804039244) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 8855392005370522796062) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 1071941933398343700) (lf 1827037) (lf 1827037)) (node (lf 140204310388927) (lf 8781532974780047196196) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 990895282651873428) (lf 95667712540696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325151) (lf 8265006131814288850990) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 1107994370387132486) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 9076861034940148318264) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (node (lf 11611234469) (lf 7379481341585722294300) (lf 11611234469) (lf 11611234469)) (node (lf 1679437) (lf 7896107289032050409536) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 6125057699778824273932) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114358739894408) (lf 864780749256523806) (lf 114358739894408) (lf 114358739894408)) (node (lf 134702591025301) (lf 9371720695450234617886) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400518164) (lf 891797947497889800) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443547861) (lf 828743703887020052) (lf 16443547861) (lf 16443547861))) (node (node (lf 7896026205551489900690) (lf 1008923977362178134) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 98967589650476) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 747687708499165220) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 9002947946860493013028) (lf 3285391) (lf 3285391))) (node (node (lf 4362313753) (lf 7822239225953552613400) (lf 4362313753) (lf 4362313753)) (node (lf 97926681115943860034904130) (lf 100067638165556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 1071984265065775208) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 1071964470836396100) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 8707908152260916215888) (lf 1597573)) (node (lf 125906229502117) (lf 7822338305145354944536) (lf 125906229502117) (lf 125906229502117)) (node (lf 963880284776317062) (lf 8265060178308352278580) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 675614716802023432) (lf 7449927751) (lf 7449927751))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 7527091322972686172188) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 8855401031261475225664) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374702) (lf 76974404599820) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99516339626131) (lf 864790095440904244) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 7527091324072197799966) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 1098963530625744908) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310421687) (lf 828744803398647830) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3825410057) (lf 9371648634557661675544) (lf 3825410057) (lf 3825410057)) (node (lf 12953559221) (lf 8265060173910305767468) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 91265370996763) (lf 17114603743) (lf 17114603743)) (node (lf 3260687) (lf 8560118003799113007142) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 1071986462277091436) (lf 1409392645)) (node (lf 1035927981061849222) (lf 9371909843336049639448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 7527136373262611120182) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 828737104132898824) (lf 7584161865) (lf 7584161865))) (node (node (lf 95118293049483) (lf 819744752580083736) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691421747) (lf 8265042150715703230492) (lf 3691421747) (lf 3691421747)) (node (lf 1513271052884082760) (lf 123158993305676) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507192074449) (lf 9002749776382260445198) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7822230220957885309060) (lf 918844288233209928) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076626847213796245654) (lf 7822338308443889827870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210304249880) (lf 85221681659918) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16376496348) (lf 828752497295687716) (lf 16376496348) (lf 16376496348))) (node (node (lf 253979) (lf 7379472332187444281368) (lf 253979) (lf 253979)) (node (lf 8523341879) (lf 98967723868206) (lf 8523341879) (lf 8523341879)) (node (lf 15101313232) (lf 936856485035114564) (lf 15101313232) (lf 15101313232)) (node (lf 3326241) (lf 7305793459875714990136) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 6420241642551826022428) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 117659958689846) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 8707800026287440527368) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 900809546141335580) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 33538661720085) (lf 9371900838335818137628) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 9371909876321398472788) (lf 14430134419) (lf 14430134419)) (node (lf 1675403390463279188) (lf 7305649324896429572116) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 100615985504407) (lf 15033983072) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 9371909846634584522782) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 738675561106538518) (lf 1827027) (lf 1827027)) (node (lf 140203706269886) (lf 7674737337554715590692) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 34636696838159) (lf 9371729699350954491928) (lf 34636696838159) (lf 34636696838159)) (node (lf 8657575993) (lf 8855337970971087274030) (lf 8657575993) (lf 8657575993)) (node (lf 1892515) (lf 1071971070926241872) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 7674737355146901635140) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 12684992677) (lf 7895990175650529263644) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710789) (lf 112163071557696) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855504637150434525356) (lf 7674584201973245181964) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 963857187447529502) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 7527055295275178770462) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364932) (lf 1062934733338279944) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975260727) (lf 81372451110932) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1253401) (lf 1144037461594194016) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 100067101294636) (lf 1548467) (lf 1548467)) (node (lf 1843421) (lf 882795697320525860) (lf 1843421) (lf 1843421)) (node (lf 3449251) (lf 1062939679261392932) (lf 3449251) (lf 3449251))) (node (node (lf 1297071879068287000) (lf 9371765728147973521432) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 117111747322053) (lf 9371765743541136310324) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 1071986464089030764) (lf 15906709733) (lf 15906709733)) (node (lf 3522875) (lf 9076843027138708570180) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 8781587036667273412678) (lf 90117)) (node (lf 319523) (lf 8265006119719660945432) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 7896071253637961613364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 134150821511284) (lf 15906676933) (lf 15906676933))) (node (node (lf 7305658333200028598407) (lf 3195253) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460010125) (lf 7084360458003596869660) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 9371864829330008408128) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538450182190) (lf 9002749775282748817420) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1220629) (lf 1144003926154002462) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 9371729702649489375262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 698139315498287116) (lf 1761367) (lf 1761367)) (node (lf 13798732086115580952630) (lf 7231862349700968775702) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1677910025) (lf 6420169582758764707864) (lf 1677910025) (lf 1677910025)) (node (lf 1564827) (lf 7527136367765052981292) (lf 1564827) (lf 1564827)) (node (lf 1810637) (lf 1044925283906158628) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 9076843009546522525732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3391821) (lf 1071971069114302544) (lf 1204363)) (node (lf 8412526040113556504708) (lf 116558433779736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 131953475846196) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 8560027915313891016712) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 9371765730346996776988) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 112163608428616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 70926084202601) (lf 6051198666989325418510) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 99516071190661) (lf 1008906383028650038) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091735) (lf 9371765731446508404766) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 747682759824424974) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896633) (lf 7231871364596804927524) (lf 16577896633) (lf 16577896633))) (node (node (lf 101715094462613) (lf 7084261376612771282968) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548469) (lf 123156845821996) (lf 1548469) (lf 1548469)) (node (lf 1144037465621446814) (lf 1098969578946330662) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3277079) (lf 936839987864404006) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 3825524745) (lf 6420178592157042720796) (lf 3825524745) (lf 3825524745)) (node (lf 57730333810761) (lf 8855301946572114755638) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241481) (lf 7674728314962298044424) (lf 15638241481) (lf 15638241481))) (node (node (lf 13758603405) (lf 10939990040) (lf 13758603405) (lf 13758603405)) (node (lf 16308953267) (lf 7896125283639350624284) (lf 16308953267) (lf 16308953267)) (node (lf 16174948557) (lf 8855446073854818779212) (lf 16174948557) (lf 16174948557)) (node (lf 16175145169) (lf 8707800029585975410702) (lf 16175145169) (lf 16175145169))) (node (node (lf 30238650327059) (lf 963880284506996808) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655861) (lf 116558836432926) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 882790749048438804) (lf 778323) (lf 778323)) (node (lf 2089087) (lf 9076626836764408348708) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 8855211858086892765208) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 100067235512366) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 1098986071620747332) (lf 942183) (lf 942183)) (node (lf 3424553) (lf 7674737348549831868472) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 7822194192156302082076) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 8265105215404137693238) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057873101) (lf 1044909888931430408) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 783713206178758790) (lf 963856087935901724) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 9372026939125384740892) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972254741) (lf 698136016694919176) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662549) (lf 8781388850795878055956) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615985488019) (lf 963886874261880867) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 95669054717996) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 85222218203158) (lf 1663131) (lf 1663131)) (node (lf 70926084087873) (lf 9002902910864219226148) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 8191210140077751713934) (lf 8264952076524132401176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 139649654702126) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 130849266401307) (lf 1990819) (lf 1990819)) (node (lf 3506485) (lf 936856480538820676) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 9076843028238220197958) (lf 286739)) (node (lf 1368227) (lf 109961363914776) (lf 1368227) (lf 1368227)) (node (lf 12027664485213765386246) (lf 7527172400960118521908) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 6051198663690790535176) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004103) (lf 3252619) (lf 13490004103) (lf 13490004103)) (node (lf 61026049810471) (lf 7822230220953321111580) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 131954281152576) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058031) (lf 882782498684698636) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 13087637548) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 98966650126366) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 738667312957390860) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880247) (lf 8560027923010472411158) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945346057) (lf 7379400274593406222360) (lf 48929945346057) (lf 48929945346057)) (node (lf 855787295240175770) (lf 8265006130714777223212) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338135) (lf 1071946879522947108) (lf 6510338135) (lf 6510338135)) (node (lf 3195149) (lf 9076861023945032040484) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3539277) (lf 1108015258624950360) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 139648178307096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 9371900851529957670964) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 7674593206973476683784) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3342721) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581231) (lf 7822284264148849655836) (lf 1581231) (lf 1581231)) (node (lf 8707854109071898083468) (lf 131954818023496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 70926084153425) (lf 7231862345302922264590) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 117108525670533) (lf 954870336271843392) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 7896071241543333707806) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348761) (lf 936833944174329870) (lf 53332287348761) (lf 53332287348761)) (node (lf 135256306679992) (lf 8560036937906308562980) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 84122707067016) (lf 7822131139562495524888) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564735) (lf 8855392013067104190508) (lf 1564735) (lf 1564735)) (node (lf 8657838169) (lf 101165472350264) (lf 8657838169) (lf 8657838169)) (node (lf 3440925) (lf 1062940778773020710) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3227993) (lf 10000375941) (lf 10000375941)) (node (lf 7046897701) (lf 7526983236581629083676) (lf 7046897701) (lf 7046897701)) (node (lf 114912455614661) (lf 7896107283534492270646) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 7674737322161552801800) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552966797) (lf 1008913529116033048) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579221) (lf 116558702215196) (lf 31339638579221) (lf 31339638579221)) (node (lf 16175079633) (lf 123159664394326) (lf 16175079633) (lf 16175079633)) (node (lf 16577896691) (lf 1062927585975828494) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546404981246148614) (lf 13691805772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 139648580960286) (lf 3825655833) (lf 3825655833)) (node (lf 679963) (lf 1044920335634071572) (lf 679963) (lf 679963)) (node (lf 115457138711704186634616894) (lf 882795692824231972) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121506572181645) (lf 7084333434206809341976) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325175) (lf 7527136368864564609070) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 1044943975603830854) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 101163660410936) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764917767) (lf 3228009) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856059404) (lf 9371720694350722990108) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772262603) (lf 7527172407557188288576) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 6051171644292049518604) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155209) (lf 1080953531236483100) (lf 1155209) (lf 1155209)) (node (lf 103916265447589) (lf 7895981169550786134046) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 747682759421771784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007221) (lf 747678907909849108) (lf 2007221) (lf 2007221))) (node (node (lf 118209782210711) (lf 1080980471888609364) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 7084360466799689891884) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 1098963531296833558) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 8560226089090658467876) (lf 3195139) (lf 3195139))) (node (node (lf 4362330137) (lf 7379517368183718068248) (lf 4362330137) (lf 4362330137)) (node (lf 1728707) (lf 9371909855430677545006) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 8590655515) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 936856483223175236) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1071971067906162768) (lf 1138821)) (node (lf 3557138469) (lf 8855337958876459368472) (lf 3557138469) (lf 3557138469)) (node (lf 127008023060679) (lf 9371846808334429126708) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 666607517547266056) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370117) (lf 3449251) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142328842320922066958) (lf 9371756723147742019612) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 112713566560397) (lf 8855392024062220468288) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788374758) (lf 8781587004781436207116) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 86321931657363) (lf 11678277678) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855654) (lf 8855247890182446678046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 936833944040112140) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 9076536757075279380502) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893717) (lf 7895909108658213191704) (lf 5972893717) (lf 5972893717)) (node (lf 4094074925) (lf 8265042159511796252716) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 882796796832153638) (lf 6376054815) (lf 6376054815)) (node (lf 3162383) (lf 7231952430489609371686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 8781713156148537688168) (lf 1409359877)) (node (lf 819750800901554310) (lf 9371900836136794882072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 9371954894725486215220) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 747672313524437000) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797121271134789636) (lf 734173610880778264) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1974465) (lf 9371810766343270563868) (lf 1974465) (lf 1974465)) (node (lf 62128917192781) (lf 8855446071655795523656) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577380161132188991568) (lf 8560027918612425900046) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 7822230220957885309074) (lf 1008913531800387648) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7010591510958326464662) (lf 109961766567966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565960) (lf 1071941932995690510) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16376463544) (lf 7231952429390097743908) (lf 16376463544) (lf 16376463544))) (node (node (lf 101165338624136) (lf 9371657641756916432920) (lf 101165338624136) (lf 101165338624136)) (node (lf 8523358271) (lf 9371954890327439704108) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095056) (lf 1107986673805738040) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178785) (lf 9076861025044543668262) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 3154485291) (lf 8264852999531353325596) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 8265060179407863906358) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 891787501600555016) (lf 16040943819) (lf 16040943819))) (node (node (lf 1215988393071165446) (lf 810737553593761820) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 31339638464533) (lf 139648446742556) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 139653010145376) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 6125057704176870785044) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834835) (lf 14228676692) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543129) (lf 9371900839435329765406) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 1071938083429924884) (lf 1810643) (lf 1810643)) (node (lf 140204243271902) (lf 9002893903664964468772) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 990895282651873420) (lf 7822203197156533583896) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9371810785588483047582) (lf 9371810776238875213870) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925351) (lf 108862054072390) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 1062950675720011832) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208302727) (lf 3162479) (lf 11208302727) (lf 11208302727)) (node (lf 11611234445) (lf 7527055294175667142684) (lf 11611234445) (lf 11611234445)) (node (lf 44535388921925) (lf 8265042170506912530496) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 6789140486433576091660) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 878307491057238046) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 6715398556030482104350) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 936833943771676680) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 936830092259754004) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026202252887867526) (lf 1144031961552699427) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417835) (lf 8264952087519248678956) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 747687706351681572) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 9076734923155465437220) (lf 3318163) (lf 3318163))) (node (node (lf 6509797401) (lf 7896026202248525037592) (lf 6509797401) (lf 6509797401)) (node (lf 97926090784102505085681668) (lf 7822239241346715402292) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1099005862830047336) (lf 7852564549) (lf 7852564549)) (node (lf 3440955) (lf 1098986069003272260) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 8781695128555888640080) (lf 1138823)) (node (lf 810742502000967812) (lf 7896125281440327368728) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035937878814244998) (lf 8855355988668131672116) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 6125057697579801018376) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 11745452175) (lf 100066027552796) (lf 11745452175) (lf 11745452175)) (node (lf 130306155323533) (lf 9371909865326282195008) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144046262788341934) (lf 8781713105571002810380) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117108525670547) (lf 12080930868) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 7822239229252087496734) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 1107970729880502284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310323383) (lf 936831194455736342) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5972893705) (lf 6346391613663047041048) (lf 5972893705) (lf 5972893705)) (node (lf 12953559197) (lf 8855355984270085161004) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 91269867700262) (lf 15101321375) (lf 15101321375)) (node (lf 3326223) (lf 8781478932684030279718) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 9076897092324469669996) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 8855446045267516456984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 105565330604086) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 8560117987306438590472) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093899) (lf 864780748853870616) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405043) (lf 8855337961075482624028) (lf 12282405043) (lf 12282405043)) (node (lf 1513271053890756680) (lf 131955086458956) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175194345) (lf 9076536752677232869390) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237015) (lf 13422362659) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 7896125284738862252062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 698140415546802196) (lf 761939) (lf 761939)) (node (lf 16376496316) (lf 8560118002699601379364) (lf 16376496316) (lf 16376496316))) (node (node (lf 1286299) (lf 7527046284777389129752) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 8264952088618760306734) (lf 4228243487) (lf 4228243487)) (node (lf 15101296848) (lf 107762542116932) (lf 15101296848) (lf 15101296848)) (node (lf 3326245) (lf 7674728341350577111096) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 6715389547731715719196) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 123157516910646) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 936823497874341896) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480971) (lf 900827138327379996) (lf 10671480971) (lf 10671480971)) (node (lf 64324987297813) (lf 8265105201110486532124) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 8855446078252865290324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1675403390463279156) (lf 7674584206371291693076) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118208171548823) (lf 16107462768) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 9371954882630858309662) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 747682760361295894) (lf 1827019) (lf 1827019)) (node (lf 1148553160883421374) (lf 891802892078989348) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 855771350710796430) (lf 7084360455804573614104) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705601592) (lf 112161863598126) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 114357799878683) (lf 1990891) (lf 1990891)) (node (lf 3375413) (lf 891820484265033796) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 11611185293) (lf 8264925057125391384604) (lf 11611185293) (lf 11611185293)) (node (lf 59928551710733) (lf 7822338327135587500096) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 738667310608580620) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 963877533244899358) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 95668115193886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990909030104334484) (lf 1071941932593037320) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975031351) (lf 9076861015148939018260) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1677910037) (lf 1144046257687216240) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 7896026213243641315372) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 891802896575283236) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 1071946878650351652) (lf 3482023) (lf 3482023))) (node (node (lf 1297089471254331416) (lf 7527136356769936703512) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 117111747289221) (lf 7379562419573154644020) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1099008061853302892) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 9076861041537218084932) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 936857582734803014) (lf 155653)) (node (lf 352291) (lf 8855301930079440338968) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 8265006135112823734324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 630578720528236552) (lf 15906676901) (lf 15906676901))) (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 7379508363183486566428) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 116561118134336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735787) (lf 9076536751577721241612) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004497941) (lf 900827139401121836) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 6715425577628246376478) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 698140415009931276) (lf 52232775720983) (lf 52232775720983)) (node (lf 113039213249465437307715638) (lf 7305649325995941199894) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 3825410071) (lf 6641530511643681980440) (lf 3825410071) (lf 3825410071)) (node (lf 1466539) (lf 105564659515436) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 1062939682415673380) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 1044925282094219300) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3440973) (lf 1098992666878574672) (lf 1335435)) (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 139650057355316) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 8707601867903835865096) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 7379562406379015110684) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 8855355999663247949896) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913489) (lf 6051207674188580175886) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235077) (lf 12886237248) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505339063) (lf 7527136360068471586846) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106603593) (lf 828747553117241358) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577798329) (lf 7305658340891777351716) (lf 16577798329) (lf 16577798329))) (node (node (lf 101715094462601) (lf 7379409281792660979736) (lf 101715094462601) (lf 101715094462601)) (node (lf 12684992669) (lf 139649520484396) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 882806692436803640) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 8707800042780114944038) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 7046897703) (lf 6641539521041959993372) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852041) (lf 9371810780636921724982) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175145161) (lf 882780299661443080) (lf 16175145161) (lf 16175145161))) (node (node (lf 13758734477) (lf 13087473688) (lf 13758734477) (lf 13758734477)) (node (lf 8929043885775664726162) (lf 8265060165114212745244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353737) (lf 123159530176596) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 936826796409225230) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 47832447049751) (lf 1008916278633300040) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 117658348077086) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 936833944576983060) (lf 778315) (lf 778315)) (node (lf 70927023792239) (lf 828752499980042276) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1946329101) (lf 9371720692151699734552) (lf 1946329101) (lf 1946329101)) (node (lf 17114341567) (lf 7822239238048180518958) (lf 17114341567) (lf 17114341567)) (node (lf 942187) (lf 1107993270875504708) (lf 942187) (lf 942187)) (node (lf 3375405) (lf 891813889879621688) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 2617368583) (lf 2617368583)) (node (lf 11068316684945203691532) (lf 7895981168451274506268) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249747592) (lf 9371909859828724056118) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726093) (lf 8781713103371979554824) (lf 15906726093) (lf 15906726093))) (node (node (lf 1171597) (lf 963859940924637212) (lf 1171597) (lf 1171597)) (node (lf 101716973740197) (lf 7084324430306089467934) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 698139315229851656) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662517) (lf 9076536755975767752724) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171532435) (lf 963886881576763476) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 7822203208151649861676) (lf 12416622745) (lf 12416622745)) (node (lf 999920077649821850) (lf 1044920335768289302) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 1729453183866896480) (lf 9076689887159191650340) (lf 1729453183866896480) (lf 1729453183866896480))) (node (node (lf 2080612377) (lf 8855247886883911794712) (lf 2080612377) (lf 2080612377)) (node (lf 1614019) (lf 7896161322331974303790) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 130852286480472) (lf 1597603) (lf 1597603)) (node (lf 3522869) (lf 8560226106682844512324) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 9076861042636729712710) (lf 548883)) (node (lf 1400995) (lf 7822320290746845429784) (lf 1400995) (lf 1400995)) (node (lf 12027736542807803314182) (lf 7822320306140008218676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 6124985639985762959368) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 3277175) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 7896017197248293535772) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 139650862661696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735727) (lf 8707745985290935238668) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980732527781374738436) (lf 963864884028997667) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424633258023) (lf 7822230222052832739358) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 747682759690207244) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 8707601875600417259542) (lf 17114783975) (lf 17114783975))) (node (node (lf 48932092846103) (lf 7526974227183351070744) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575925) (lf 8855301941074556616748) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 1107975678689460260) (lf 8523620447) (lf 8523620447)) (node (lf 3244301) (lf 1062939680603734052) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 129750962896984) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 7896161310237346398232) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 8265105214304626065460) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 747672310840082440) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997285959254020) (lf 734172511369134104) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1974447) (lf 7896071240443822080028) (lf 1974447) (lf 1974447)) (node (lf 1712209) (lf 139651399532616) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323242088) (lf 7305649321597894688782) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 117110136348821) (lf 963875884313002048) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418967) (lf 8265006123018195828766) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287332425) (lf 85221681332238) (lf 53332287332425) (lf 53332287332425)) (node (lf 16510779576) (lf 8707610890496253411364) (lf 16510779576) (lf 16510779576))) (node (node (lf 101165338640532) (lf 7895918115857467949080) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592311) (lf 8265105209906579554348) (lf 4362592311) (lf 4362592311)) (node (lf 8657838161) (lf 1044936279022436408) (lf 8657838161) (lf 8657838161)) (node (lf 3473693) (lf 91268055760934) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3277145) (lf 11074117765) (lf 11074117765)) (node (lf 7046733833) (lf 86871887822876) (lf 7046733833) (lf 7046733833)) (node (lf 128106595147973) (lf 8265042165009354391606) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 891787498916200456) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980775231620) (lf 734173611149213724) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 29140480991253) (lf 117658213859356) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080987069898653896) (lf 131955757547606) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16443662547) (lf 6051207677487115059220) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546408279848181766) (lf 954875284275494988) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362543157) (lf 7896161313535881281566) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 1062934734143586324) (lf 1007691) (lf 1007691)) (node (lf 115457138711704186097745982) (lf 8560172045895129923620) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 846763051944411276) (lf 7379481339386699038744) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 105564793733166) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1062958374113345606) (lf 1990885) (lf 1990885)) (node (lf 3506477) (lf 1044936277210497080) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238057828838834188) (lf 6715398554930970476572) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 109964048269376) (lf 13758980235) (lf 13758980235)) (node (lf 16175177933) (lf 6051198665889813790732) (lf 16175177933) (lf 16175177933))) (node (node (lf 1712269) (lf 1144003926019784732) (lf 1712269) (lf 1712269)) (node (lf 101716973625493) (lf 8264916051025648255006) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974708232082422267924) (lf 828747552714588168) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443547829) (lf 8781397857995132813332) (lf 16443547829) (lf 16443547829))) (node (node (lf 6715326495144419672198) (lf 1144030866671910996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499755) (lf 7379508371979579588652) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 1107970730551590934) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 8707800041680603316260) (lf 3219847) (lf 3219847))) (node (node (lf 6509813785) (lf 7527091320773662916632) (lf 6509813785) (lf 6509813785)) (node (lf 1613893) (lf 9371954891426951331886) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 8590942296) (lf 7852597349) (lf 7852597349)) (node (lf 3506487) (lf 1044942872669519940) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1107999865461997648) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 9371846792941266337816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 112162266251316) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 9002677715489687502856) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490135177) (lf 3187075) (lf 13490135177) (lf 13490135177)) (node (lf 11142328850567594852366) (lf 7084369465202851627036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871693) (lf 9371900858127027437632) (lf 130305886871693) (lf 130305886871693)) (node (lf 9372026984762366017710) (lf 9076734909961325903884) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516071190675) (lf 13087653934) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 9371756724247253647390) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1044920335097200652) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 738672810851074070) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945329673) (lf 8264843990133075312664) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 8855337969871575646252) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 891803996086911014) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 7674674288259443916838) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 9076861061328427384936) (lf 2483101701)) (node (lf 1035927981531652258) (lf 8265105198911463276568) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259986953) (lf 9372026952319524274228) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 7231952413996934955016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537246859) (lf 878288798956634136) (lf 10537246859) (lf 10537246859)) (node (lf 131954281660588) (lf 109961632350236) (lf 131954281660588) (lf 131954281660588)) (node (lf 62128917192777) (lf 9371954905720602493000) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 8707601871202370748430) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822230218758660702340) (lf 1080969474624847936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 7896107270340352737310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 1098963530759962638) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040507) (lf 7305739405685070168100) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 6715389545532692463640) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 9372026947921477763116) (lf 4228309039) (lf 4228309039)) (node (lf 15101313244) (lf 101165472677944) (lf 15101313244) (lf 15101313244)) (node (lf 3244321) (lf 1062940780115361830) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 8855148809891132719132) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 9371864823832450269238) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 936823495189987336) (lf 16040943787) (lf 16040943787))) (node (node (lf 1215997189164187654) (lf 864780749122306076) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 64325255864357) (lf 8265096193911231774748) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 139654083887216) (lf 14295916691) (lf 14295916691)) (node (lf 1108019665060905138) (lf 6789140490831622602772) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118207768879251) (lf 14362894422) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 8265105202209998159902) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1098963531162615828) (lf 1810635) (lf 1810635)) (node (lf 140204243271870) (lf 9076680879959936892964) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1302559) (lf 7895990173451506008088) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 109962840309806) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1044949473161969744) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 1071957874974769208) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355786375) (lf 3244399) (lf 13355786375) (lf 13355786375)) (node (lf 15906218155) (lf 95667980976156) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162635) (lf 8855337980866691924032) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676909) (lf 7231862344203410636812) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 10940039198) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 7084333437505344225310) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 85221278679048) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 936830094944108564) (lf 16443416757) (lf 16443416757))) (node (node (lf 7896026205551489900678) (lf 1080987066810892384) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 94905178124558540946620442) (lf 7084369473998944649260) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 828752501791981604) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 936838891037130788) (lf 3326211) (lf 3326211))) (node (node (lf 6510092317) (lf 8264961083723387158552) (lf 6510092317) (lf 6510092317)) (node (lf 97926681079912863791333380) (lf 8264961099116549947444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1108013062084804712) (lf 7852564517) (lf 7852564517)) (node (lf 3473723) (lf 1107993268392230980) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 8781713142954398154832) (lf 1204359)) (node (lf 1026919682631049378) (lf 8265060162915189489688) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466154191170060422) (lf 116560312827956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 6789140484234552836104) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 12819226791) (lf 7822239228152575868956) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629957) (lf 8855446067257749012544) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 9076861010750892507148) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86321931657349) (lf 963877534721294388) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957911) (lf 7896026205547059920926) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 698139315632504846) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310192311) (lf 82471962738710) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5973155865) (lf 6420178589958019465240) (lf 5973155865) (lf 5973155865)) (node (lf 1581245) (lf 9371864818334892130348) (lf 1581245) (lf 1581245)) (node (lf 17114587351) (lf 1044926383417786406) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 828753599491670054) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 1099008060041363564) (lf 4630618117)) (node (lf 3825524773) (lf 9371954879332323426328) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745221) (lf 7822284278442500816950) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145191) (lf 9002839845076273135624) (lf 16175145191) (lf 16175145191))) (node (node (lf 10537246853) (lf 878307490654584856) (lf 10537246853) (lf 10537246853)) (node (lf 12148170899) (lf 9371846795140289593372) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078755400) (lf 139651667968076) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057856721) (lf 8707691943194918322190) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 30238650343447) (lf 13423108168) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 8265060166213724373022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 738675560972320788) (lf 761931) (lf 761931)) (node (lf 16376365244) (lf 8707691955289546227748) (lf 16376365244) (lf 16376365244))) (node (node (lf 1302683) (lf 94568200896536) (lf 1302683) (lf 1302683)) (node (lf 8523341871) (lf 9371756733043346669614) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 1044942876092203076) (lf 843877) (lf 843877)) (node (lf 3227943) (lf 882806687940509752) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 7084324429206577840156) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 131953610063926) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 1044909887320686600) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222795) (lf 10940022812) (lf 11745222795) (lf 11745222795)) (node (lf 93089501971846011145191444) (lf 8855401011470265925660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 9371954912317672259668) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 738671708655091732) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615582834823) (lf 16107724912) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 9372026940224896368670) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 828747553654112278) (lf 1826971) (lf 1826971)) (node (lf 70927023743073) (lf 8560181053094384680996) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 999886538786652302) (lf 7379508360984463310872) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575609) (lf 8265060175009817395246) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 114359612211280) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 8560181070686570725444) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 15906218149) (lf 8855220867485170778140) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162629) (lf 7896125303430559924288) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574767) (lf 8560027917512914272268) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 1008895937332641822) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 7822203200455068467230) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 1098963530357309448) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086116386390102) (lf 1071938083765469204) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 13745439023113) (lf 1144046259834699888) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 8264961094718503436332) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 936838892849070116) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 90168544133156) (lf 3514795) (lf 3514795))) (node (node (lf 1297089473536049176) (lf 105563317338136) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8412670172896167502018) (lf 7527136372163099492404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 1108015261108060268) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 1062957272789778500) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548871) (lf 3547567) (lf 1044943972181147718) (lf 548871)) (node (lf 417827) (lf 9371810764144247308312) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 8855301945472603127860) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 8707502788712033533960) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205143286557491204) (lf 3309941) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709974640019669132) (lf 7527082315773431414812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 117660629778496) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192090799) (lf 7231952416195958210572) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190542357) (lf 918841537910636588) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 7084360459103108497438) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 738667307118845964) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783987) (lf 7674584207470803320854) (lf 17114783987) (lf 17114783987))) (node (node (lf 5972893719) (lf 6715317487938654404632) (lf 5972893719) (lf 5972893719)) (node (lf 1466523) (lf 7822284272944942678060) (lf 1466523) (lf 1466523)) (node (lf 1810589) (lf 1071946878649925659) (lf 1810589) (lf 1810589)) (node (lf 3326217) (lf 8781713118765142343716) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3457357) (lf 1108013059601662040) (lf 1597579)) (node (lf 3691372583) (lf 123155503644696) (lf 3691372583) (lf 3691372583)) (node (lf 57729259987013) (lf 8265096207105371308084) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 738665114269679624) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 7527136358968959959068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 117661166649416) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 70926084202577) (lf 6125057700878335901710) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117110136316053) (lf 13087801408) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 105563719991326) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 882790748645785614) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443580601) (lf 7674593222366639472676) (lf 16443580601) (lf 16443580601))) (node (node (lf 101715094446217) (lf 7526983234382605828120) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548461) (lf 7896161321232462676012) (lf 1548461) (lf 1548461)) (node (lf 70925010280529) (lf 891813891691561016) (lf 70925010280529) (lf 70925010280529)) (node (lf 3375389) (lf 936839990548758566) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3178841) (lf 11074084997) (lf 11074084997)) (node (lf 7046750217) (lf 6715326497336932417564) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874249) (lf 7527172402059630149686) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 8560172030501967134728) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293049477) (lf 1008895936929988632) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 8855355975473992138780) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 131955623329876) (lf 15101206729) (lf 15101206729)) (node (lf 1990771) (lf 1062927584633487374) (lf 1990771) (lf 1990771))) (node (node (lf 84022336846697872777953286) (lf 1080973874818842696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543159) (lf 123155906297886) (lf 4362543159) (lf 4362543159)) (node (lf 778267) (lf 936830094608564244) (lf 778267) (lf 778267)) (node (lf 115457138711704186634747998) (lf 7305793448880598712356) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 85837127663780156267462668) (lf 6641611576436974796824) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 936857584546742342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 936849883469054008) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059428) (lf 8264916049926136627228) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044949476249731208) (lf 9371954895824997842998) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726061) (lf 9076861008551869251592) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171593) (lf 1008895937198424092) (lf 1171593) (lf 1171593)) (node (lf 99517816152213) (lf 94568603549726) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 698140414741495816) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007269) (lf 738671711339446292) (lf 2007269) (lf 2007269))) (node (node (lf 100615985488007) (lf 1008922875703066708) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526425) (lf 8264925065921484406828) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 1062934734277804054) (lf 1810525) (lf 1810525)) (node (lf 1729453183866896448) (lf 891802894763343908) (lf 1729453183866896448) (lf 1729453183866896448))) (node (node (lf 4362330141) (lf 9371756720948718764056) (lf 4362330141) (lf 4362330141)) (node (lf 1630403) (lf 9371900848231422787630) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 134150821412952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 8707800059272789360708) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 1044949469739286608) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 7896107267041817853976) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 8265042163909842763828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 6789068426640514777096) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268778629) (lf 3309943) (lf 10268778629) (lf 10268778629)) (node (lf 11142112669538808283150) (lf 8264952078723155656732) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306155323595) (lf 7896161332227578953792) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773485231) (lf 891789697939456012) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840614172431630340) (lf 963877534184423468) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 7896017198347805163550) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 828747552983023628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 8781388851895389683734) (lf 17114783959) (lf 17114783959))) (node (node (lf 1677893641) (lf 85772107743256) (lf 1677893641) (lf 1677893641)) (node (lf 4362575917) (lf 9371810775139363586092) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 90170356400164) (lf 6510338079) (lf 6510338079)) (node (lf 3260685) (lf 9076870031144286797860) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3244369) (lf 130850474541144) (lf 1089541)) (node (lf 127005875364007) (lf 8265096191712208519192) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 8855401024664405458996) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 8560036922513145774088) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797112474035109892) (lf 702645109250031640) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1581229) (lf 8265006121918684200988) (lf 1581229) (lf 1581229)) (node (lf 53331750395977) (lf 8265096218100487585864) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 7674584203072756809742) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6641530511650192507012) (lf 963877535526600768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322647) (lf 8855301933377975222302) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332377) (lf 1044920335231418382) (lf 53332287332377) (lf 53332287332377)) (node (lf 135256306679992) (lf 9076545771971115532324) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 828746454143238280) (lf 8264852997332330070040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 9371909854331165917228) (lf 4362592303) (lf 4362592303)) (node (lf 106390194929471084095537232) (lf 1062950677531951160) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3490077) (lf 8707908129171172032550) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3293529) (lf 13221601413) (lf 13221601413)) (node (lf 7046897673) (lf 7822131141761518780444) (lf 7046897673) (lf 7046897673)) (node (lf 110514274869385) (lf 8855337975369133785142) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 8560181037701221892104) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 878288799225069596) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 123155772080156) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 139652339056726) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 6789077440436839301140) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546408279781031942) (lf 1008918477656555596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737953542169) (lf 8265096195010743402526) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608356753915930) (lf 1071938082556829716) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 8707745998485074772004) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 990878240020267148) (lf 7527055291976643887128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325167) (lf 7896071250339426730030) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 1071965573368102982) (lf 1876163) (lf 1876163)) (node (lf 3522861) (lf 8781713129760258621496) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856010252) (lf 7084333436405832597532) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1053954476615417994) (lf 7822320312737077985344) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175177901) (lf 6051207673089068548108) (lf 16175177901) (lf 16175177901))) (node (node (lf 1712265) (lf 783715955963707422) (lf 1712265) (lf 1712265)) (node (lf 134702591025317) (lf 8855211861385427648542) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726246480931749908) (lf 882790748243132424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443416757) (lf 828743701202665492) (lf 16443416757) (lf 16443416757))) (node (node (lf 7895918115861830975622) (lf 1008923975214694486) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 7527082324569524437036) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 85222218530838) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 8781587017975575740452) (lf 3260675) (lf 3260675))) (node (node (lf 6510092319) (lf 100065759117336) (lf 6510092319) (lf 6510092319)) (node (lf 46734412161093) (lf 9372026949020989390894) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1062977065811017832) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 1062957271447437380) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 114357799944272) (lf 1335429)) (node (lf 99517413499013) (lf 112160387203096) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575462789314) (lf 7822338320538517733428) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986864231) (lf 6789077433839769534472) (lf 7986864231) (lf 7986864231))) (node (node (lf 900803497552822404) (lf 3219847) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142328850567594819598) (lf 7379517370382741323804) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323589) (lf 8265105220901695832128) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317913796782) (lf 936825696897597452) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108257235091) (lf 1008901984982138926) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 7084369466302363254814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 1062934733606715404) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 8781397859094644441110) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846101) (lf 8855139800492854706200) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094009373) (lf 9371846803936382615596) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 936839992360697894) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 828753596807315494) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 9076870070726705397868) (lf 4630585349)) (node (lf 1035923583015338118) (lf 8855401009271242670104) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 7379562420672666271798) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 7674674271766769500168) (lf 1908841) (lf 1908841))) (node (node (lf 13758472331) (lf 810737553325326360) (lf 13758472331) (lf 13758472331)) (node (lf 1466419) (lf 7896107269240841109532) (lf 1466419) (lf 1466419)) (node (lf 1513262256791060552) (lf 117661435084876) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16175194349) (lf 8781388847497343172622) (lf 16175194349) (lf 16175194349))) (node (node (lf 7822230220957683957892) (lf 1144019869408149568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 112160789856286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438467608) (lf 1107970730014720014) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007731) (lf 7674674287159932289060) (lf 1007731) (lf 1007731))) (node (node (lf 237595) (lf 7084324427007554584600) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 7379508373079091216430) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 891820488761327684) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277089) (lf 1071947979370119206) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 9371657643955939688476) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 116560447045686) (lf 128107132035269) (lf 128107132035269)) (node (lf 1071986469458493610) (lf 8560226073697495678984) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1215997190170861574) (lf 878307490923020316) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 64325255864341) (lf 8855392004271011168284) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 8855401042256591503444) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 7231862348601457147924) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301511) (lf 15033720928) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 8855401012569777553438) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 1107970730417373204) (lf 1810587) (lf 1810587)) (node (lf 140204243140798) (lf 882795695508586532) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2080563215) (lf 8264925054926368129048) (lf 2080563215) (lf 2080563215)) (node (lf 8657575999) (lf 8265042160611307880494) (lf 8657575999) (lf 8657575999)) (node (lf 1892547) (lf 1062963871671484496) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 1098979472739041336) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125901) (lf 7822203199355556839452) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 9371846814931498893376) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 7305649320498383061004) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 7379481342685233922078) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1044920334828765192) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1071938082557329428) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 1080987068958376032) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 7527091331768779194412) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 828752499644497956) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 1044925280483475492) (lf 3350935) (lf 3350935))) (node (node (lf 6510092313) (lf 8855256894083166552088) (lf 6510092313) (lf 6510092313)) (node (lf 97926681115941660810297348) (lf 8855256909476329340980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 127553751744616) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 107760730177604) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 9076861048134287851600) (lf 1335431)) (node (lf 1026915284114751620) (lf 8855355973274968883224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575395639430) (lf 117659824472116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 7674584199774221926408) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 11745419407) (lf 7896026204447548293148) (lf 11745419407) (lf 11745419407)) (node (lf 130305886822541) (lf 9371954901322555981888) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 1062926486464200716) (lf 1974385) (lf 1974385))) (node (node (lf 99516339658901) (lf 1008905283517022260) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669491) (lf 8264961087021922041886) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 698140415144149006) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372058511608756486326) (lf 9076861016248450646038) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 48932092846089) (lf 6641539518842936737816) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 116559775957036) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 1062940781927301158) (lf 14967038111) (lf 14967038111)) (node (lf 3277077) (lf 882796792335859750) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 1108015259296120940) (lf 4630683653)) (node (lf 2617548809) (lf 9372026936926361485336) (lf 2617548809) (lf 2617548809)) (node (lf 48933166948361) (lf 7896071254737473241142) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 828737106817253384) (lf 15638257865) (lf 15638257865))) (node (node (lf 13758472325) (lf 900809545872900120) (lf 13758472325) (lf 13758472325)) (node (lf 16308936883) (lf 112160655638556) (lf 16308936883) (lf 16308936883)) (node (lf 14027432137) (lf 8265096220299510841420) (lf 14027432137) (lf 14027432137)) (node (lf 16175177961) (lf 828740405352136718) (lf 16175177961) (lf 16175177961))) (node (node (lf 47830836387863) (lf 13423370312) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 8855355976573503766558) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 738671711003901972) (lf 1007709) (lf 1007709)) (node (lf 15839494332) (lf 8781478931584518651940) (lf 15839494332) (lf 15839494332))) (node (node (lf 1269907) (lf 7895981166252251250712) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 7084369475098456277038) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 1062957274601717828) (lf 876645) (lf 876645)) (node (lf 3260711) (lf 9076680890955053170744) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 7379472334386467536924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249747652) (lf 139650191573046) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429720636300764741676) (lf 74775381344264) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671480967) (lf 13087506460) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337380) (lf 9371909845535072895004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 9372026971011221946454) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007283) (lf 8560027921910960783380) (lf 2007283) (lf 2007283))) (node (node (lf 118207768879239) (lf 17046986878) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639129) (lf 7084333445201925619756) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 882790749182656534) (lf 1728715) (lf 1728715)) (node (lf 70927023743041) (lf 8707755005684329529380) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 999903581552459926) (lf 7527082313574408159256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624304824) (lf 117659421818926) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 127553751547992) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 9076689904751377694788) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (node (lf 12684992653) (lf 9371729701549977747484) (lf 12684992653) (lf 12684992653)) (node (lf 44535388872717) (lf 8265060184905422045248) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584177088541573222) (lf 8707601870102859120652) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14161207443) (lf 1008913529518686238) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 8264925058224903012382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 1107970729612066824) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798732086116386258998) (lf 6125057705276382412822) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 31337759301653) (lf 5829873772398985314328) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 9371765739143089799212) (lf 1564851) (lf 1564851)) (node (lf 1810645) (lf 90170356072484) (lf 1810645) (lf 1810645)) (node (lf 3547567) (lf 8707908128071660404772) (lf 3547567) (lf 3547567))) (node (node (lf 1297089473536032792) (lf 7822284261949826400280) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 7822338331541218279556) (lf 105565196386356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 1108016360619688046) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 936857580050448454) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p28684 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9c3928f3704863c9c105823922eb1c5c20f51719016225c3c1819b010d0fd60c5805d1afa0f8401b80870f061e0444b889510161e8487383f507ee052c7b8848309ba138c0798e791db6012c178802d026e027c0e4838aa2c300dc87387038e06021a892cf6d1eb20f8c36d860d0c4e18843118f271ede3dcc10182430c963cdc3938f691eea3dc428387450d92449236dc0611ed2103479b87250e4e45c47b98f711e4e186c8a785070d92205c40e889710ae220c44786d90db61c0426e84e109ca0b1c1878f491db63c1c0299160881b01841f18243033e3c9c1058237229a0a2414f8f6f1d5e186420688151032225444587810f2e021c00180d4a2e701841f18509081e205440d889510ee1e043d1916ea2e301841f1820b0c4e42dc11c8f07060a0ca47b991390a1a205440d889510ee1e043d18f69031645be0438005029545b601180cca2d7193433c5169865208e28b3c64d0d2d42b60d190aca2cb0c1411c51638e861d147b786b5212145860d19068a2bf09741c550ed9e92113420d4703a1da202a37fc1c9026d170e38185c30dfd457631283e70e2e1c8420e8f71089a3d248adc03721cd45660eb8eaea2af189c85b51559e4e189c8a9c20b0471454604c802ca29f0f8c30d8507081d453615090b0a2970a8411b427f87a216840ef427384fe09cc1c55149a106205a8a3c2f10269451642b87c0a2870cac7b950e787c217cc27083f68a3f0f9c22790e68a3b14742ac851ea2830204847513f89c60fda89ed139227a052a34dc3e50d3505261f1840f029244f6896881aa277062c2848a0ea273186c286840ea26f01c404b433b8c5e01d420e433986720dfc19d513580c6075c0a4513381a21ef4898c88b0f2d44be00a801102d9105e1f38416a25b21dc3d1430380f6106a17fc30306f20bfa895c5752253165c2d9508181024202893c15b0b3e146a892c5c70dfa219444b8888a24715440bac3cb0ead05c60ba801d02e1448638890b4a23f0824026821aa23b0d441a1834d13d1446e07b812ea23315d42d940bb804602ec82c47cb91021f2a88bc1cf01ee41623e7c8070f9d44561298294a227182c111511189e61592192c64d0d290c7e192831f071508ee1e483cd0475443e1e38332a21b03dc0b7510b852a413e39a904ea0d303dc09a45bb837a41a42b245b98b7615442dc47f9914e0dd440387f8a2130c54883c8a10fd7224c3f5510587ca181c202858109ee41020e9c1bb03a5440e2cd85b2a203134c36a50ff912e220a87ec20d04ae00b287dc01f0bcd43e630f90f787c6103287ac2a10d2d43ce1f1806d081d221643b8884a1e30aec1c550ef841618b42f350ed912e1e0a875d0df105943a644a8780906f224c41b50e78092100a872c3af07b5438e1f083f4a1c30f8c20450df912a205286eca4303da260a86dc1e9133943662ab856309453b3e0c7818303323b3a86bc3e10bde10e41fa46cd8d9a159286ac6f50e79434e07b8130a0a716841e887588e3b0f2482946f18b3a1c743ab46e38de21b8c2f341df837a077a868c3c50b321d5c314839d0af21cfc3268138891b16648654489891214f424650cf8ad214b42d750cd8afe1ba43a050cb878a1d62864c5830e7d04e639e873f0d9618042f341338266005409c50c78012001423f80aea18b0824023860905de08823b6c05307fd1dae007876d0ed5430e03f90c2a1331c1c3ab85590da9001e82288588003001c0009098a1870f9c28a862f083d43062fe83fca17f425c3c250bd841608da85bc20b216d42ee14f90b9841618cc11b50b7864e08e285ac3cb0ea942ce3138238a163082c3138236a15f0b0c1c5484d85760cd23b8c771109a14d2856c0f702e542ae1058232a1530f9410480550059429e26e8534a14b11343dd48878c0612742024873912a21ca3b9c773110d34ce6998564a147182c02a8400a143140c29a509f88a21eee31290948eef1ddc3dd509d8382029a84dc29d05320e2a84cc53520ee0fda84bc877109910661f38418a12b0f9c20d50938416424a847c3e7211d424e11c86270c66118a848c64d0d25423e319841aa11b18c411c412b81ee05b208dc12b023600b2092c117024a00b20e8c58103a1422e1f3841ea1130f9c319841ea0fb06ec83e5087841618cc11d5085901a1e36445878ca0f706ec83d486f901e1e7e43b879e8fcb222c437477f8efe1f92841c897101542063198238907f227441f484584ce216c3e3c8990f8d210e43088448ef31de4421507f908a21843f65073837641ca83ec58520f70e6c0e950798a6a41de40588971091032e2c280caa0e7161c83950759016225c43450738752074a43fc87f0d6141c62ea85db0d25226e2e485cb0d2521fe44d889d10f51dee3bd887ea0df0cf41c282a6a0db0834107838aa0d70e9c33b87408f5322643d4506981fe077a833c7ff0fbb22643ee506587d20fac2b25063899e143a830c07f0835417e15d905d84aa0e7c1c5505b8742047c820505983a6073c1d08134a0af0a541b98314a0ab049c0d95053837a05640ef469b8c0e100a34cc6990ba61a6a828c8a707b620163bf8804a09f1d34826c8a30faf22043eb47d1913a1f42825c0f7005941260de81e0a08f134427e5045913a226a821c89b113a1ff2065c1bb01960e940e9477d8efa1eba0e8c1bb02420742820c1bb03a1) (q (ReplayFast.packedGroup 6 0x1b24380888d10ee206c20850b39eb205fc2198f6892df3d640bf84211ed646c43928f691eea3dcc21984250a0e387c7a48049012e06941af8f070a3a16e42d58c6312de0c3c8598f26a3633d641f1817f08423dac79b8f690866109470f8f490bfa039c75780672362191c30686270c42188c7938f6f1ee6080c1468507061243b611590ed082146c67b482b31eea16e42d583d9191146be2f984e70db946b60ea816ea35702bc1468789235303548bec8950f2521d64458874a2df008c07147ef8012051a14dc89d0fde0dd20bfcf6b02fe016414d808100fe01d47938f071c3e45f439287271ed23dcc7b8818b061e187428586c90e02223444888770ff61e143d2916ea34b0014043517d81023c9c03a88799c3e090c79b429b82fe01647b58f59053645f403880731e0e3c9c30f87250e4e3da47b98f710a12453c364830f10f146660c3918e90a3269442889cc821f03d40c084e3007e043a8becf6b02fe0a6c7ac8e1f0e4a3da47ba8f730db6141c40a8895108e45f28c3c19509ca14d28bfd187081921461e681da85373d641f180591e6e0a6c038807300de3c1c7938eaf060e187c7b4818d0a12103c40d88770f46075c0a6429b9e6e387c8bf8f3700b201f403c8f071d5e3d647b485091c3e067c7ba829b000a44d42d587a5233214da14dc509033e021c3c387fb10a20a6a35ac5f90c9a1ad433c519b8f0e1fec40f840b87c6102a89ec50d061644f28aac3e1032e213a1fac3e1109d05fe1fa8e1f1ed605fc280c3e70c4a115420d44098416420216bc717067105fe1fa8e1f1ed63d640bf87250e4e3da47b98f710a0e1b2416b8f07034a455c793806d229e205c44b880b1106102404b845b1e9217cc27086d8881300bc02490e71e910b5e30d83e300d644e440e8857111e1c04182830f22a905fe7ac8f3702fe0b5c31f845b1ed21024793819d1e923da48d28f690e423dd47b884e10b5614e4424889701d6202c73c803d21cd13fe27f85530a01102679b819d041608e41988f730a0e186c1f18408909f138c01f85351092213c44b88571016223c1fb85c10e010b5e7ac817f05ae3cdc7b491a91e4e025c0228edb032e466c39091a5a34a3dca8d4cf691eb2082c3138239012e0cc402480451ee63d2476d850709c6065c5068a0f09a213ec2a88516a33f1dcc36e42d782f206847b4919f1e4e46947b9809505ad469603691a38a0e46948a742d79db63da479b87211eea16e47b882ff0b560b5c607519f9ed205e41f1820b0c4e08e41988f730c36141c204d1a5081105fe79b8f5907c63c1c0358f69031a14240bf8f270c3e0c1c8cf417fa3463d64783817f1ed2142479b818d0c7e35f41058239046e465c1e3915d1d5e076c0eb89aca34f103c8d2c815112a211c29b85ab1ee9468e04a817ea3331fec428417f9e0e3cdc8cc817902fe3b6c8d0c045012d46667838f5923323c9c79b83070c3e01ac1f18f690a12467e207881b10ee1e8c8cec14d01ce45628cdcedb1e6e3dc417f82d713b94666313820b04723d648cb8f071ed21424313820b047208dc1e3915d166b3c1c6be8eaf03b6075c59a51978e2e14728cac1931db5464e0c98f68a323061c7b451438a06141c8a18172821b00f407a84e3038a04328c7c06707c614240eb840f02922064004888b0f2e0342201c3e5080546360ce8f68a31701b407580e71cf23abc04d828d231343dc8c3c0d5226220628c2c581039d460e2e58696a30300fc27180f507ee052c40487a1912a1e828bdcf7522f63dca8bfc2431e4d21e640e88790e0145ee8a78507102a2254423829aa2f3202c2718897109214e28b0c81110f2170a8aec29f216145162eb85d9005943b68a2881c8d033dbc206c61921ed0fd67b583f50b7a17042f4915d1ee610347b691791e6e1c9c8768f691eea3dc479385f300be3d2434086250c423d647b7914f0a0e1d148bd46818d7e017c323844d22c23d62206d15d0be23dc43938f691e6e090c79386270d0210347ac515d8e4245747b885f11ed945f60cd829b8b5614da13ac29b04ea028c12f517b903a21e437e517382c206c28b1c7070bcd1b6e030914e87eb3dac1fa85f922ba45e479b87271ed23dc48768f2700be1afc8b18f490db63d643129171889a191a36dc3f522ba3dcc8bc8f3721da3c9c30e805f0e4e3dc43648f751ed2453c28386db103a188442b8f6f111e1d1437e5163806e45c48735161a29e141c40e8857111e458c37e50ed8e4e3dc47b48f730416189c11c90b7060a3c1c8b98f5907ce43b40c5805d22c145ce0c5861b22e545e68ae8f730bf2090c793820b0c4e08e411b914d0d7e0c1414f8f6f0c8e3abc02d8f69033e10347ac83e7089a3d2401b80870f0e1fec4488f750e8a170c8bbc503083d45762fc86230e4a3da479b8243033e10347938f59041608e419886bf22ba3c1c323880b00ba113444b8f490f0600dc0435125912e21942e347058c360f8c89c850d103a1c1443cc857111d0fd689283e70c4a45dc7b983f51e4e090c79b87271ed23dc436490ed006e138487386d90ee71dcc40843f5a24a45dc7b9862507ce3db41058239046e0c141e38f690d023cdc85b831b1e0e142c1fa90ec8d031894105823705123dcc0cf914d053e3dbc757805b0d0242947a446818c2e192c01b80870f0e1fec43c8f750d421d1434051778c4a) (ReplayFast.packedGroup 6 0x1a8e00586a31ee9221e10582330c66052403a8237053e3abc14e8f691e0e3cdc0c68d7d0556076c0eb89a307b23dd240ec3e722e920568bb85348fef00fc87447978c56425211cd14921ed08ce11c8f69232a05243fb8f07001608e40bc8d7d008a03dc11985e90bda17ac2f78f711eda3d2427b83e502621014443849f20b108ce3fb8f0701ee0524022807100163d647b48431046608e40bc861307c618dc6be8245012e3cdc22f918b01d6039c8a18f6f1cf23abc207809b103a205440c8857112a222c43688470f2e18ec34f905f09ba14cc0f680d2a0bf0f9407b813502620d6488b81730aa615442c285170e1e226c20247f79ed2061c11c47af878e417a397c7af06ea21843fb42339e4e08e43978edb22b2052403990b3001618dc22f83e502f201146be919104663c1a8acc2392277463479b472fa32608e22e0c07302fd08e62e0800b02921cbc0d38f37211a0524039820b00163d6430983e31ed210c42e0872f03423c1c284840f103621dc3d1913b0c6208e411b8305053e45640a6513b82923da40058f590862170439781a11e0e142430983e3081e206c43b87a3034e3cdc7b9830b23391cbe0058f591ed210c430983e30e5e3c1c28491a68e5f1cbc0058f591ed210c40a485c10c260f8c03880f72286469a397d13b02923c9c039800b1eb23da421885c1008a18dc6be872f02fe025c7b9845f229e0f9440c888b0f2e08cc78380e701d63abc73c90ed83ae026c069423384160c9c07b90ad025608cc016859f01b60f340f0472f829201cc105800b1eb23da421885c10c260f8c3978f070a12103c40d88770f46039c757918f03ae0a240a6830504651cbe0a48073008a002c31b8d7d01ee025c198845f0e5e03ac1f2860709ee434c202858520b1224640c888b0f2e034a3b5c1c5015d17067b485c11e4e1dac76d8f590292224478381a522c9224600584310c260f8c284840f102a206c44a8877108e1e8c29a90ed09ca0c3c44851659eb23da43b58edb029235f48b28f730e463dd47b884e501d616e473c85ab038a28bc8c28994a2cb002c21891a28dfb039c75745c18ed63b6c0058f590c260524039817f1ee63da42188507229e207440d885710ee21b444787a30b820c1419390ed1e0d17060a4807302fe3dcc105800b047218b47b78f750d461d1431d85c10df91dae3b5913d9e4e44ee0058e1f848a3cda3b5cf5900163cdc7b484311db6184c1f18149041601cc89d8f0701ea14243b5840f1ee6206c3188e1ea27705240398f5900163da4218833122f542361228f269c3f21dc3d1916521d91e9603980968663082c198908c8ed70f8c89e423b841608ec0ed46818ed6205a0a4c00b1c3e093c79b814900c21e947ac41498016387c1238f270416093c79b8d7d0292171c040863321023c1c11b8321053e3abc7b4818b0d02076c0eb89a88d03387c005824f1e6e091c793814904160d7c84041499c3e3da40cd86811db6002c7ac861307c6387c21a81490a06103c40c888b0f2e205444a8781048e3c9c1278f37227601f403c851d1d5e021c194800322d30a2406a513b801618dc2328e1f1eb210d41238f27049e3cdc0bf851d0346282a340ce1f0066063c7ac800b0c260f8c70f84350292140c888840e8293002c70f8f59086a091c793820b049e3cdc0a4832700fa42b41198edb0d0200cc40a8819112a222c3c08797227605e4043513b8016387c1238f2700fa082c1278f37064e08cc14f8eaf05122cd60b881d501ad05260058e1f1eb210d430983e3048e3c9c7838b3500f23abc7b4818b0a12103c40a889503ae1e048d281488653082c194863104692cd6783800b1c3e3d6421a82471e4e082c1278f370c6e05fc7b9850d1ed2119489d835f04660a7414f8b34a27f082c11c82370636426a05dc5850175444640a88950f02021a0bfc20b02fd20d644c8834a1d30f842f7913e91233dcc3918f708d9b0f8c44840ff8d9a159407f84da89eb13d488850618a12329a7b5c4e712df0f841fb42758ca209d2340c2a10d01171e10585c691231424207486588123c9a3d2c05f0f4a082c79347a580be01747938f070b8f0c9c840417f8c6245a2006d0e90f25002e4b7817f08423dac31283e720c221947b587271ee21c947b986c90b8e18747b4896f02fe1084034850b061e1c0444887fb0f4a43b476d800b1c3e01d4859400b90ca3dac3928f730b8e0c3c30e80690e4e3dc43648f690a161c0444887fb0f4a25bc312817f084210fc0c58f49029617f400686470d761afc7b78f6d0be2002a876c0f50302052a859c1a7234141868308f068a2b0f9c03f85150839171e7b5896f0c4a0f9c0bf84210b8e3c9a444c57d09f921e6312841b87ce106a432c96f1ed618940bf842107ce219420dc0750835219643288791e4d21967b5896f0c4a0f9c0bf84210b8f020420d400b8c2e192c38088891122225c3fd88650f4a171c005814a92df3dac7ac83e312de01648598e1f00e201cc7838f270c3e43b479b87250e4e3da47b98f710a120c3c8d851b38d76191a876cf5912de42cc70f80731e4e187c101806f1d5e01c4783805907c63dac18391b30c42188c7b78f73051a143487651b392de42cc70f80731e4e01c478383071eb2187c101806f1d5e01641f1817f08423dac7b484250a123d242fe86470d763dbc14690eca363))) (q (q (ReplayFast.packedGroup 6 0x2cca446c0011046213c2fe840108e2221e411884f0bfa03ac40588872162189c445c2ad0c8d221e4458f251d5a3b6473b8f6100ca221a445c1e108563ac47948edd1cf63dec443c09b038a00e48d54883816a00b2440ca0b18da07dc654487781ee44340b983c910db166c82448658af60e840e948618af6073a42fc5770b6d208e4118f5b085a3dda42bc55909f9215615088538c5a42f2427c84f1eb6108c7a5484f886e10ac7a3483b9e5209147bb482f9da60714738400f8f3e003a414ca03135e079c4ca4827932e07d45024823888610ac7ae48158c661072408c625083903fe83280fe847706f411d410d83260432382c06b0e0905261f28148901718848d9480787c644e23fdd0d1091908561008214838f06dc0e343f187c20fc21f9c3e107e508ae101822a881f0f8c20747498e6a1d223a7c7350e9d1d2e39a874a8e8f1cd43a3441187c610423a6c7350e991fde21e87f68f63201c3d847f590c2217a3f9c86110751fc643088288eeb1fec3ba47b98ff61ee23cdc7fb0f351e463fd87908f0f1fec3c347e79102209a3efc8930fbd1f0e44987c28f2b22643ca476f91321dba3e0c8991045153e44e854e8f7f22743f347b790ee22323dac8770f6d1e8e445882e8f2f222c3da478b912e1e2a3b4c8950ed1153e429854e8f2b21542a743758fe60dd23c9c7f506e91dbe3f88374801f1dbc00747698ed2003a3bac775001d1db60dd91848dfb18ac20b440d80ce103219dc3e706751b6e21986da86070f9c18146f18412444a036c06d21f11b2e1f2876c8d470f94860451580fa42da080c1bf0201097e106825e846b082c11a446f87d211ba0e6c1bb0399073e0dd81ce8447082411142218412088210ec2090439087e104821e87ff0f941ff440587ca101220ec3e708390b1610782c489b70fac26d421b8412086a0eec1bd03b9078e0de81e283b706f40ed440187ca10021fec3e507f90cc603e83308a2718bc28a449980fa455a13ac20d04e9107e03c915c87ef0f2c37842378102421a119c3e5214508a62c1906a83c3019c0368ea68293126420040a7870a0e0419a4069805a175c11b400180023d6411980670f2e3aba005c1510059000600080690016171c89d400b82921bf40348f270016091479b8149014e113c7a48f69084200040bc807100ca064c76d822901d60c141138e790256026c01e81d507ee034406cd17d1011029e000814900d201c47b4819d1e6e42cc8ca4001800205240348071211e00047b480d9014e3cda06cd08d0015029e0a48069034a01c46be800b012e42cc02480431db63d2473c84e3087a07145069185131500060a480011e4e18cc06c806900e20f9c022820b01ee00b420f85130d9606846be81e1210208dc7b7816b04b603ac15582ad014e15542d986a3140a28ec0f789b08d9702640a441e1841605240348071229503660a48f6900023c9c319800b089e3d2421083e700d201c476d84e30fee202c44b88491029024e365871e8003002c06c8149089e3d242f78f69084201a404981e1008a03dc11480651d5e1e4c281800109ba138409a8f7105e2387a3c9c06901ee052402283e700e2107c88685d90b87036c0164229829201a48618f730126002c30a82030bde091479b80e701d63abc73c809b007a08a428183f71022215c3e0886d111e08ac31d85c305120a3434f87430d323dba1fbc06901ee0524022800b0bde0f841fb42298016185410183e7029201a4038841f221a18ac0ea8f6f051a44cc11541e180d2430c7b9800b0c2a03640a4844f1e9217bc1f08f6908420f9c0388edb0fee213c408850310ae107c436862b0c761a8c7b740d9860a0364432414d85d20e2a06cc22902923da42278f4900d2430c7b9809306123cdc18280710f2e036476d90ad0a260c140a4806900e204ac0ea8eaf06123cdc00585ef1afa089c07581e11cf20f741e683d101360da44ec80d1058e0bc437c87951ee2225c27088830db9036618280690f2e3abc21081491ed2113c7a4800b0126138c3fb88091016089c44a88970f26212429a85031669024e00580690292069470f40699e0e01a4049409980e6082c06c409381263da4783809900d3018c75780690292082c039806b1eb218cc06cc29f046d026678381871e0e052403485c11ee6142c105823321020c140398633046e0a2404c8eaf029203ac73c81d70136036204cc29f00d33c1c7b481870f7e3c1c79387971d5e05247b4806901323dcc075850b1cf2075c04d814d0f4621dc3cc80d28f7f3c1c793830f1ee602660a48f071e4e44f403482330132113c7a484211ed203ac3918e791ee23dd401e84e10b56439c83b853887ef0fdc87384dd228e3dc23cbc0e7029102667b48149110e069c76d86fd01ea01a41198099029201d489a87a310ee1efc7b680690466052403a800b0c2a080c115828d0f2d221e0a48069046601d44438f6d861e3dcc3179094910f01a47b482330132052403a800b2166025c76d80491e920f842f7843d230102661f3809902911e5e3cb8f6e8127002c79b809321190266281850b06763dca049c149046601d43199095110e082c1198633029201d411b829f1d5e0a741449081060a3da47838f37031a0f9c0498f6d1ee60cdc28582c1005a02640eb80d9829a1e8c43b879901b13db610582330c66052403a881d2101) (ReplayFast.packedGroup 6 0x1d40758e751dae00e404d8065040616a40c981c50f4a2274418c82d09761aac7ab47a5915e21844644791896e02bc3c88830831b019410180d9089e01d421080011076312c7938f0d1e7603ac73e87891e160634183884f0f491e2623f803d01360f844d2889d09ba138c3c48edf015e01140e190d2934b0f8404d847f113a2692786c24501d616a47864f27812a0362505c03f013611fc5054f0d9ce6387c4474eaf8a9e1e9a653d1790fed312e7a682451e65282e1f080f509c61da44d2c80907e524ee315908a913b45f43b480d301e646b2446c4e50a71221e0c6830b0a1627ca428d0df00d908ae1e885a1209104360868edd033a3b52086c19103263ce206cc10d01b208ac4468850821b0434039822b01b2223404b80490086011440a8001113a221a44cc03d11310436446810d04560364428c89d1d49053e2f9896e821b08ac06c888d021a227477f410d911a0364115810d1ee6053c033800101d601b440b8819210644c4428889d9416329c0a0813f1892312c59948519cde026c06a828d1e1e202c2f485fd1e0600f4757414f9e0a35ec79281d7113a053a086c10d1d4e3acc4468ea50456036400088511d5a24ec0c38eb09277283c2848eb090a301d41228ea901d642cc04b8e6b1d460124755817b038a11fc4c5893b1411053e4d2885103b6089c1e489ea821b03640758f6d0456223408680631e1a053c7958f371ce2184c04d8896829f223406c822b1eda04340758f0d1416018c0368819103644c48968f2701a6035c004809b044e428c0a74f27845604fc6534f0d941622760c38f5a821b03640758f6d045622340008f051e163bfc0868e6f00ce01b4024809b103244c43d180d501a60a34787889d03da12ec25b86a908e2224c786489d913a12e450984810d6e3c3244ec6ab1e29213e7a48f27048a3cda411c37706791ef602485fd08011e964d48c4b13dd1e6e30a861f1eb908ae06c80010f3608ac44e479b909e01243d2422b81b200044468f6d1046213c2fe822a88231e6c418422b80023dbc0eb80631046202c0758f710136034c89888190f7a421c2158f291ef6187c1468411045605044d489d1079a076a843cf5b20b2061c5139087135141be1cd9040a0d70f0c0ed4f099e12141c7895061881e3dd640d8f07a12e14da625c3c903b524f615e8100913b3dd403a88111139036607580d8927716140e74897912243da443ce6f1e0a3c0c837809b007a11fc03380af0f121e3486f880d112d0366443888d0002213c06c8e6b1d563a94758893d1d5a01ac284893b1d6600044278c4a927700f430988992292103a06cc001110e213c44680d91e12075c49d88958b5a3df206cc00101b23dcc443884f111a2254830905903ae24ee6549087166522560008e6f1e0616a423f8ca9194615dc251855b0b6508e60398854821b39bc7858f051e06184c033803d0472226206ccf6d0002221c4278179111a41ac031810d008a225483080d8912b018c7a38f5d1cee416444a803d1132026c0eb8809101a45f43c687970f46034405881fd097a0a2413083d50d3e0ad2086c001111a221c4278f6d20d6018c0868f5b1e963ddc73d8edd07c600f444c809b01ea24ec783410da0c23d1c7ae8e771db200f444c886f021941ae7378f091e163c0c6bec5a9166b11fc447c03d113212dc3d1880c81b33d2c7bb8e7b20be00f406c8898909f213c03a88111afa3d2c21c8f76910f2234447888700023ac459a8eb318973ac44468ea51ee641847564b359d4a05e449e8ead00d61424309840f1036425c2d48536927b3a9403a833b102a3aec753830f0a16312c1af8338911f223c4438b350bfa0004024840108060f9444681ad022e24f4044802d0b7211b4654909d20d60e040ed8b32a0df41bc73750a39cde142473d4b35966a223e0d385b9111d42360f38c6ca10f166c0ee50819cee071476c488f8002221c447506f838a3b3282fce7b21da3c2259ac001110e223482f8073053a2ccc59a906b83ae16a4784505f911a3db4443905f194e20ec2848f0b1e02091477f505f9eba3cd41228f24a0b316a47ad483b90763ce234dc4f70d353db603a8418910f00047b688871ee63dd6756842b1d613dce03a8810910f02244434f719cee10ac73d488780923db440885fd080610042be847107ca223400088872166045c27b8f6f03ae3dc40ed81dd0702156c84e84a7005a1afc2ec86469ee31cb431186470d7e129c23688f500593dbe784842b1e093db60008f6d00ea208a7b6c0010832208a14ec1db053a0f248554f699af615927acc3c720dd3d260eb8f0a9e6f075c77f4f2783ae3c02757c47f21c5225e87185bd8b7a43da446ceaf00e2223400a817302de0f2444b804500860004824859b111d225e0388897102222340248edb909e000244bceaf00e2223400a817302de0f2400080490086225c0228edb14153c1e3b488089db741242a8859b039e32a40f98ab49d5f023c446489780e2225a73cce7108fe3c8a70fcf3308fe39ca44bc419112e3d7421c8f469afb110c21b8f4c966b16e46544a3b80da283687584ba913b3ac42218eb2913311fc86b4897885a108c7a6489588e211fc2408f471ebe224e3018400911b01c420c80970342223407580010b72223e65485a91dba39ec0e28ab5039e07342a88377073641246548c6d03de)) (q (ReplayFast.packedGroup 6 0x6742d485070a6d080e32a809f813e097a0f0c06303c103ce06c820301e63d6c22a8f7681e718dc06c820301e60fb43c6845e8407036400480731e4e16fc3558f5d08b61aa424c8203033a3cd22dfc00900e6215406c8421000216a43c68f610d52183c352833109763d9441687a310e621ac31d85bf0cfe1d147b347b3a0ea18ea3c6c0090d5701cc84444df8b7a14cc23884de881f16a425d43f383ae3c0a191c62122cd080e00090590f363d1c7ad800120b23b642718a27144615d488c855909f507860eb80d681e73d6c2278f4a817714240c38a2480130364004845501e63a9c75681e10c3e036422a8ead1d62108400080bb1d4a142441d87b3081d02ee00080d91d6216a422d8eab08aa3ab42108071040603ac735803d08fe02ec0ce81931d523a8c8568323221a21dc19590491d7615442ad85070946330205dc0711a420fcc26e84e31d46011443b80f70262231c4658a1d017600b21f9c53920ee0fca2dec06d21d612da101c17903423a8c01f84e30a722124423908321be439c8a78eb90e423aea079c0d9001211540798f2500ce0004794842104063bfc284840b0f6620ea101c0d901e60024794845b1e4600042d48095084201c40758e711cf2026c01e8831105e1e420c6c03f09c614e442488472106437c2de896e81e700240c680d908420004036881b212e20643d19131102e1e2c40f8065040603cc35580eb1cf6026c01e847f015e034c0f484b68d57000406c820300ca1084036881f103244c43d1881b212e03cc04a845b011603ac355878d0a1220ee2d481870a6d1aae036881b212e20643d185a9096e11fc355819d0326387c73690ad10ee0cac742850719951aae355879b90ee289a3b5c03f013611fc3b5478d9cde16a423f84b68d5716a425b853908fe138c73640f387c6116c2108f4b0b521e3404580eb1cea026c06981d503ae3c0c886816f1dae03cc355478d82f214e429b85090a0e3c0c7aa81a11dae13943908f52831b019410180d90012116c22a842100023d6c7a38091012a022c07590591cee026c01e847f031a20c478281870f1a1e6c873883b0e4e3d8a3c6c03d07c22024406880f0ed21e3484b853901e6431c26e81c3026120ee79a8f051eca0ce44434831a21a21dc07b8173079241242a8855b094632e23cdd0e70e423d8a0c6ce77007a3b6484084e3015e42141f94009831a0024758441187960e2a004c18d001203642108f291eb6080c03283e300da206440f913110761044075905e882301c40d280eb1cf6026c06981d502de443407986ab1db9063600480d908be06347538eb31d5a1e6c0f080d9084200042d484111d4a061c28490608f67425c40d441180e2000402480d9084210423d2d14f0f13141c7ba4481a0e21c7a208c5a921ee206440d90df0f46425c43384b703fa11c475a8603080a137429c8533033a064c2838ea91d46104475d418d81b2002422f8421000206347958f2500ce184c87b88191036437c3d1909710ce07f47968603009216a425b8471080a137429c8533033a061c0c985071e423bfc7698f2f00e2104619590ac831b0364004845f084200041018065031a12047ae806d1032206c40f91310f46425c1f185a908221e943c48f0a8f4b01c40758e7d0136034c0ea816f221a03cc76f86ab80721dd230ac5790e71120600080d908423c9c24086150d5201b440c881b0f46425c25d86ab1e2a1e260c385090a6d1aa60008f0503ae421a30ac5a900011206032804907ca01c4075848100da206440d91310f46425c2d484bb096e1aac35484710c2a21dc07b910d03aa255c8a880d28c2b17ac29c81931dcd17ae26e84050c06181c77084e51f1112061f29059090221dc07b910d215a0f244ab9049005a0d642a8855b213a446c282c37b03a5120673b809b20b2019410190811db2064c01c87a50f2222742388481108e3d7c29c860309bf1374202418d8012036422f84210002063479d8f5d00da206440d87a3212e01242d4819d096e14e423884dd080a180c0758f7f090239f2208c179009216a425b85370a7211c428484dd1e1610140d086071dbe13947c041fd8bd61aa431d418d8012036421080010b5200041228f3500da20643d184bb0d563d12004c0d90842000422780091e563ca407585a91e4639c473c888e801303642278075084200040048eb31d5618542f780eb1cd6226484188690c761a9449d8eb6828f0c740b94009840603642278075000201940c680091eee3d2c04a80eb1cf62264427880922fa417a004c06501b2113c210800110623c9c0758789134a040c0048e7d1e92026c23f85a901a6104425b400980ca35f47378d0b1a0e061c0eb81fd22fa1e8406980d70012089c0a341fd8b52061c3d9882d108e07f40fd84b70a7214dc1c88573038e11cc26f85051d5d26960758065040626947858edf141639f24d2c8af1afa39b23c4c07501d60f9c3c48045215a03dc88683232092422c2ac85510ab61764016909d06f6074c88d90d311930bc427c478980ea03ac03282030f1203ac46447898f1239f2464c84f1cda22be2d48193194d213e1f0809b113200f444e88089063019406c844f084200047a68f2701d639d404d884f1e06075c2d480d322fa20c2427c07501d639d404d8065109e44340ea85a92116034c315917d1ea220b435284ba909f) (ReplayFast.packedGroup 6 0x86a306c0391cce026c02d860d1f1608fc7d9808122d242c2306c6250072399c01885ff043e098405884710bd63fec23f901f08a207ea2f5c44d0801170e01c8e670062170481a80e9203e107c7d9823f00be090c7c580871fa217fc3c28221212e0bb41778efb207640ac81f85a71119170603d80391cce091c85d8fb28a6f00e40f08e66894b088410f82eb04e20e2a141c03101a1078630c80610062444487b40d180b614da006c0391cce0a0c7c5823f1f66093481a841f1d92016c1248fd109323c7c01a903701a217f47fd81830b820a24076901f08760784006808681a300e4733841f1d92016c24c8f1f0c4e40dc0c181d70b820a242529153060a03443c080870842222a2e0c4991e3e00e47338183083e42c4040900d1d9200e4733805b01da407c21785368b7f00e40c18e66894b40dc20f8ec90102403430c80391cce126478f86270512129480f842f081a206489881e0894b1b0c3238421233240aa141c0391cce16fc7e882831f66091c25245bf8072399c12784a5a06a09ec25242839bfa0a0c13d821f223e17242e582e5227e426c00d823504be0c841c54537a2221032141c2eb050514060aa810089ef01c40d28096894b17fc10f40d180c645f43d087ef01a1103e2ac85b2853b138c4b742838506086a057c6270bfe01968a990bd04421ebc10f403981de407c81580390842129201cc0651f6608e481b807301ce3b2401c900d00ce103440c91310f4603ac74e809b01de407c06a8289216202ba0ffc45d03f71b0c32340afa06a18ec815403d8c16087a01cc03901d63a7201cc0ef203e00e42d4902a807300f477d81c501ce3b2480f80651f6600e404d80a900e61e44238847f1ff6012422783ff102a1db48958ab880cb00f477d80e71d920a7481580ef01d6407c74e8193038a16a401c8065201a07fc2078f1f015e075c3c787b503f507fe0738ec9053a03bc80f80eb1d3a40ac01e8efb032607142d4803900ca4034038840f015e1e3c84b81ff034a3f441228537206a140c40841ff9316218450840af807a3bec0758e9d0072039c764809b038a03bc80f876b015e3fec23882330f7a3e2c120903480cb026c032806d102e206451d878b22621e5c34f80ad01aa07fc130828907aa0ad226fc06b0a1212ee3b8881a896f03d404d803907c61a0403544ab808e086a14ec4ab0539003e01f83e101ea003c08744ab884240ac252c443085640d443c900c807b40ac0738ec9008a00f478f81a1094a4034033807101de03ac80f8e9d0b5210ac04d913709563ecc11c9037081a206489887a301aa12ec14486a5216240d2255c09b0856019c0d08071008a01b42de8819103611fc89890971ff6034c22d81d5206a443428182411f16182c26f44a580e203bc075901f1d3a16a404b840fa03e108422784551ff62cd481a403d807a0a76077901e807b00f481a80e71d92075c0758e9d01360a7480680750a010a76031842b0a122244205403d81ce3b240eb8063088603ac74e809b007a40343098896807b12b409d80e700ea00f47d982390c660a7481b90bd0d4a0ab45a4403d80ea103c227803c881f42cc1228fd08223203c3cf81c5022100f680f902b1ff609041228f8b1fa2011c4578efb05da03ac073821b1d3a3b24130803d013611fc44c908501610fd63f4831487e712942aa84aa87db03dc2e1910c854b0a9442940d78f662262035c06b0d9902ee36f85e68013035c3c68ead1e4e002475280bb1d61036636490e70e021edc40740099e4e035c3c68ead001203640008eb106623aec30d8073084216a428383ed1d66189c22d849922a63aac7548305033a28d41fa88771d450fb61988ebb0a0e16a430d82391d6e1a9450690e084ef0e2c04fc2770ca2027a11dc7cb0f2507f631890bc831b09742f340f383ae14345a240d781ae002406c80f3031a000403981fd1efa16e4353864519a1063606b818c81e7035c7bb80d701e6002406c800100ce108430990f710321e8c039818d09761a940fec8551ef5063644a8000821b13dc20240d7801203cc20380d901ae0fb422f810d0932170403980010c4e42f41448067084216a40fe8f131e12453c40d90970a6613843938f10821b002403980d901e6101c00080d707da117c31390bd051210842d481fd021a0cc4780819d012a16e4513410d821a063478941fd8a12103c0f0418d80ce186c3d29199033a3c02086c067021a3d0c0ce818d1dca06843cd410d80ce141c3d28179021a21dc66540d7800203640fe85a9001203cc03380730842035c2e0823b0c4e116c24c90bd1eaa3c0c144861b233108ee7c187a5030e064c7858edf064e42b206bc0d9001203cc00081fd00ce01cc21085a90476189c22d90bd1e660a240ce87a51eaa0cc41f98f0301ae1424207c799212e20ea11dc0010b52019c79d819d081e1e947c183311e163d2411d85091689103e306863121ee1e247c141fd81e6019c000800901b2108430990f71032206c86f87a3212e219c2df800101b2108430981fd081e00242e0840701b218dc22f807300021a9442a8049001201cc06c842100023e3c2d48507096e20ec665853308e23c3c04a88770bd516fe309806721ee20643d185bf0c771a9420745bf80ce43dc40d9097103244c403985bf217a0a2406a809b00e621540758e808b7f18b43188f3f1f1e)))) (q (q (q (ReplayFast.packedGroup 6 0x39ea73ec4cd000139ee135837305c139e6300916a845b08b48874e7787661d2a445c88b166539d63da850e91170abc4458c6c9ce301fc0d8485f8982217a737c34d07b535f633e874c915f156c253488b83ce22bc1578d7d111539b62518e6b8c06100a457cc4b115d399e1708e1f8efe20f2457c1ef03ce22bc8394d7d98962ad2685c3a70af21cf2683c12709f933062cc85b4994f18b411a4c4b874a312a26ac4d5020131ce26585b8989715ec3d9488b91162a940f78ab8966b0c440eb828e956f0f142cc83df0e461d5a51dc36707bd28d62688518944703048394a0d989a07a454b4a0b844e0c4a4d2c0c1039922be0608ab890d316e42658868913b2adc44bc5790b2d224615c8890912b049c17e48918b2a0efc33e82270e9a228445187eb0fae0c440eb8296911f19f443f488d8cde1cfa43fc87f0e9912063148480911707a40f38c72910f0ae4113879310ef1f5c148483b8e6a1bec15c883a90e70f041ae83de90d718bc20b4869855e214a433c12d20812186375873c90a71e3c62e84c10af20e7439e873f0c0219e42ee85df0ff633541ce84c709821e3c2bc873d0e7e180433c85db0bba177c3fd8cbb0ba6214c1fe85970e3e333437d8cab198e0fbc2928ff48f6f02ac3db4853873a15e4427c6e90e7920ee3fc874e90631bec3a545978b2e16d23dbc3ef105e1edc244482f872615bc055882d8216071a408c5750b691fbe2bd839b01da074a3b5c89b0ed51ede3f387ac8f6b210c45247b38182074a3d7c4fd09f21e8602988928f37014410d4799873a0d6a3cbc5ff04391e462bd907a8f1f0f041ae86ff873a0f7a355c07f08310d6e1e0835b07bd065e0cb84e3007e41e44b7463b8bfe011c10f445588aa3dca0e5c04b026e06ec0e585648bef01dc82545c381f20b12273c27907150b9603b916f02ed0a9614a87d70f25053e2cc8756815b139c0a7403990a21e02006c0ad001a00e473382a51f6608fc1728f8a854b01e415242e58072399c02f8243048e3f4481a85ff05ca1c9c2e1863b0e75170e3678efb205600e473381950bee01547fd87030d5502b601c8e67015a3ecc37f823f0b8601447c546ab8072399c01b87270d5640ea3c6c29b0f8a09aa2e1c6ff015a3ecc01c8e67047e090c1238f8b1fa2170c81a46ff815a3ecc01c8e670dfe090c7e84789806610fc14e4785809a087a3b8c60904391dae31086468e0317f48b846ff8072399c77d80ad1f661bfc12390348dff02b47d980391cce1bfc11f8f8a8dff003431080391cce00cc764805b0bfe0b94393903f205640ec0ca84e5010e1e0c3c29083212e439c29c8ffb0b4e16fc80f46cf80a2170a366c59f20911aae873902a8d531b3c16244a580961bfa032c60b00aa019217bc0510c120bdc11043ff809e0ffa190c60b00aa101218dc25f071502b6006862d1d9200e47338dfd054242f411a801b002202b435d9035049e09347e88f8b06420c6c31d838b04e209e632a825e815b0034150862d23060034150862d217a01f40408011046a00e47338dfd015a40d4127824d1fa23e2c190831b094902b680680391cce016c0068dfd015a1aa47e882491f16087c110827904e20aec1c583cb0d311aa678f900d0072399c2fb835f06ba40ac28e903f0a12062c51b8a01010e1d8c7838784815b00e47338421085202b4323469b81f6136a340c2ef0441052622581488cff17f422b81488c1b014c34d4149809e05222f5c5fd0bd517de01c8e67005e00d40198f8b1df6170e2ff82ed0441170604090a4831318940c445bf8d86115c323453788d6195a175c6250c8d02be15d8336815b17f47fd400da06e00e4733800d005e02b481a8537015e3a74027804d00963fec7c58efb047e09242fb8fb31fa2107c24c8ec91e3e016c2df80870f06420c14e902a815f02b481a802f002200e473380af1f6608fc1218f8b1fa201540288ffb1df602bc7d980391cce017c8158195010e1e0c84190e70e4e40ea0c4c451060502be01c8e67083e42c4764828900b6026c057808723521e02057c0391cce062401c8e6709323f440cf902a815b00bc00880391cce091c127824d1f663f447c5805500a201347fd8efb1d3a1104056900d00c202bc78f832721560a2414f8ec9013645fa057c0391cce05f40f040ad8bde00e47338441049a3e2c1278fd1048e3ecc6fe85c10b8e18cc7648f1f227e016c0be827905d6021c10e87830c12420c7b5903a801b40dc01c8e671bfa003474e80ad015e3e2c29b9035048e093c21a8fb31fa219fc8064537815e3e2c2ff82e5a056108401c8e6708661114806901f0c4a07ea057c0391cce1084126823f206a3ecc057900d01021eea057c0391cce10cc81540ad8072399c29b80ad206a02bc7c5823f04923ecc7e884990313060c78f40af8072399c6fe85ff0442062478f80af1f66090c1728fd0815f01f405742e58072399c1768efb032a40aa0c4c0391cce06240be8fd105da3bea056c0391cce14dc0bc80311bfa091c127824d1f663f447c582e5003a020403e8079201a3c7c764817d0136103477d881705da1e2c10d812f04c2070c05642e58c7644fc2e48221043e0b94138909b07160c8485545378072399c0188dfd0a6e40342e18ec900b6021c3c187810f1645f43069035048e093c1268fb31fa23e2c33fc0810c6644fc31dc27905d6) (ReplayFast.packedGroup 6 0x33c42188cf49ebf19343168383070e17e47af90ef0e160cda7c1c5f90c8d3e0638785169e8f0c5c6dbcdb71e8e109c21e8dc89b6f36dc6de84311b753d1e7a38dca9eff173c7bac5d100593c8e301804908b23c8a7b9c50912c93d1e2128dde80cf019c7a345c78b8e3c9a7b8c1bb11bd3dbe0df81c107ca01240164f6b8412011c0164f65893235a27b1c6df0e793d8636f86d49ebf082c7ad4f0b9e1635d27aec7250a353d6e2fc83870ac219342f387270e4a1b527abc4e309753d5652e81e915c93d4e056915b1a913c261be83870f2e3c2402882fc9ea30df41c386270f2e3c248a986eb00a20d6417e4f4d806a00c46844f4988c60c5a7a3c09b23113d0e678842719dd3cfe22484411b75330e0dd81bd158e2cfc0f48cc2826306fc0dd805102613cde1f283e708c53cd619381770b8e145a464c1bf0376155c2b08131119204ba797c6031e453c9e0bf851b21153c960eb897e9e47125c20048fd91fa079c4984f1f837e07048a24f15832a021a789c60905dd3c460de83169e1f3c3c02a804919d13c3e67780471af13c36193912e9e17067c6bf4f09837e070410f82090b9e00b2335c57f0746435225dc5070976453a177c2ef0439198e331866b0bcd3c1e1f583e70a3139ee1d485871cf61cfc36f8efe9e0b194c2b24f03a0e6012c445416982ca05a40164eff8cd219842f346e58dca1bcc2f34efb8792167c0b581de9dcb0f240ac81da9dbf167c0ad81dc9db3167c0ad81de84df0f240b381da84d309bc1b682689caf3f9472b84292001232e4658ed783de22d2764c8b303de231a654c5810dd239ea5ebc4cf0a4e13aa18bc31716662f5c654488b8b0e222a654cc6d03de32a275dc38f1d453a762c38e7b87521cf2712ce251efe091c7964cb58b0e3a72659c58720b532b62a4847309d132ae36b84ea989f0f3c626c70f0b3a1d5a623c1210ed928261d08a0897af0c5c599908d17ad304e3468b9697af2f5c55a4bd9824213ea5ebcbc10b712f564028e6e978303b48394b97879e1d625b0c0c320e5222e1d4904090a7030c0e743bb8af21cfa18bc88b16660c5c1dd82b316c2214c2dc4b6196c20e6c5cb82b317292e5e5cb8bb7815241ca5cbcb970b0e41025cbc103023e2edc5e0839304a62e5a5e0c2b305562f625dbc2b318212e5e10982650f921f7c1598bb705722e5a5dbc2dd06862e5e1ad8c4e97230ae411383430f2735dc3c94b61856632cc0f48aba966b18c411a4ab7873a15e455b873c952f0e7451d4a85873a1cfa52fc39b1475284e1cc836107bd284603c90aa941f094c32d80ab04d5283612982270521224633e83bf0b2a1d323fdc7df05bd0eee18b8b3311161fec1b383bb0dff0f1437f43bb855622441dd8bd703d2161c5384a09823e07321ddc8910b0e0eea46dc65b141d0eee1dd83670372236c50887350b2a19f4129839d06b60f7c506837f141207a41cb8a130dd61cec17e82fb02462856302821e941319f455c82270eba413c14848918556282444888db14220e741ad8a0d142a0e4c1cb88611509285612987350cfa0eec0dc873d0dd6284c0f488871509284e4438c0e94232e4c0f48a5e91b72af40f48cb491230eec1cd8ea520820d6c08f8891189a3144623858f0eba236c5074891a082040c0e98a1117262e5c5b683430eba2242508c0a911b622fc1dd8c0f1826302c2c7875d141f12cc4474a0996c22f5c0f48a710736074c820835b0152236c081811f178222fc5db47fb862e222c3fd49eb84260d0c79f47fb8b7215e41ce873f0e7a18041ad869f098219e42ed85dd0bbe174c3fd869f0c8e0d9c2cb871f0e611e463c889cd81da16e24dcc2530f19262e36884da91831b4c2e143f5a20e1d3a1b5c29b0f8a099a18bc88b17220acc6558b3307ea07b418b839b10e6161c624839b03a6236c054834b027a0dac1558bd4891b0d8c1ef436b876e094c113836b052219ec33e8ca9091a32b21b5c7d30faa1f1c3f58ea306d60c421fac317073621cc1598b33111626e450989eb076e0fd4508858f0b0e0e6c15589cd10e627ac0e9904111b602a40618103141212cc45f89dd06c60f7c1e28a150eba223a45fc393117d0fd61cd887313d60edc2bd87910b2e41040548a0f020605144dc88db0b2e283c43983f513d522fe15c834304260b74740826e87eb230445f87fb0e7a285436b86eb0df6277415c8343072639ec1fa48db8cb21cfa18bc2b31666222c18b489d8c0a087218bc89d05560e744398317152e0cfc1b18b350572262c0f28a5f11b62364538839304a6089c3c987350ff62af24c5c89d073a21cc54b83b7055622fc46087fb1d75227644e898b03d2284244ec1e503da2ae218bc39d055621cc1ef8a9707560f1475d81e503da04f41a58ab914be29c455d8abd04a6089c33e82910faa1fac18b86fb11393aee4dc89cd1316284c50a8253044e07a42ca867d14220a443eb88a30e9e1bec44b8a0e9d731c443ab4a9793d6079454b4b3593ba07945424793876e06e41ba87930fd61f5c59a4eb7844e0a3a759c39b10e53ac624585450b5d3abe109826706e60b7a756c7cb1d453aae3e882949d530874753c6090c0a1d02752c0c320f9152e17087db0fc60a6c3f9854b09d53a8e129826a9d3b0ea439f4e85875207421b7c38f1cf61ffc1ed837106de09ac1708e818fbe1f2273dc7c70fba)) (q (ReplayFast.packedGroup 6 0x35fc1208dde8167372c1208d7a815b35e41208dbc811b352c1208d3c810709f450a407b8ac2155c27d855d027614646cd8d951b26350402fc50909c60604516400d80be375c3808de1011a373403080831b7e00346c2804100f610840568d670316021c03d8085011a020c2318dcd1b7e10843c187812106437c8ad86db0a2902b603d8085011a020c231800d1b0a08fc1248d9f093236ba046cdf7001b020c6df807b0842017c6eb808d002200bc023805119f235340068dcd08a237846f781950fee204c3c38247010e367c02d90b9053e34c2006cde1011a011c67c806100a23534017807b08420654043808d00f6011c203808308c636fc0288d4d09c633e40ca8061005e10843c19083015a00346fd408d81660bdc03d8421011a37bc02f8dd71bc211446e6845d19f201840598d4d032a020c6df84e3001b1c8425d800c8167017c6eb807b011a37bc22e8cf908a237340418dbf1bc217fc210837d070e37ec8ad880921be1b6c6fe80b304421c9417e40b380f6017c6eb8de108a2373422e8cf90842020c6df8dfb22b6202486f86db1bfa203c84b84e10ac2155c27c86cf026236bc0bc82430a6a367c28482ec811b08240418dbf00f6017c6eb81bf0aba155c2b081c1016633e42298de11b9a065c6fd84f909c21164098808d034200b46b38f071ee5116602f8dd700f602cc67c8de1032e020c6df84531b9a184c2f78209084206fc1be8387038206f46a6803f053a202486f806b1ace01c401685cf04420bf40d2835902d9065e03d805f1bae02cc67c84531b9a37840418dbf0bde10848628daf05ee35340cb82450a0e14246cf8dfd05db0cc46b340b38c6e02cc6e683e7203e36e2059c083010a18dc03d840708c5020e02f8dd7010603b468b408380be375c03d844b1b9a116467c806108ae37bc3098de1084206fc2ae85570ac207040418d852152015430580b31a9a36e4127807900fa36bc6988d670a321a0428484b71bf613f427289628167020c6c2860b00aa017c6eb807b08b233e422b8def049e08841768dae8107017c6eb807b08b233e422b903a80f7252478880831a6201ec03780b281073c444a480831ace01c403f80b28107017c6eb80830e0303bc67c40839ff604ec4a480cf010a020c6fc8dbf00be375c6dc86250d861c027fdcf111292020403980b39b9a02cc67c4df9837a0c5c6fc8cf9087e37827b5c5ff03f537e64a480751b9a10946f04949929237bc02f8dd7037a03bc67c8317089237824a4c05f1bae03bc67c909f1b9a06f418b80b38866378202fc05f1a2e03ac05945159bf61c846fe40b39ed625246988cf900b602cc6c280351b9a10bc7fd8daf1bf243dc11f824d103e367c6f787870c4e14540438d67031637826fcc6190c3e186c6fc8d9f1bfa0a841944ffb9ff633e280fc1bf0382082c040802c9ff702cc80f4f6b99f202cc6fbcd85047e09341248d9f1bde3c9c6d7494980be039468b40b380be345c256827b009a158c0dd85570382033401e84a080bf25246988f6b00be111c6cf405f9bee33e402f82251ff600c44a48d31048636e46d786cf1a9a02cc03d80771b9a359c0be80870f02437c40387251bf902ce7fd86cf1a9a17fc6fb8cf9006206fc0e090a91b7e11fc0e2818f010e1e0c841878b015a02cc6fd826105dd3fee6fb8cf91b0a3fec81dc24d1bdd111e14f84469ff725246988ffb083e367a7fdcd851bee08fc67c4f6b9bee3fec67c4df79292039c6984ca3837e07047b549499bee33e425685630aae02a4253894900ea37346518dbf00ea37340de808b062e1ef42168dee994711fc211808b194525266fb8cf9095a158c2ab80a9094e06fc0dd81c1207e36fc23f8949207540fe0548389037e0df40dd81c11ede42a446e8949050e02ac484503b92962afc0168045038a353280fc2491b093c9e24c86270aba15840408f269ff711146f04df7810a033c05484ad01e137c60dd81bd1b8e2aa452681eb131d371e6e38b2703ca27f26e3c1f103ce26a26dccd9f048e37ba071c01101c5183e0f48b24888f07040de844681af07040de8db901ae0a7c223c07901c5035e2ab855d0d8236e42db86bf0d6e1a7c15882ad01ce37c46e385630376155c06b8d151bee36742d6823f1b06181410f805500a2128c6de8d4b08fe071456240d7888e091c1268da11a1a35c4307860505de087c6d180550bda035c6c94df199ee33cc0e081bd19ea110c18b846500f6038a6ecc2410001371e6ea82471b2d36e636086b70aba155c35f80f11be237542db8d2b1bb20ab47fd8d97041601cc7e88f6f217a371c6dc85d7084e40327fdc1bd207537c615680f10d6e157435f8557037a16dc7fd8f71205640fc03a8d29203e37c42168dcf051a36526f8cd9d051a37c2694cd2f085a34a281fc1bd1ede40d647a892503de255a815c1bd205640d481b903b851a407a81bcd2f0872349a81acdf108723702815cd9d0872364a80fcafb179a07bc5f0500d837e07040de8317012202540168ec9837606f47644f71837e06ec0e081bd062e022c0488095119600b4764c8dd1d9222ec0f288f09d9307c476448cb837a3dc449381f111953fee0de820b00e63f4485e8f6f1e3e02447a34fd1810242e2400c7cb10013ece2ae85610b8f020431985c69f1f05fc28d4f8b9b1209346f84f5b803e00843108f5a9f13) (ReplayFast.packedGroup 6 0x6f403e83311e6900ce1268d7f008601bc02f8067011634f40ca84490066004402788551a123e2c0f08fb31af500ce02e824d1afe010c037805f00ce022c69e819500660f9422485630aba155c2b0901f1ed2184c888806a8117180c1f28d7f0892082c2b181bf0aba155c2b081c100a6407c0168f6900fa184c6ac818b0a1201ac40d9097214e39ac202849708c9019e1268d7f089201bc2ae85610b8e06f47a4405f80860bdc033805f0115019e676806719ed0bde302808304fa014417b821c8603138c08842f786fa0e1c37582fc85db09f47a840998e8a1a9c66a4075813233a4675823d19d901be03a806f19ed0a163b991ae847334bc1268d20834f18b41509166834b35941268d5881e707b406bc1e5159d02ce0c18d04815b010c6738cf10aba15840de832919fe14840794099813209241218d708133364411f8d74811736b41268d7480bf093c02f407580ea367411f8d8280eb091c1268d7080df33ac1208ce880cf092c1278ce880bf33dc1248d82808706f403a83170086011410580731ede423c6db40458d7e189c7c14043837a01d418b80ad008a010c02f806705d601bc6ca8d9b085610946cb8f231b2501be2ae8045015a010c02f806700ea0bac0de83170ac6155c2b0823d1ed201bc215842500023c8c6bc4075815a0114021855d0aae01d402f80670d7e117422d85b30ac6155c07580950116128c04c407580e61084059855d0aae03bc03a40b38086035a056c043037a02b410580731ede02cc0d28317034e03bc22f41a787ce024480f41a59b5a01cc1058f6f1b4a10f46d540d787060df41ef40b380e615742ab85f90d7e189c8588647084211746d485b31b5616a44ac82ab201902b602180ad01ce3492056c043008a017c6d680b300e2033c6c88563071206ec1c1855701de03ac68780d7015a0a9c6d8828d12262d8c53a8f6f0156128c5ed40d7837e070415482af01ae36c41468df1122a244c047802c81af1afc19140b38086011402f8dad0bf215742ab8d5d03ae03bc059880b015a108404582af00e902ce0678d9107120e0c0de82a71b620a3457d40ad81d603bc2fc880b0d6a116c86c408d8c0a0a1410f40758b6606ec806807500f701ec0f381ef11d101ee46b81e9126501d60dd81bd11e6233c0fa88fe80df01146bf40679b0608f46ce405f80be092c1228d7080bf35d41208d90808715742b081bd00860694033805f041605fc7b7851b00de025440a8f4680df189c1af915280bf010c0d2855d0ac2017c0378f5d08a901be033805f07ce328c021807500f601bc0de809501de0c5c21b843d1ba901ee0338043034a069c2ae85570ac2180c024844f0a3e3c7c27e841d0e46146a03ac2f71afd01be0568d9280bf039c033804300be02540478f1f0d7e3e0a02fc043012a010c0d2855d0ac2146403381bf038206f402f83171b6e3c8c854800901660bdc21582ec80cf0224021405f837a36746ca8d9b08620c5a021c043037e06f4022805f1ab201c40b7816d065603ac28183051b1a3424033829f1b0603bc000806f0c9a01d43158d7f08860c5c22786931af21d0c8b0889880eb15742b0851680df157403881bd037e05b419385570b6600041c4838306ba3b240738f6f054e40ac7b8406786ba035a02fc06701d601ec02f406780860e240dd8383037a01bc03980711a3e356c1208d651eb635a4153828d15f627440f28a7480bf010c2ae8561053e017c03380750656023428b40998842024425b84bb0cf20abc465900c811b010c14f805f00ce01d419380eb008a06f417b808d0132025c18b80ef00920bb421b80ac8133090468a82f70ac606ec2ae8557037a114c22784a30b660bb4056847f0b522b1459e81e5143902366ce8099082602346d0864d07ee1a4a04cc1bd062e03bc2218d96811b34342b1855d0aae114c22784a31b2e16cc6c9847f0d4a330a03ac55d0ac235941208f8f1ab5019e0df855d0ac206f40b68d650482356c0bf84090a41017e07581bf037a05bc6b28d050482356c11c817f1ad235b430b908904163dbc6af81bd1ac2109c18b805f013242f468f828900cd017e0488f1e808b011c041404380ea010c02285d30b96017c03dc2b301ad017e0088049037a024418b8647212a36da022c07500be15742ab85b50086011402485630aae06f4048831701de039c251807b06760c040468d4486771afc2fc8678811b05ec0dd81bd1a2602346954301837a40dc0eb89af095e269a175c6bf0bf20baa03dc18702f6352202fc0750092024415782a90562017c180813b07060e1c0de87270e461bac03d836886030df42ab873c80f70cf43198f4680bf01d402280470092004409d837d07060e1c85e8f8308b218041808369067a1c5c19d805f00f5116600b801906fa155c7b185e680eb03bc04180e700ea025c0758f1f096e11646f844bb837e07047bf4459827615742b081bd05560acc15790bd053e12ec86c8f6f089e1464004845903ae23d225dc37d0aae19e4300873c896f06fc0e085dd0bbe00b222ccd2f0482348a03ac0e7010603bc045829f00ea01cc09d855d0aae15840de85190b66002417683171a52075c17b81870b5226ba17bcddf0482366a176cd970482375214fc37d0aae065e393873c826318a434b408d838a3c9202fc5610aae13ec2ae813b0a32023405680b300be))) (q (q (ReplayFast.packedGroup 6 0x4410e914d22a60d646998de51b9e37fc6a88dc11b62016c0cf8f56806700cc041801105d900ce3138045088e00bc01983310e4a00d4040881d081100d621080430ac615742ab85610116018c1248d211e16019a019c67b0d7e01142108447005e010c2b1855d0706155c2b0875b006635fc6908d8d00b600d428b808b1ed23424283809b199a333c33e917e806b36341c1855d0cf61d6c3138561037a0f9c04084092116407c28d81611e1a3c2c51587451b1d00ce1c1855d0cf61d6c35f8627008a00bc2b081bd049200cc1f3808108121144845901f0a3605847868db31b5202646da4033805e09240228421088e010c0df855d0ac206f428b808b006601f424c816f1a4a369c6878179050500ce0218045011615842ae8517005e09241c1867b0eb600cc210844700c600d46e48dd11ac2374c285818b0e8a31941af8a38806b00bc223804508420924021808b00c61c9c01980351a6e34e468f8d350e8a1b243824035811600d4210806b00b1022e0dd81c1050203b4230804f093e0332035c40d103244c403081bb0aba155c2da80b3013603cc069405988420342019c0450842189c223802f060a10248a98235002201f4150808300b2017c0198de91b1a34dc6b68dd1031600d4068403386fa155c01940679ed20a0c68440639aba34946d38dab1a1e062c141405f9b1237fc12487251b6101662ae83050812189c11a82a122a60044041807d00b20114210802f0bf20e0c37b875b00be37946c48d691b9e062c36d80352221017e313830522a601f402c80210812017c3a286f91ade185c37b830b1ba60f8c40388171b6a189c10583870ac21c9c36a8d8f1c06179c10085f50c92449202fc55d0ac21464031805f1b92142c66740638aba158428c8d631ac2141c667405f8a1a333a017c5f900860e1c2b0802f0416111c022862719c6108402f872509321c9c67f8ce70daa34040318067060a10248a9823519e200847ad82890c36201c2f38cfb103219243a288750d05019e021805f0e4a33fc017872719fa1b241c1855d0eae340424c8ce70ac2146c022842119ea019c0408f5b19e233ec3a2870480bf00bc31380450842010c67a85630aba0e0c2ab856119da017c673807d066245348a98cff0eb633ec182861700ce140c28b83e7089a114480f8cef19e64554672804b19c2128c680847f0e8a32f2033c627211633c4283914d19f6333c3a28d0080bf010c676802f0c4e33d41be855d070e158409d805f060a0d0c185840922a633fc678851900221c84284808305f6307a02fc13b005e010c67a855d0ac2017c2048cf10a32142462c405f82760df41c18557070e0cdc019c7210e7900be0218cf50706155c1c3856119d600bc673803319ca060402f8ced00ea0ccc0d7823d060e020c01f8f0f09f6138c4f8405f99ce339467a818119d615741c183870ac21c9428d833d19fe0c3c28581ab13e500ce021802f19ce33ac67a855d07060e1c2b0805f00ea1c9428d833d19fe0c3c2858c58805f010c6758033005e01d402fc051010500be0218cf5037e06f439286cf034633fc674861d00be0c140338cef119200bc020801102de140c39380d919f9019e0df81bb00a60d64097405f8aba15840de812b02e201fc28b403380860df42ab8033007e065c03a403f80aa020a019c04319ca33d4677802f00661c9c03a808300221c846768ceb037e0e0c1c381bd066a33fc0bb83090c3a140c8aa4033805e010c67a8ce509c600fc67e85f321ce203c44280330e4a33fc36486d88067010c1be838700ea0bf413e8796805f010c67a8421084a0bac678400f801a010c0df81bd00be00cc1088605010609f4028804d05de00440178055043a0b1c00780671e1e33dc67a8ce519fa17bc21e829d09c6203c3cf9097110a043c8d78ce70d9233fc195816d02ee05e4850406780ce01ac6a58d151be636f40ca84e30be604443c4406b848e3cfc6868d411b46364c8ad81950601019e6ef82471b35003e00680330c0a09f410e82c700be0bbc041805500a213fc0178011009a0844021855d07061584033844702fe21543ad851b00d602b40078d2f1a5a347469a8d271e7e022c8ad40ad9aca357c69d8d631ada35ac2f7878909c61b248cf400f80b6003c6ef8dbb1a92379c79f817d0e063d4a007c00f0a1637d46e28d570bde1e24045c86f021d003e0da81bb037a003c1028207121a238c47c8973072e076439a836a801f022c6ab800f1a35022e02d84ff037a022c6a58d551a86340c79f861122b6138406c83e10136204c5a681430ee9022e0078d151a32344479f915b0d920a12007c18b00b6026c0078dbd1b863cfc8c390bf010d01ae2ae85610a3600bc7878cf519ca33846738ce319fe0f8408784e301ea026c031850b0f3a258c3b4403380be010c037803319ee111c671806b19ea019c673817f19fe142c2ae85610a36082c0df81c1037a075c0c389ad11f606ac016835f00a6424c2048f43062d01ae02f804300de00cc67b844719c633d40338ce7010233c47c4861323320a24056403380be010c0378067034a00cc6ef806b0102372c21980790472360c01a818b01a23e2c35b81a680d7017c021806f00ce06940198d83006a377c0c5805d0aba15840bf8df50a3601ac3c08087084210cc40a8dca80d7437c36d90891b95019e0df855d0ac2) (ReplayFast.packedGroup 6 0x6e4529490d8afe13e2064c585023a032247fd05102e90b2637788948533094c164423b836e0a6411d81c691f70ee4381486d820a21b247cc213176123be3b8889d0e7523a638b816e91c719f4129888691af0e744274879871a0b8229ec8791841032606481ce8517411439a853d051523460848bd68edf094c1c9876e9197168c2b248c991163c0c09a42cf8f8e1dbc1678266811b0e9c04647058e0a289a457c3a71ec522661d3838a80af0fec02b488f868a0c5243cc34118b521d615c82de87eb0ee438186fb0282442218cc3b907ea0c62049c73101261cca437c5d90bbe1a4a381c5910e0521b60848ad4909f15fc427486782820a5a42ac66d0e7120c61d683b318cd20763de80828ff71fec1ba47bd8b061ef240ac6e90e59201e32c86d70e811fde32c8a848f7b19cc3d9c6e70e7102ee2c190c90e7a199433980ba8f3f133c274479d8dd21ce2368c67b20a50b2e1e486d084770b4c165823b04c90a661c982988f131f7c1ba42a3859a0992051c2a301450b261da867d0b2220ea14cc7a70f5a0a6c3e583730592099214bc3b90df644240ba40799dca056403c80d2814f0a640534293852e0dc414947858e2e058416b8fd10a391e0626891268eeb188c38f4773849a3f323b4c7ab0fbe0b723adc75b17ea0d34620475b86860d1c6024279874609e41ef474f874612323a4c38f04cd0a76347829c8e370e8c30287408e330bf402882fa8c13181439d42f987461bd42bf8740808f182402382f88613175c314830900591c561228e328e0b050409e8b548c130be4304821e8e071bec3a7416782ce058c01642f18b06148213cc2f11d39028e05182788d4b161c0dd8cb50d4a193482947018b06432433286a48bdf0f242f746f98c121e1417c46f387963ae2304c2f90c120bf2378c5911995181617d860506d51bb63f8848a821f0ef43e8810e85170ed482287bf05160a6a370c6450e651b6e1de867d052912862be84a08da3167c0b581e28d9f0ed41de8c6680f301e419b46c99c52386c1258e2e8d4f1a243aa42f185e2222a116c15d04591a9607990530b4218a425d468b87860f7a343c39f0de619d439d4683803642aa1c3c4d70e121b841c34681884e392a33bc1df00ee41222d9c5b31c6501e631880788c93227c0ba463389b61592313cf9d1c660924798461d89b63c1230dcca7166a1d5230bc07322a50c361e7830c8c271c44079461189c23f02305c59103b117d629390628bdf1c5c0b583368b8f004485545bf966a08dc855807d0a3916ce71382411cc5158e2ae87568ac3168482980f303be412433d86f70276033c82b45478dd63a7229ec5470e95089611283388a430e8c430451f874612da28ac391071e299a286c66f01a10a2e14587488a171bbc09382fe861b1a44347830c8a0f1c44891873c89c71964135406ba0a61a1403544bba0ca04e225bc66d219110560af84150a3912961f78488893b083c19144998aa222ba03cc0792179124612c838a84330e7c10c86ed05f5043e08782908017055c005430b84a60c2a22ec15109a90a2e1b9828b0625085e10b812305fd11663e587ac88a7168438e444f823204a4016444b807a13fa223d153054d107603e90bc87ef0d1c62d43e38ba2173c1c2837b04b60bf417d805107c3045401643bb83be16ec0b9438993ea318c09f8b1e870f0afc36a436b85f60bf4028821e867b25d44bb85e686470af4016430d873e417483682bf0bcd0a062be83f9050213e2185ceab0f4d0a1638d82848613096c153418da0da06341c54307875e0eb45e3430187ca0f9c22f42f79bb23e92177c04f08090bb6011817285d31b442f342a181e604c4829429f8b420f443ad429d8d22179a142c7190bcd05f62c0817c85070f3415341a78742069a140c55f094108e609384fe840b1c2c10242078e161c542f342058d0e1a2c2f34201877a223a07ac75f01e9078629e8cac83b30ef46be410d8b1604320ebc4d117b107262fe85be828f03f40a34175877205d2068c3a301a1070621f915a836b0e943d941a78b02219a0d2c5791981068e1e1886c80c70ba4031405f8c0e017a01ec0550079067e1ce83ba832f116c3de4081810220520cac0550de106061e18ed882ff166c2da417da082074c04e811a82eb164441841438b3205d2095c0c1141104460618c46821f41143a687490a8e0c3414d410d8a46418a07ac3b3111d03ce2d083d10ead03662a885590dde341a069c15907920cca068c6eb0e7502ce1ce83c3147502b6387872c813316140e9408d8cee4322045c3cf0d1a1d52041c70d22c501ae1e885a120a61d5c344916280cf124424e856480cb012c0e4916d0949018e07c86a880bf014c086405b88b621e202cc4c30c8d0116039863100c9010e48b88ef03d2234201fc02121f500d60fa81ef12fd00ce0f48988805f112c797400f809a0232006c00d0086003c0178033053e01d2019c37d0aae1cf42fc827d0dd60872017c02f0066016401f803501023c9c6d8824905da362201fc059006600bc37b87250e42017c041827d00223c2201ac03300b2373c0218045011637942b184470aae15742b08d33084200bc01a8f4d1b1200fc124818b1eca36c202cc62710aa0a84010807d1ebe08d201fc05b1bfe44448a740358bf2189c0228421088e158c2ae85570ac2020c13e8051007e)) (q (ReplayFast.packedGroup 6 0xb1c17982e704e21b741c586c7065e1c7c1e7875107a23f54172840d1d7d010671f80371e2a3bc2007c5fd0e421c947e586111f823f5c0328623001e07fc7e4400f8be6010428184551f8a142478c83311f3a0fc4007881687e311540368fc4808301042d48532808317cc424800fa1060fc4873847d08fe01047e98e89001e3d122ffc61f21e517f63928fc11f96188c2108aba8bd33f0c2128fba8b8b3fac212900480cb019447c8d1f0bfa17e432085ff0c861c943908cb501a21e7440e87bd0e7215e42e285e90fca20344b7834d17ed25be5478c19015612c41f7865b1d1a03b47f3480d896a1d8c2968d11202e3df4689826301da03bc70247e58fca2a2c60b8c27015612c432d87631d3e03b481047e5869a084c79e8f450cb61d8c65f45e98bd2298c0fa8ba88bd317a45cc8b6f0ec614b41a68fca8bd30fbc2f4834d16e61d8c32fc52d1fed17a61f784b1099a3eea2e2c5c516d62e1c5c58b830a5a0fbc7f98fbd05aa3d2a2e2c5c51802324463d82130cb634622e2c5c50cb62ff463f8213096a39f22e2c5c507de2ff463f82130a5a3de22e2cfef1e9e14b44d7406591f2347c2fc85ff0c861c842e28cb501a21e7440e873b0f7a2a945fd8c6f170231ac08582130156196c77080651cfd171639087250c8617fc2fc85fd11f22db42f4834d0b8a197c5d58213103a1ce42bc8b928cbf1c8439285e90c8617fc2fc85fd11f22db42e2879d0e7215e465745c5869a1d8c7e58fd71f823f4c7a286110082084c4b7880d101e1f9444286d90b8a197c25984831a2e03b47444bf784262eaa5eac3d103bd2db65b6876301a218546074bab9e823ccc2708f3896db03443ce881d0f7a30345b68c0b0cb634425cacbd5114d18463088fd69577109421f8aba91f31c8439285f90c8617fc32085fd1a3e23e255dce3f08363f1247cccb501a21e7440e873b0f7a1ce42bc88f9193a32046038b8d18ea324c1f782130a5a3d2a47cc8f9157630446588b95194a0d34085821301563b540328e7291f323e41a68347186230a45fb8d250a5a1c447fb8b9b8ec230d247ccb9b1756348c47c852d18512eae7a08f451e6613842d58cda97373ef479c8d2504262eac1f78b9a9a4b30a41f78c1a91f323e46184d23842623e42968baa9a4338d42708e3c9a3f17e43908d0c9a3b08f47154d1b8abe155427c4d119a2240f22d3c5a7000134667bc85ab1f19345e000902505aa3f2268ac0810e2e1022689cf7d04923f2a688d02d09c23ff2687c57509f215642da4d0d873a1cea433c2b910cd225615d8357112933ee3758cfa854b1e7415280f29a1319b43ce4d07873a12da682c34107b5340e1e787549a03084c00048cf8cca14da3fcc73504a61fe40ec46a587521a9240ec3a710391bc62c686f08d170e6c345445d822e1172443c3b5110d20ee1dc883a87db0e4c757407780ee0fb245ac3b9177d22c645888cf03e622d2458c1e903da22c2524c3b3075e0eb45e448f383da23ca307ccef0c1e391421c8e5c928726840f98a46889705848cb4127824e1bbc225850a80f7169403d48f19e6e292423348cd919a23c24a0c9651286148c4a0450b86ca142a4b2c5290a5a2592034c20b00d10af608a82bc80f701ec47981f5119d31c62c6858f0b162d6224fc52318e10bbe24f82ee99ff33bc678ce4519e2397267ec55f0aaa13f267dc3a30e8133e61bf837705f533de08f81b299eb161c3a0444f889e4102677ccef1fda10a48034cf399de3914678c4271c9933be21a84411fb533b62b5856918f50af626c82bc99d708cc1fe86cb0c0e0bfa674cce913fe14ac6474ce98a5e148c5004ac18ada15ac2b48ac0929b15ac2b4894c8a0302fc01642bd857a1402478c8f103d22352466c1ef03ea2332524cf7508090f8602583e08c1f3ffc80784351ca900d601a860f154d00d60f781f5149500ce01a8033006a268c0f98a48806b07dc01a403383da00ca364c60307f90bbe30182ee88230aec208424599d209146758241049a1b22122cce9049e09143644ceb9c3a091c7904ce999d233ac11e82490d9133ae7cc823f1c7533a679d8f2b0486388a673cce719d209041268e2c99d338841238f2899cf3ddc72e823f1f5133960ad851886470e840dd906d06460e2a04cc0c301310c4e1d6831294170ed450542ed8002403c1208fa28037006c1764ce38b0206d2670c01d002204da369c3d10da51e762bf879c9987196c45f4cad9d3a39e465a4ca38c0219e2632c7c704cd238e1dc83930e6a238a5edc67d14192f6601e889d1763447c1f947f78aae1fdc0064a3b95da07944e046e38afe1b8c39e4a1d947a2d6c0f28ae0942b0ae43b749af84263012382c5f90c021caa1c4c7050711075e2c081d692ef03f41c544e780460b0427349758b0213ea4b9c3d103760ea483686a4865b031c08e81cc86570f443098c4d02e503f619680fc84e703cc1cd868b07a216840ef832b0cee08ac82981bb01fa0e2c0518273039a313485642e9a0ca0ba42b242c5858a0e2a40ec6750fab1b9c39d47018ee2227439c46d3837a41b438042a58cca207207ec0fd05490b4e61389e30a4e30b2152c6d305890a5615c8395036e094c1da8295054a1f4c3ea853f0f521f1c3f581c704ca0b4c18a470387721bec3819107141508c6118833892c7213c464482d872a15c44164949836e) (ReplayFast.packedGroup 6 0x1aec35f90b103f6098c03341fb9d22108c745419787ce0f9476d414b82963f8c213900e829710b42118fec80db10842eb85cf07ce0f94036814b03f606266778433089210fc7ee414b831201b40a5818900da1b0c1f383e5032e072621284311c8d070637481c882971b0c0e0406d80da052a0e0c3e707ca33c20c4c1890381075e24d907283930f941f5890c8383173c2eb842107ca0f9c67986471cb906be4b589690eba25b20c4c5cf0bae10841f381af084a06220d7c3e507ce10842eb85cf1c82391421886471c8d06864b289710a4a25a204dc59d0135000e1f283eb126622f4294852d0b5624bc4958003224e075c03d41979c82062e21e8e4e831310f43238e4e82970f9c1f2814b1c8a39342118e5482970f9c1f2814b085e10ec7ed414b87ce0f947f184291ffd05261f383e50c8a025423140d5879a4122036c06d07ce0f9406a411188821a0206ac0b11c8210ac72140b1886e1094725406d887e01b204dc3e707d63e02043c09508c102163d5883709d101ce4a584b312b901b61f383e5088a10cc7ec40679f5640a4763828d122901760f681e9132d016e2e485d30cf1016637a889480ab15e401d40498c8a0c02022c7450d4225f2020c033105200fe01f81eb03ca2aba01fcb2d03e2294a01dc39d0e7900e63b08e76805f0e6c0e64005874615e443040038842019439086230c8e001400c8011002e00bc02980490006345485e91530072081c35e86b904ba14dc32b8cfd0d45000e0018005005e01243928055006d00e601c803b201210bc80b403b8866111480240399cbe396c2158e52806f189c1218036805f00140088623084200bc84a8031806240147f08437201100be0328623084207ea002c0650c4610843238005005e1b0c01c8e491cbe10dc72d40398072111421f8fea80733fdc21d9016805f188c0018005005e00e472f90090b82090c7d640398842188c002802f007211143118003039240142e082431f4d00e60328403080215f431180031ca6170471981c905d600fc0208037847a389a017c02f006e10ac21981c91cb500de0178e5f085e072480b402f805e397c2148ff6805f10942198e48800b01943118005005e07fc018c0311fee108c80b4031880e10ac2e2402f800a0194311802f1fc2402421b81ff0b8900be31184210835001603286230842191c20184010afa001407584c3056200bc35f803e805f01943118647000618ec017823d00623e82017c05b1ecd00160758004801f08f47d640058842019420084710c46191c34f80030e4200148188e9910161afc817902d0c9617c4007865d10e21ddc0178f7d056218ea017c03b05aa0852007c26104c618ec7be4005884210ac00280650802100c2be83e50c46191c392872100e2025c261811103423a5c0178ef5111233f40e284d3094e198c338812711a500160028f1b0a1201946ee84010806188c3238003006e0004022800f1f4d00de11e8fa7006301cc15681fc805f0b1c1108d16801f101c2be80e710161afc1568ec52046129c146855b146a2f7a002c0650802188c02c400380ca1c943118fcb001e000c2108647000a10040178e3f00b63f1421584c31f9100be311844503923f22002cfcb0022012471f844508663f2484f8fc48007003c39287211fae3f2c0328623000638fc22d8039000a3c64038819708e2116c0248647012e1a7c26181791f9216a429c84bd0f46212a002c725001e000c71f805b1f8a01947e587211fae116c01c819708e201241f286230a12191c34f800500e63e742ff88190f46130c25c8fc8800b025c0bc84df0c3e18647ce8fd50416185c10281fc80071c947e580371e32062c02e80031d1200c404387251f9600dc78c802f1f8a142402e919a80071c947e580371e3200bc7e2850900ba062c007806d1d7e102c40c881b103e44c48968787010e000c00280d50296019c1448305166a3e72036c725001e019c20f8f9c80cf08fc0208f44805f1c940078721010a00dc7e58f190316113403685eb08e20174032862300ce3f240a4802f03123a247e98ebf0062026c04387830f1602c41318f6b1e89019e31187210e4a01940078037089a02147e58f19031601b42f584ad035e100c6da80670926070427a4067801e019422687210e4a021401b8fcb1e32062c03684030c4617ac0d784f30afa36d401f80670383144420b403f80ca188c253886b0f7611ac384803e835f02147e58f19031601b4201857d208e105a036cfd700a6015417f81af1de23d1416d89dc80731374272840300a63bc201bc00f0e4a00dc7e2844d0a2500de00787250e423f5c7e5806506623e7401b84dd09ca3bc40298405080611c422b8fc91f9616a42de40378e4a0cc47ce803710a2211a01bc72506623e7400787251f9600e40308036808309ec01e4037833614e42d48fc90cfe3a240188086801f1c947e08fcb0e423f5c0078e3f0382204c3c380370bfa010478c818b00ba021a020c72500823f047e587211fae003c71f81c11012437c2fe806d21861182036c5131f8a0cc40368f9c8083019431186c30c8e1c947e08fcb0e423f5c0078e3f0382203c84b880921be17f4308806508a23f1402085ff0a6a3e740c583311e31010671f80610382204c3c3880f110a202486f85f31b6a188c28185091e320cc47ce823f1e8a01040288221043e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205409b416182c20b5a25cc1f5118d128e0f488c6893b06ec1d4906c89270a34489448591d20cd2241c2b9111d11fe386870707b21e7223ec66108fa1d642a8855b0e7e0dec32b447d86ee0e0439f85550cad118e14290b488bf28a42598a168163062430780b1047307247204233847208cc285445b890e152427444578b36217a22ac25d119d11461e680e103b5113e38686911a05113609c8756888b13640b2851a88870fbc242443b8b3a1d4a21bc587196a3a742118ca2813b131c2dc404b8e7a15442ab875720da020a001c09d0096000a217d049085b0ddc0e9442b87461bac3044423874e22bc40e873f0cce0b9a09cc6290e7e193409c41438e22050a210c84f0f3a0de41bb90990eaa1a241ec440787a216ea201c85710210fc60a9815d012d0bbe02782ef080a181c3a040a18c9e02842374003800617da152c00305490fae001844e87d3000c24e432380060c8a1f3c0030dc50f8600183e082cf000c0b3400b8006002a05dc00301750a76001829c861b000c186418d80060632035c00300d50a16001828482fb000c0be40838006020a103c003040d05a60018168824b000c09243e5800639ea1ecc0031dfd0cae00186e48237000c08d4077800601da17bc00321f904e6001813885cf000c2f3402d800600b2172c59d0e1e1d4a102c4970f41018603084330f4907f60108a3b14cd05263b787fe828f333c5ef867d199903ee07d85bb06ee4102032c62300ca191a090c21304d1025e00180b70a0101ee00180bd110501ce7678e0f02f6385a01ccce91922325c2938a028043008452081f3133500860f481ed130100661c68e6e8007025c4ac801907b2000a00cc00300f60cac0a3820512aa01cc0a3807b0032000c2eb802112c200e40ba86f712420d7c772815901c242f419c407380f60b940908b61114a1fd40fe8147003225340a480730b5e148c4a941fd828e01ec102801905ca04845b0894d03fa25042d742e58006025c203895884c70384772421f906e2092090c121028d07f625682e707d1075e25a800703b106be2cf80d4828f025c0a389588007000c4934147800623140fb892681370f2c3ac4003855e000a043c5a1219500c61aa884c804f16340ec4003800600c404b802712b1000e2ee85cf0566161c1728587150a075c001406d8b6608fc1268fb080d3051c1c54049849e092c7134045877a1fe2018c00301da03bc2e7839d20e60d9c54b837f036600c4375836a80570f143aa400387ce0f9403680870006025c4ac8ea5004f23140f988de803316344b04003812e256402283e9008a175c2e781af0bba173c00182b30cf1000e00190190b9e00ac0108019004e0aac034821f05ed000e0fe8045013619643628003009107f602285d70b9e06be15986468093241449c865b128d01161f283e708be025c4ac83f1009201ec1f283e708c218ec00085dd0b9e19e404d83eb11ae2a140688d0d03fa154439081af0a2e100c29190112026011480a41fd80320f940138cb5204203340fe82631d2d106e32d820087e3025c4ac82b300e5098e13189068137026c04b8958865f0ea41f8409b81360cbc2ee85d7055a1a72201c91d0426243a1f4c94b095e24fa195c76112c1035607080d485cf0fa41f282e6813717742eb809b0d250b9e2c282e68137025c4ac807b8056008403d809b0b420caa13dc0e10455026e03d809b04f63b5c45e427b83ee23ca04dc32f00f60f14626802b004205bc04d85dd0056178401388b103760e6c15583df055e0d8c12f82c4813717742eb871122420d7487a833880f7000c20d8317065e0f9c1f2809508c212fc04d827b00f5026e04d85dd0bae00ac0108367055606c434b840288370cbc11585dd0bae0384206c69720a509ee2ee85cf04f5102e21a8e42880744840bb432f88060cbc203c1f511bd100e19785e50d4a0f62195c32b17a90fc62a3896287b307bc47b4333874e1cfa198c3d118990cbe159892684731bbc11c42d5813209ee51182d48243048413d43018cde32d217ec66d196908161f383eb04090bce1d3866f0e750bae1d3888c85cf030c25142e58cf22a12018c02b003200c216dc78905b90b5633c8cb484f70f941f5897484e30f4476c42618b0a214a110c6eb042b0e8c17e42058b3e33920ffc095036507f67f584831d2d07061e0833283430f0c24641978b1a00e2003c0070b5d025e2dc84c700db24fc001c1970005019e1e186cc8063070409b400380ce0f9c00181ff084a10f421b9000800700c4033806d0842175c2e780210032025c323817918e60acc001403180da03bc03381fd087a0f9c212843720020f9401881a107b23f0a0fec3e707ca00c403381ff03420f640fe41a180320084036842100ce0f9c1f284f721661c9c392851d09fe16e40d041ff87ce0f940ff8fdd08863f620ffc43108563f920fec3e707ca17a42158fb883f70f3476c414b8aa24102033c06d07ce0f94033814b1fb607ec80340678032173c033821f0842175c158864680cf108403685d70b9e0f9c1f280671fb607f4803864701de03ac35f900918e63ffc74783f30b5a11fc4a841fd87ce019c1f28fdb00da07ee21c80ef1ffd019e03683e500ce052e077814a80cf10842eb85cf0c8e019c158890a832f03bc03640678842173c2eb864700da03bc036802107ca065c15680e701d6) (ReplayFast.packedGroup 6 0x4be097819104163e940c8812f04163ed42d68282825f14240c88043055a177c2ec820b030e033c28880ef04561a7409781c1122504be0c88187019e144402182ad0bbe1764284822b0d3a03ac2858493047a090474d8fcf206608342d68cb5025e13dc47380ab129d061e284819100860acc15685df0bb2082427080ef01ce03ac7618eb5045641cc109823d0d3a3af4106812f0b5a061c28088c689c3064402182b3055a09343618cb509c204bc27f80730b5a245c0698227124514460c88043049a1aec285823f1c0e124c732450b841608247968eb509263e1a126c20b04120932284c043056604bc81a450186ca247a27fc20b04123e94000823f1cb10936712824d1f5e08fc730424d849a090471844f780861afc2c187270e7113d635f8cb489e7084c17141918cb232d40c88043056604bc3ce80d100df01bc49488e103ea259a0c8c12f09e603ac839819089e7010c15989248323064446e449380860ab4249449787420262106c20b20723b2c2498fb4838340747d2828d1d85010e021812f041a177c2ec84f30382125a279c20d144640d413d82b4841b249410688dd03ea0a0e0978956841b04bc4ab8a2310de07bc47a82b504160834070828289cf094c36d442b86ca10aa272c3830aba1d6201bc0371f3a3d1411f8e3e89c3082c1048fb51f1a08fc734406d8416082435f806d0b663cc41238f8489bf0e4c443403d807a014427f44c5873a02ea25ecca7166a1d4a0a5c14b03bd12e62ed8678893b15c408584ea892b15fc374879d0cd2198439e872906f218f488082e688ff0ea467a444d8bf617e439c442d83ba076c2a8842c82e7005400881728873040c0e34433812a06c2210c47f0dd21082203c5a1080d06861cc81a0839310cc0e4411188720442222c34510cd009e3ae802682c30d7c0b043c18b3e1112018c3c1006101661d1805881431254050440f876a1582167c393059d08ee1cb823a877719dc1dd428b876a0a2a184c6310611043e39a810e837f06fc273429987260a621f5c59110750f761d083ea867b0ed45ed42c986ca0b2216ac44d219506b61e28c4c80df005c014806e832307d44ab4073881e061c45d4043873a0834107807312b60aac1e2839d05aa06444af85df0bb20f1434a81ad0416082409780430cfa3e447db823d07ba3f520c8c49d067a064449a839d035a0b5448081e911d5064619e85a5032212f426284b90752125a25cc33d0b4a12f425c84c58bbe1744106820f073a1bfc1e2804b07161c8c2b14191867a1d740c8839d035a0b5448181e911d90cf624e820f067a04bc498839d055606b443982d5122e248c4a487f720da0f144bc82af07ba244421588e3123d0cf62ef85d90ba2178c097833c893b12744ad44bd8bbe17640e0449d8bbe17643b1875f025e25e40e083d5097a127424b44bd87aa0ddc25cc2d5092d01be09b806e85ab177c2e882d489470d0415c887884531bac11441918946064449a44a38ec61d7449b412f800a04ba24dc35f0f0912162bc910281a7082c107835f01a5120e76c871e881f061c25c88ac860b160c42a419d8b1a1d320ccc73504a619f408741918ec225ea0c7c2cd0edd06162c381ce83070a6c3ed821305bd04fe113831080eb1cbc41740738fee0e2a037c06f036604bc039816d115901ce105820900ea05b446381e903ea22cc0ce88ba80df060c0c2812f0416083410782090e4e063c09f806f03220c141b4839d07160f0c03984a3116506460c881f3030e0d744914191918e22e40fa835d117504fe0978183030a1c9c0c788ad11ce04fc2978484831f082c10483670322339c473818f119906460858482830b04bc469891f030a07cc45b836703310616097891f036607cc45b4183825e06140c181910906231c45681e903ea103a241c3670906125e46688fd11cd120e1b38957090a148c0d5815b09051216709820b04123b7411f8eea890724b40fa88e4832306440d988c6832306440f481f50366103e45988bb035b06f40cec3c3073a41b20c8c1b31159060e0c28183036606140c1812f06ce06440cdc8d3123e06660fa89188323042c46e418f8a4606ac0ad88e48307060c45b4187830e07dc0f988d4830f239c0f88930830b04fc09785d1002e08240c381851c2a382c709852f09c2247c7088213080a02344884187841638340cd8eea830b066c11f8edc8307042c456416d82da064c0cd819d1c1d05b60b68e390322384a0b6c199031e3bba039c17b003e00a4039835d02d905ee0c3817b0306063c768417b830e384c0bd8e1880e7007c01481ad02da061c7678073030a38620c3c1930336061c704440da086439216bc0ef0b71070613d840c835b082c00f8029041e0f04242820b041e07020b7c6fb090504fe083810911a504be2bc812f075232d42dc81d3093632d42ef85d1144631cc33c412f835a0b5c09781e5118504be0148017035a04bc20782d703aa246c2bc801f115a238408484bd0b2e23940b7813f1da1103e2bc86e909fa125c20744bd8a62149c46c88e5098e44a224bc4970af2174400b86e909fa12f427f8559080213142d844978f3a1ba424b84fe897b177c2e8884f0f3a0e9c33c41ad85ae06b43cc84bc835b15e42cb817f198206b41b382d7097b24940f388dc85af15e40bf88f4835b176400b801f0052178c0bb871f035a)) (q (ReplayFast.packedGroup 6 0x17ae32d80f48bc7178c0f781f7135205942f185e983ee057e0fa898e82330e3c87240b18b3e04640af80bd016a10dc05881dc82bf167c08c8129085a02c421b815e8bc7178c2f3c9fd0bcb07b459345e382ca17864fe85df83e62aa203ac397036e0ae403a4129874204a40e641658b3e32d42c390731e06028407d8164885f07b4592432999021d7464142238cfa322a0afd0490702057c2174185a006406c2138fe8809b088c028804d0309078e50881e2864f126c2df42cb9fa20ca4193851c83c70b2c34181e28827104c31f87130c69171e0248e6283c70b2c2e381e28b832af42968ad8853f1c2414f42a58e761704396429f8e261c8c2f0423f853e38dc11f8f94853f092468e424f8bbe0a9414f42438486093c71f82471f39178628d873a847b3f1c11e8fa28bbf0a9471640b9804a02e484e45dd82ba124c01442dd85ba1dfc43145d99916175e3ae8c8c8ba330f461c83ef186d12561d983ad1645046e24a811a8b9f15b42b48aaa890f15b42b48aca8607056c2cf830288df0e9c3738486814b194c052846e8b97172c3ab840b82621d62127c24f0485044672b811108163f622e2c3b3077a22d22e1c5c313f20d044f345c386920d3c5fc45c18e12146a2dec67d1975057e2aa909c82ab004c09a8184818f057c0aa40b98172031a2ddc3ef18d916de2b4856b167116ce3918e9c84fb0d843a786eb01a209f467c45b1895e433a0aac15500490bfe38782ff0a39166e02882868b0b009c5144581804e12cc003457b804e0e341a0840c8973018c2e1847f0b9a12e22b1c0a111950496092808a803b007400881348ac3335c3ae8cd8863728e42978cd88047008c07c831a8a773a5c74987451d2914e61d3884e88fb1a3423e8c130aa2022c38687070a6a01bc3d94537903a020a29ac0831a050a8e3e3838d075e094c151876e818f031c01245178a2e32643ae8c9a8a672074829853301e5082640e8209115e04bc3868d028a671c1c09745318ec6333228dc6750cce00a228bc7630ec2337a289c6310e3d052e0a881130295144639680650e650cb61d2832c8a1719f400b45098f96141610982648a032a7c1a18a8c849f093c38a448d8ca60eea147c3c509190896112828e89ff0aec03c44fb942242ac03e906a85f7196445f426d8cb20bec108826c861b1a1c18684f98c52459c068403d84361dc401e44f7874e4332278c253110d13b638886f30ab20b0c89191210d121a1403787b300510b0e1618f60870f0e1c06886eb06ca01bc274c7130e59012e29080d107461bac2a985510cd21984025808306fe1b543a9868900dd138612686690cc213163898709005112ee32c879c8943016c8b344958c9e1cfa249c68508f9121e33a8740890b387c251448382ce076a0f1c59f0162078a22bd06709450bfe1728cb50c560ea417280bb00e6193410342ef80f641ca130c36505fd013e027910481930744623837906ee02f405a84568187098406185850192044c1774463823e0af4504807b02be02240d5445d874a26920b2c59f086e07740b2842e803f056c76c8edf06fe0ddc22e801f208202f42a98101086d117608e8113086d000e2cf8067078641cc445800303bd059605a80b0823313640b281191279057634482e482a7054c0ae807a88af117421b800b03b510b621b842c85df074c1bb843703b610bc0ab82ef001510de06f843688773b94137843781b60092211c26f079216040ed904902c6156c03d83d9084109be06f826e8843010c3b642ef8ab60f6202fc3a90b0e0bbc0c2805300be1014301847e842b0d6410a4273834209ca0d1c1a301d216e21fdc487043e13a21f8c077004a0fec27d4303a24e1464389830282ff15e40bf43e789da14ec27843e587461bac28342439f9a398c1218fb0842b0aec10a43e18afa1ba468d84f90942134c332802887bb15e43a043d980f6141484e432b822601ea187c38f07b503ee0dd80fb0ac90c2632c8cb4841f0f141ce8583041d0ba61b188d702650a1685a828485cf3eb41878f1c85ab03ac12d909c854b0a9471c823f1e710a9611e82431c410a7e79482491f2d0a765118b6100b632d2142c29f087605c2141c6010c9e00a2004c00909890936004849484830024210420f80120b52001c009000508360048462841700241f84139801204e2104c0090845081e004843680f7002403d40978012025a0e0c0090549066e00483dc83230024174418780120f9a0bec00907c1059e00481668017002400540bb801202ea0b4c009061104be004829c80d70024035412580120a1208dc0090975034e004817c8107002404140cd8012081a058c00902d101de004812480e700241f2406f80120f62036c0090655010e004811a805b002403b402980120b9a012c0090059007e0e681cf06ee15440ef4017877a442a004c0430562242400b80eb20e6039c284812f003e010c36082b30562083c10480731dbe10ac00482130335005e284812f003e010c35b90530d7e0acc2ec820b0bc60824122801720e601cc069836500de213c374837709061ca200fc0430d82121200bc043025e1b0428482b1002e009400f84570b3616dc2bd80cc803f0824021812f0d7e082c03686c10562176400b801f0052009433680cd1d3a0ea4654910511e2339c84a85ab01622512097c12f0322010c07786c30499) (ReplayFast.packedGroup 6 0x1b5c1d481ed0a8e235c5898b5111a220cc3df887302de0cd2101c1ed0405152e51184208a5f2b7c3ae8adc8843021c0df8420884714ac297851711ae1582210c1ed0c621d741acc1f314a90cd6590875d1645080e5ab875d16b106fe2108683056625cc2ef4187828204fa0aac20d0d1206fc0c3806f215e080c0aa825e81170aec1e5871106b2022c19a44218d02151c21082b10d021a0c15981bb00060ea40398e9d1952222c781832f0ba61b5c67481030cc6114401183ab17fe323439a856b0a9615d41c98c3b190a108c5e645758aea41fc2f2454b971230fc6478bcf0726108e1a2854a827f094c15c8393042604fc63287e888430ac4340868301a701cc2e983a9079206ec156888b00460cba021c26f0846036c069842100860de405e807b02ce13522f3d07f0be9152e15c82530a9517965ba8b870df60504086457596ea05bc5b543a584260d461a88ed486970e8c37580d106b20aec302431f8aea0342179c7a70f560d2c2a7408783ee021a0e6c0e520e5049624981250cd21cfa016c3a5018200b204fc49305d60bcc2a8881d0a6e1b7c3a98689005100c609886970c5a00c2043c5e5039a07cc043809f12e62aa204fc5e5000601a2043c1cd0bce179414780030bca021c295858b005607b40f9856b0b4a07f4522839305560acc5218a5504a612cc32d8213108a16ba043c28f0d0a00ae159839b078a06ec65a888b20e60aac37f829d22ce027c015838b063e2302034c5a107a219dc13f822b037a0e7404386ff014601a20e6c2af1446177a016c27f045605cc01681cc827f0ed409f45e583ee179212bc0e101aa09bc22885510ab6058c1ec819a815f0aec1e481bd1132095c1cf8491015d1a3637583590e3519c60818214869720dc0f042158dd6085209fc34b027d17c637d8e748bcb19c434685e5191a000c1578ccf055614ac66a907301522e9432d8be30b7a0e4c2a38c248bcb1a34338856b000616342f885e50d2612cc643852b0b5e2164822866e8d27317464c81750df611140a088a1180e1de40d385f5192517962f8858d0d1a19c42b580030bca09bc2ff8c8b190e14ac2d78859208a009c5e6845102c60bba2f8c58d0d1a19c42b580030d261a5425985f10a5616bc42c9045004e05d41558bc28be3000c34686930ce20aac15786950966051c34e88a30ef617c45d0469d804e2f7a34acc5d199a05d437d8445028222843bc810d198e069c61146939d661a32057c3590dd6086438c80cd02ce02ba346c68d03e62b4a346c68d0ce2177c29581f30b1615ac56884b30b5e21648228027055629d2346c00303e62b32343c8d717c91a160f981ed14a119c61598c8d00060acc3408c870d060ab4158868503760f2433846858a8e30ec2228bfe8d070acc2f246818566177a33fc1751535198e1d486628ceb0ea42a3884f083b3c0c20e4671875201cc197888b0ba6008a337c1751875198e2a3884f083b41a444543378cd2198406643358e620cdc19a863d083919762c58cce8caf1d8466a463f8c7e1d8c3ae8a068c7f28fc3b08a048c77163464640038c76167c06a80028c7718ec31f89a88c7707bc31f863b13f9194e0f789fc89af135c7b0464f8c9e2e3c3b18bb48c9f1d843ae8b8c8c970f1c878464383da190a31fc1f703da18fa321c6430ec21d8c5ae4643965e1d7459846418ec21d8c66a463f964e18ee15580028c6b04241098ee6859f1f743e382cf07d918c60f981ed14ad178e2598b488007178c0d680028c5718ac4d381e9131918ae0f981ed1495188e32d85bd896618a420dc7cd1d450bde1da8a0c8007178c17b85bd0836273c0f981ed14e6000c57c45bd85ee178c51081f303da2b240018b4088370bdc50b841b05ee178c0f985bd0eba000c1598ac68b7b106c2f18067019e3bec1de858d05ee0acc2de874d11461f5c1578293222a089c5bb441b88360bdc50b441b85ee07b459b42f785ee178c20d89d103e6000c53a441b88360bdc4e8441b83da2bec17bc41b1456106c31182f70eba28a217bc41b05ee288c31584b3004e19f4451877b0be226f2315c41b0c4628a220dc5e305ee000c20d46278966080220dc41b0c4d18a62b587f50fe23ac2313c1ed1695106e0f685e305ee0e6c311841b0eba32d474e888b20e619643758873020602a45118b1318ba22fc577441b8b1a07b417b856b0bc6288c20d84b3004e19f445188a50ef61fd42f885af0a5e235c574441b83da188c5a442f78c46178c17b8a2b0bc6188c20d82f70bc6019c0678a29004e228c3eb84e7055e26f220dc2f7083618644bf441b83d226a417bc1f315a607cc0f6862707860e74157874f05ee23bc20d85ad0eba000453482131521106e2c68ad114c212cc20d46278ad6295452b84b3004e1d742c688a50fea16bc29788d7149d188e15985e28c3f26640f489b28c3307a44c740078b1a001c3a3461789662b42308c3bd0e6a28522bac37f0c090bde0748066853f0e9c14f40b985ee02e2165c2cb0b7d0ba61b382e882df0ee40b7449587621252161c70b05850a3e1cc828e881f0f44207416f828205ba201c5750805081e0398206802f033c00b460f83ee07bc4d4460998f212bc63646038e6a17da036c3a300da1cf22ffcc8b096631e22fec761145517e62b58569143117de12980748be7041c60045f18cb61ac2270c4e10f39))) (q (q (ReplayFast.packedGroup 6 0x11ec23a84791d0e03b47dd41e18cfa080435684b103c2091c18b80951a4108461d988fe801b33441d9875f056a0dac1f1851504220f6c19f83f704c62bb432d8019001a08b458842118a2a1d7c3fe87ff208a129410881fb0de209866658c5b0df639da108c7c70f522bb4529865b015615cc0908269038e2c4410881030dd60982252c7c70f52098c5768a530cb602ac2b98121038e19c458843e3a0e6222c659811305de02a408184e90eb6141c1f1815708a10f8e5768cc316210dae25283e6845b0e8c37582bb0c960dac11683e2894b1d7c1d99073196602a4274875b09f20c3c25283da89f31ffc3e38ba309f23082283cb7d0a0e2004187450796fa2fd427cc65b024113a6445811305de0224217907289bf056c0d844a5871a2dca152c3a70549081e1038c8887630ec40f38019151d12461a38b1e888b03b40004207840e111466942a589d20a92119c23306ca025482a4209879e0822222ca2306ba108e1f38b4686bb0e9c0de835c87cf079c5674207840e334214ac2950cf61d62103c3e7040e09ec669420787ce0494211820715c22ecc2c390731116416c32d80a902060cac6198089117e319c217c35f02a606c2103c3cf159e06ec2c3888b20b60ea40898185053a3a7410386a922bd0f9e09283e7085e334c2d0822b0e3a2e8c5f080cf060e02ac32d8ebb0f8a1f443689114885f334c4b98ace87cf0f9c211c1e7168d0f9e1f38cd2882f12c425243e7824a0f9c567858720e6222c82d80a9020632d474e8ba317c2308462d86590dae3aec74084a287cf0f9c5674115822a048c01243e7853a32d4161d167224108261048551172e1d5c3478536830b1bcc388912106be15642a886910d1e0b0c01486e70e0a1ce2092c0f9024a289c34f8868824b289c44b80f9055e0f9c07c8a2702fe027418b8a17013a1d0c1ce82ab033e235c43980050d32196402d8f830d92105c5148125096206143f789bd0962049421789a90e6a108a217c983138e1edc4e944238372094c4f084df13dd0f9e07c8a27156e28aa10fc21f07cd03e65138c7301f110863f987cc81f303e4513817f0841103e87287fd0fa21efc20744219896371c4c740f9944e05fc07c441188423a8a07cca270846104450f89fb1376273c4d381e7131a06ec1d4907311160694054810314421d7c0028ca91d3a32d414e89df11921b5c37386df0cb203e41b7818d06820f1c4f644119452289c4fe89a9137a079c4c784110cb61d7c21181bb075241cc44580a9020600146548e9d053a278446486d70dce1b7c4e880f906de06341a083c713dd108e50b84111352108c514875f13f9108e21189bd0cb628a2211c9bd1452224444f87c713fa371c75d8bb7131d108640081188823069451543cb930e1bec4c9425f8026097a1aac07b03a50ca642187d8861b414c07981bd06190c8e1908286847333fc0c48238860326244ff810b13b50836233862508c1061e33e8a2a82ab089c4da41258cfa2742036ccb50cd20c042c38493075206ec1e5806d024a0552018c187006204b40438003037e059c045802d87a21684016827f0cee08ac00d81730646028c82941bf830e0a3c0964187825a021c001818712e60cd40fb81f3154d061e0968087041a061a0b3c08709f100c60968613006104a613f826f0456058c03d8129086d00c60438031011707dc217406d892601b42e48166806304b419481bf074206ec208808b06aa1c4489080a70caa00c2045c08b065306fc0968087041b07dc0f6802b164906fe09680870c2618aa0b3c6890419022e045812d810e32f42108087000616340df832902ce07dc0f98c7d18722a9c29584450846222c5fe84cf025a31ea0b3c087084206fc194858d000607dc0f981ed18fa32045538b250a5641cc78183c91446010c05a85ff170633b40b385af03b6114442c80cf17961f4427343298ec20ca20dfc421010e000c24883c30f1e32dc28381f315322b1c0d0875d037d141e44590731e06235c2a3906901ca076a248c421010e000c3c7850709221d740f68b3e8923163404381ed092218aa283c1ed167513e60f98abe89232c640ba844502821bec4508b090ef2069c2fa8b38884705d40a085f0884307dc04382b318f106fe2228a86830f18ac043c1f7010e15ac00181bf0066061c21089730b0e0ea465a8e9d0846145c290884f0cb21b5c44590731e06040c83480a919161d746048c95099e13ac511845110722e3c5e987cb07263a8a210c1870bbd0d7629983d120a603cc13f84f9026203f4248431d8f4e20fc0864187806606f40df83c3073a061c3458a23196a3a7444590730c02039433c81db0ca20e2c18e8062830f000c0c38033066b0abc0344187873a00cc1e181bf010e000c0f983df0a5e0d8c1ae82af05562b443ae8a6b15262a8c53f865b030d080e0729048806706fc2b58003040600cc1d48cb51d3a1b5c300827903da222c5958a2302062b9433c864d0a8e213c8908b0716522c5c1c988d1068a0ae47334279878a09e40154033840606fc01980030b4a07cc0f6868514aa0aac1578a4303fa196c19a828f148e061c5224335873a1bcc28391210aa21b9c8b58a84840706fc04384210a96080c3218087196a19641d481ed111641cc57881030152151c4398b15117e0cd2101c087037e108432180870006080c2b5875d1d3a) (ReplayFast.packedGroup 6 0x3b3209ec13d13c50a8e16787d281af00fc15580d6827b2c440f28a8e81af2e8c06b803f0d32289c3c7813d05462eec53d8bc717ba04140558cc285471e3c66982a318322b1462981b711c50a8e66987350f1e08ec1ce88d7026623bc1518c210cb61b3c1c982b910da353c18580ab13710a8e5fa829390da084c771413d807e04f41e181bd073a0a4a09ec0d7007e0e7409e8aed16222bfc59e8b5b0726094c32d821304ce1f143e8833d10e62c7a09ec0d7144e00fc15181fd16ce2ecc4458f030cfa1e3c5be813d044e235c834801d195a42ac78b42a3944e07940dc80d7045a0c2c11d82a2861729ec5478ae111c62a82151c22d144e00fc4458f0311ae41a400e8cad2156316c09e82a31e2d0c26308889e81af289c01f82790522035c5a3430386be45ca168c397141d0ade37d816f0fda210c42785f5192108ee11d8cd28547089c5f0429597da089c6334293911641cc25c827719690a460d6806885030f2424142618e9e0dfc2154251897e0a0211dc67d17c108b63c7803f807e3222098c0f320a61c1c098822d0c3900fe668803f174504be0f88ac4807f04bc01f8264833307ac588412f87aa00342c18251033204bc0d780d50b1208ec290883107aa1d6c669875f061e1ff4822826084db065444e84a88477038411d419984a209b4128803f05261454148853d17c20f5400685830522094c669867d03321f1443d8cfb0cb21d2412586ac85230a443fe8be119a606660cc8c5a85270944513812f04da2f8438e85891dca033c129850b19a50a461ed90e507662fb2128c12f0c260cc413f85a1037a0f54006858304a2054411687bd01e6414c383861d010509461e885a10b060eec23587bd010603ca097c12f168d08ee7728a26845b1ef442786e90f3a0de41bb90990cca020c01487550c421ca2097c03f07cd02ee1e787bd013202ec1bc822d025e1154014422d8dbe426204cc5d30d2214d201fc3a9013232e4668803f1745058e15d868c807f0f54238800d071e08ec0b18831045a00fc128875f03e22a841a483db04221ff456d8199035e29ea128c1f115c100fe1ea803e845b058c11d865b071e0f54238800d04a2334c3af822d035e316c1488cca845b1d7c83980a918b62f841a4822c85230d2410841db8962110a0b1c3d508e2003413283d508e200340bc82510792010c2a388c902c607340ed425187aa11c4128800c84db1d7c669425183d62d1a11dc3d508e2003411d825104cb07c4567425187aa11c40068547075225cc74e8cad109e1b5c17281eb16aa2c7c5888b4f0ade042424288d0847711c41ea8613224232b401f422d871e104209cc1390ead01361d485871d4e0132110c357079213fa10cc0750562003210ac3031dbd080e67090aa83c320bc0858768839f0adc1b983a304da1cea03ac00d055a01d45f041538b0e0ea4820907300e6054c19585c90ba6078203ac125001a073c10a807519a6080c5be8b7307460d943758387109e1b845d68ba9172633ac37d83ef068e2df4113822c84070494006821500ea080c1c88573036e073c6698735075e094c0558c2106ca034432c826b0f1a1f3415b877d08720882101c203039e334c10c8a8f07460d943758387044e213c3708adb15aa2ae467586fb07de0d1c116cfbf166a3e4a101caa119662fd203ac0751745047615c8735110e0dd43a287eb141501d61c68215075e049400681cf04a60a4c2b980ab03ce01d439a822d04761ffc08c811d0572089c148411d815615cc0db82c7163e084c13287c50f9a0a6c3be882f038e318408182d10afe1e7442786e9113a0ddc27e8e830ab2080a03ac0ab036e094c1c683af001a1a7c63382b9068204743b288a921fe094403a878d09763372128c0ab04a61cdc113821304ca1f243e687c30fbe1df41288875105e17b436c411d84a60e3408c811d0ffd0a4e1498ace8523094c1d787d30fd20a443a2831285270e341638587075241048398e9d020602a436b875b048f085c27942318946085e12987e10f960c241354215824a003410b82150696308210acba30722094c0558207042a3312116c391036e1ea415181c6842f085c0924219996630820f0c07306be078210bc4e9159d081e1af879d066e20520f0c0cd0461073e5f08ba309da0c1c0e781e1009630820f0c253071e2b3c05581e70482081c0f08b4f042b20bc28487ac840f2c7c630822b20a620bc067867b061507862d0822b04fe0f4407980cf02761bdc14a41cf8b0e32cc1d48cb520823a74839865902061b5c0548ebb0f921f7c61084a318b504763e3850481830d0420740178e3a3b942c48016801b003465c40b9818210dc21681570171043e08e81ce80b316541de81450df623ec18c88a306e621da006cc89040e0494668800d05520034511810f07ce2b3c1a6805907ee02bc6104059872215cc0db875f0e6a2bfc2488b110936085402c8b5502062d3c3058591099e227c3d48795038e11dc23d80f4821f1d7c51183b303c22b3c1c883db0ffa41145a3821718b62f843df87d1208a19f40ec8227021e16241498373019e0c4409d81dc842f1c742c481d917c107863af83b30e6a07540dc859503ce29ec33e8891113e228c45388350fae1dec40283b107b61bac1b2836d042e0a441138aa10936085402c82bb15b6040c56a82190ade133c202879503c2)) (q (ReplayFast.packedGroup 6 0x155405c4233984a307c0ef8bf08453080c061800703ea2a22110c58d11b5080e00381f713c1066609689e0800f001c0cc822100ea080a06fc36507a21684115827f0cee036c0a8811501be0092110c22103ea08a40168167130508a609689d08443034c001420383ea29d20e3c127073e071a0ccc00703ea125c53a415f8c2e2afa07cc58d15a5001e00380f900960e8c375873b20a61b4c250412982ce057a016c1290059035e2c58a24800f066432080d7000e288c10c40078332035c003822103ea1634511822901a608cc1018ac115a222943fa8abf0966082e2d780af959a148c5654007944607d42c68229015e00c4001898d0796265c4c9856b096619f407a80070cb2148c17c89908333143406bc1991966082c06b87630ec207d457140d79966035c10c4203804e31740ba8adc81af0e8c06b8cb303ea2984069820284170664659820b0ec20862105c1991966082c28f81f515921bac0688365024e1b8456c8ceb157a12bc1f786c11fd5082e0fa83a301ae32cc1c38a6104070e3c11d419987aa082c3b08203033218fa101c3a3096e080c2a381f51331082e105825f03ea09840188003144227144cc8a3f14720e3c0d3865b20e628cc05482658a4616f2130c1f516c22b4a12fc1f50a3e00c42a389988417097c0fa820b0062151c2c6898d1302265c25985ea84172d84105425f83ea0d2c28f85470062000c4c0898713260e3c0ef423b959a077c54d422d8cfe2b3210cc1f515a5082e0fb898e80eb416c50480bd016a01d2069c0d30246034c0ad808f0355080e0b38973025907f637d81750f6a04320efc34704210776535817514b5071e1b286ef05922254399872d057e1dd20ccc2f10259060e3b08c2482fb055c83540a3837a0f4482980f30456028c13f416f8992119a0b2c4c908c904e615c83b505b504d62be83f0825f082c0358096820f130c5ec4101a23e09b2071c3791045005600a801102ed028e05189768027004c07140f98a1a0c32011c5570aba04e4272400d80460abc006403f8d920c8a006cc89001a00fc132400d80460ac4011808d0019037e04781b2801b008c157800c80b3089c02c40d39dbe0af421b40758016154c2a881df03ba0dfc06f843702fa040201fca23004700fc011851f007e0acc03a80f900462e2c2a380d281f300fc15980750046151c07c812f18fd03e609a807500460e8c42780f9020e07c4648410781560e5c01185210ace15440688659020e071c3d687cb03e203547518bd0826b008c2a3807502f2010207cc0230a8e2b3a03ac03f056632e403a8c8881af0aec772815904de0d5c06d8115008e06a2031c06304ed008e5d180231841020e82682f6804700fc01182b302f2020c6848cb904323222041c03f00460acc04180f90b060bf433684c3055a12dc014873906f20ddc36b80d7022e1d6c6448307026a2f8439a839304a62b3c0db8c5b0572060a09ac39318ce2fb466e8ae1052a0ae412981b70216084c3fd8d3f040635ca08bc35f00f1020e07c803f05fa0acc2118c888053160c33687390dbe12dc1bb87bd0926020c353802881f300fc1598c89004600fc159817900ea32e206bc195176101ae160811709a9008e01182b3007d008e011806b17162704069c1f114cd01ae011806b180a278c0f88a8e80d7322406b802301a600fc07c826500d503ee2c8816f0df605042f3406b85720eb41c98125132a160c33687bd1a120ab40db873900d628bc4eb86d7147a042c12984a30e6a1e2207cc9f503e22a8206bc023008101be330866900de131426b402381a600fc17e8e9d195203e436b802317162dcc5be8b9917520e341a782b9021215bc17087e30fe623445d6816503d62bb2011c03f055a00fc74e86d7196a196417e80f91952161c069802312e605944459073065e028408180a901f6162406b8c05177630646138c2d1d7615bc2108bd681af0ea406b8c41193e325c0a082b681af0e4c06b813509461f6c10b87bf02de2fa209acbc718c2314c6318ebb0ade108446840d787262fb41188c66804700fc17e80f901ae00fc65a866119523a7402683a90376034c0cc83d31116018c011838b04be04d20ccce9d00e632d4330860101060574344828507120da43ad82131e01035e0cc8c0481a700fc159803f055a32240698265144d034e01f82fd1d3a034c445907301f21b5c08180a903d62bfc5768b1106a6084c1c7821705c500fe668803f0556035c01f826101ae00fc1b3803f0dfe035c1ce81fd0166235c43988ef174608ec34c822d177627ac5e3422d847608b44a4830b072e30841298735110e316a116cb61111641cc02f8e9d053a0cac07680eb0dce08d412286471ce211820fec03f0dfe035c1ce8bb318662fb41c98253042602cc4398b5b11de319c0dc86990476362c44340d781ae00fc09ec363073a1d3c375831e81af00fc155803f01ae3a9409e89c116e607f45338291020a1a6411d8bb30f1e2df415c834507ea2eb45be83c316ce078c1138f9b05d23bb209ec03f027a0a4411d8699078608b406b8ea50b060e7475488d702660a4c54789e317762fd46138227020e3bb477b81e305a50a4e099823b0526265451e81b7062504f601f80d71d4a04f44a4822d0b060e7475488d702660b3c0d68a1d0d3208ec149831393ae238c4fa42cf82e20e24513886d0426) (ReplayFast.packedGroup 6 0xd0408c400b801604540fa8123056a130c336813d0e3a09bc04b414d992a1e7c64d413d856a001c5e6814d027a2e140db81699876321c3088648829b3254622814d027a326a0a6c01b0a462e3c129810b072a06dc08383430426360409c413d9db20ddc25b41278c7609b40ec8ccc822b002c08a8123805209fc1388151004d045600581150e3a3b9413780cf023e130c33680978932025c16083c9022d047e569803311461f5c53a8ad109ce298208acaa9001602445248a9b000e0e34336858305720d041ed87ff0fba045416f86d70e7104561098a6081b3084c52c40919552001c03fc38d14922b4c5ca8033845229d2005c01b03f60b3c13d845101c2098c05b813b02ae05440058097012203c4256803303ea01fc6008c95191e30f415c8343052d01fe164807f01b221642d790cf093d03668228114817f05d4643407f803630246228c77171e0ae4085839304260d0c16e90ce80670b2400d820b155221644319045100a011c1c7803307660f6c33f850080672a8c5498019875a006200dc01b0ada15a42b5803300fe00c44c681a7143101fe33580330036125c16380df0ad215b44c881f70556173a019c2c70066001c00d856720b615a42b6807f024e006c2b3905b027a173a03fc1ef00fd00ce00d82ab0066159c82d85690ada01fc0f781270b9d01fe0938a4e8067159c82d80d501b2121a00dc2c70066037c156801a80fb00c4038401b806604f42d2801b0a8e010200dc033023e00c416380df027a006c12b80718bd227f200dc033023e00c409e89fd058e00cc06f8451023e000c00d80d50aa200c409e85e9033601c403e807f058e037c06a855104f617a41d081d3034e03841e685a500be33ec02d9091054e0974076833b057e11944404091817e12fc04880f0823f00cc09e84970bd2178208ac66f190d00ce01982c7000e0ab401982c7000e0d94228815102ae098c070827b059e0f3476c81bd0366048c08a825b029a1cb42408169088d02f606a85510a41011e0ee8a64806700cc50480bd016a047c1d08365008e33da132c4af166d058e0b18b30806700cc09e828482c707d452b40d194aa07d459740ad84ca2caa01ac203057900ce2a381d50066058c1d181ef03d2163c2d280410dd6148442782f100960f9406883650aa22aac056803515622a5455684b3028a148c2d78859107e043437b872b0d6a1d4a0b1c2c70dfe0d8415580de806707bc0f681d5027a0b5424b8cb3034e27ec503800313fe058c01989e903fb05140fe42d5827a0b4e0f78242849312d455a404781120fa402340498092171c71f404980921dcc7a24049849201247c242cf88a203542ad80e1011e0b54005414d85ea053211cca390ec228020a9c153063507264d58523135903761df83b713f102de12d80dd08da02dc84e418b825a18fa0c4ccff047206240e4818a8593163432e42bf822212d451440df800e0aec06f865301be183c4d142a593ee1d744fc42618b9a172438f423b93f6098450341638b0e058a095c12b03da07a44c9412b935a07cc528402f854a08ec0038b4503da07a401782bf02562b3215fca23132500be5a281ed03d228940178acc857b290452b8a55077a088215dc2af02790a9611d82bb06c21bac152813c81070ef4041819c852b0a545a542bb85e2000a15bc35913610a5633e8b48806700cc50042938062286a148c2531d6d0a161428b26851f07a4559427383de07a4556426583ea294211dc23b000e2d140f78c868477001c11d826503de09cc142c1f5149909f62598b3684e7118c001426583de07d424b8a4c8477001c593823b0006118c121c1e9155108ee0038b2703d208ea101c3970cb602ac2de402d977200b4003820304fa04f2101cafb03de2f32017c39906ca047c52f802f06fe1be20d0c8d716c904c646b8a76805b00b45dc40df8a8e0bc40b3402d800e00b44e881bf092e005a016c007005a272c0f7899c805b07dc5e6401783da07cc5214007800e068400b8bb8800f005c0038bcc802f001c016801701662ffa013c5a1037a04c200bc017005a037c1018026833327940438c1a804f09cc0b389e0802f00b461280df055e00b4121819918462dc43ae867d004e094c45180170fae0cf45f84199805a0664101c0df005a3a9410142438566037a101ca8903e6278206fc02d000e2ffa058c75d152501d601b8797048500b603a80df00ea001c14789fd051e02c401685de81630a3c05885de80eb001c101826500ea323213bc523190909b601381751885071e1de8ab114ba2a9c069c75d044101d606981c700ea1a646438c8b190a1d7433e8523205d01d603a8c8c839f025432284650362430c398407580ea034c0e3850d077a1cd40db8365190a2e14375851f01a20e5c12986e118f2196463686090156073a03ac0751551073e1f78489104220ac14d87cf039d09961e18a1284bf148c2948c6e8407001c10181a104be27f2130c9b7077a0884502425f825a08ee24b8aa88453009c5684203800e07cc0d089fc83073bec64341538a56148c5194007800e054c5dc41318b0604c20a9c00702a607d44b98a8882a7080c003822902a6060a119c65b04c9060e0c181f5182a309454483af01722dc41108c2283071d8c5cd4153800e060c101800703ea2a2400f80b902a62dc41c78232817311740da832d0226)))) (q (q (q (ReplayFast.packedGroup 6 0x3040478b7900ae023c03b80c3036e140c00580c103ea036400380e102360ef41108131056605a2098c8d71885046e46b8bbe81c302cc61c40d981820aac61d40c3801603040648a5b01860362060c2630181036646b8a948187002c06483d50186001c06080d914d9030e0648263153501de047800b0192038414480c11546235c03b408f8016023c061811b11ae04645c4411b83ea002c0648a608187023c08d858d012e0ae41dc800b0726030c0db81f5026204d40228611113e1d2c37b878111ae093464c413589ba04643438bce826306bc1558c868187023c00580c90186235c55681199db20ddc42740c3811e046c04b83930572002c0648341025e030c08c87fd208a0a2c37b824d006504be064812e818703240de80c314f104be0d78acc812f001c0d780968237023c00581bd0236030c5d7411b8016023c08d812f01c204c415984e1193504be005808f03ea046e06481bd15be030e2cf8ed902b6134428c91270afe0ddc0618564811f002c064811b0512001c047812f026a07d409e413591ae048c52e412f811e05d444f87350016032408d8289000e0ae41da83930ede02440db812f056637ac29485a9034e2a92097c00b0192046c1da8289000e0ae40478175113e1cd43b781b70726024402b80b3038d023e5d2800b0192046c097808f02630a24003839305720ed402b81f5016615b40db8c83194202ac32d84b305a226e43e6854d0dd904be0648ad282370384097800b09ba046c52c81a103ea2d7a08dc0e1025e046c005813101c207d409780b3179904c61c984dd02620244537412f82360ae40ba88a10fd61bec1dc845102760d0c18a411b8036001c03d82ab151207d45ff40c186be0302070c00b01c2235c7428bd3020307d453f40e180f62b4c155806a816f07d464340578036002c02b80b681b32a6c0db850303ea05a206ac3430e05023e159806a80ef07d4622406b83ea323202bc57d0e3a3b9413781590ab6036c097806b0202009403b808f00ad030e317811a816f002c05b80070186235c68480d501b203840a38bdf026a2a7c0fa8c3e826b0b2415c813519362e245568c99072606dc0224135876a0e341a08ccf081a0672070c4d10429036600580b70d32001c06180e101b204d42b68a9a826b162c62f8c490a52075c62e40d9826a14fc2a0856d02922acc06c830914b905261da82b9071a0d0404890e5029229aa09ac58b026a052c5c78b8d170214a40eb414b829614a4636414b84a60e4c64682231bc60faa09ac38d01220862091c38d0121038600580b7000e03845e640d58dd2025412883f9097e083433983e0816f035422880b70ab2055c0a88134821f0e4c2de400b821e25cc005411f87860e6c0a58f0305de10dc0be410f821e048c08f413d81662e12091c10f001604f400f8122827b043c0058079027a02cc61d413d899e148c2b4888b0166040c6468175113e20d427586d71d39043e005810f173e01ec00f813d029a2f9209ec07900f6001c09e807b00f2001c4459073020602a408a8c56827b0e345f380911789043e005801f021e2e8403c8b7900f6001c1c681df1749043e005810f027a053603d8079000e007c4459073020602a408a8c58827b01ec00f8bde821f148c267810f0ad2222c839810301523a7465a86d70cb213ac2108eba822b094c1c68341042e046425187ff0dae1f1c271847e821f133c291856900f201ec003888b1d3a040c36b84eb107a1dfc2518bc280f301ec38e826f07920d7c2a8807906f20b041aa40e1871a2f8c0488bc280f7035422880e10aa2156c0ab815100f60f64087802481b32acc0ba8a9481830f2408a404797e605d4615400b801603040fa811e8017011c138800b018207d406c81238166321a06cc27b000e08ac067845301b202cc5c28bcd187620bc1da87a70fa20a4206cc45304fe02cc0038523036e04ec61c8b8317960ae41da80f30dee04344208ded0edd0306023827b08a603040598aa88183001c1c68a9b018229d2023c0d903ea011c08fc0b3190903660238aca81230d04108404780162b0402381f50166024204bc01b183d02460488c8d01b2060c00d809718f22e142e28735187617dc5e640d983f6321a04bc00703f6300a048c09100362ffc0858735099e148c2c581b7012e31e45c282f3105d025e2d7885b18f22e143d4882e8123133c291858b0a0606dc00d8c83171e3024417810b0f4e1eac3d4883710b605342d784731bda153a023c00b1582011c0c082ab01222b3407c8ad30a4616bc42c9045056600ca048c2b302bd011e0058ac1008e02447728efb019e047c5668ee5019e1c742c4815915a6298404b84ad157e12bc55a835f039d025e29185af10b241143e881230dee29d41de825306be0892048c0470336006c544809115a604f42d4852d01b2298454d82b90b8a1cd41c98253012e1ff414d8ab5034f13246ed40d994f229c40ad8095099203640d5879b000104f654d8a610b8a04f407c87fd208a1d2c37b81a70459025e04b8aa8834f056c28e823705cd066e00d8a8915a619fc453880514c204f61c98aa914ea2a6c1a090e4808f006c0058a8903f6098c5668523055a03e4560815f0b5e21644319045100a011c33f8aa315660d041d6830e8017121c0054123832e2aa208ac159036201e404782c10875002e059800a812f) (ReplayFast.packedGroup 6 0x2f7c54f857b15bd00b60168efb1599048e2b5800b017203e40af82a90056030401685af0a462b640918a9c819711c400580cb006904b602e82b6824315bc0ed403f87fe00fa083c09f06b901a6059806881ef000c14940df8562041a057c45f024902662fc812480470df4011409782f206fa043c70909ad01d616380de805f0b1c017404982f204b2018c1790061011e2388086806f05e40b34035806a07d40198c78806b2afc019c08d0015006656880f9049216bc2e080330452229c40280350a5a2a9400c8c48806b2aac00c8a9c806729dc2968a70805b218c4028859208a00cc559838d033a2a8a015c2a9000d002e04c88d700160acc04c400b80ea002c01581e914c100ae005813c801f1e6c25581b2801702641598075001e002c0f48aca801700ac0db8035012e0264005800f16a206b401682ab16a62c6c4718afc801f00d4007852d01320e74005801b06ce00b415588ef0b7e0c5c04a80368057002c01a8099035a00b452b82ab005500d601a800f03d202ba01ac0970132003c005836700360e7443988ef01ee084c7a28317068614a458e402d860605842258095228100ae52a8a430292291a007c02b01320e7400d8367055623bc7e58327001e3df2015c0990566006c005809902ae00b401a90730152222c081802b18e2161c1ce804700920482023c02b073a011c6178c29186a21cc0fe8c5c808f41cc054802b0ad6196c25986290b5e229442d87c10916152460f85af10b620d44458103073a21cc74e8cab008d00d601a804920e602a444581030b0e0e74090c873150a0bec62e4049a0e602a432d84b30c521f34090403580560e7443982ab029500b60168099073a055c00d803506ce21cc02486ff055605940f48adc82cb06e40f48a9f15be238c53c404981320e7400d836710e61bfc477804902ca07a456b416583d231740fe8ae28093163c2b5865b096616bc42e877b0d6618dc68080ef009100d61ce836710e61bfc0b2402d8132055c005801b005a02641b386ff01320e740ab800b00362a5c43982ab075603dc01a8a4f16a2080c57e4035806a29545ae8b210c062c0201ac65b096600d452187b715ed00b65228b13040600b20abc0990566055c03ac0991d66026444590730656022400d836705560a7411a8074805b0aac016416583d2059207bc36703fe025467081b101ee05da0abc0990566002c04c83670dfe0e7400d88ef055621cc0ab81b903d205940b790c90cb20e4c0b48a75113e094c3e3821304cd05be5638a9915922b0c14c8a7281ff03bc54b838306ce1bfc1ce80090b0643242ea873d091e168c07f85650d3606a20b4c22d15a505965498a8b151a07f4540415786ce1bfc1ce82ab10e6052c57d8699052a084c7c8414b962a00b45898b05029319f40414099813205245c241318c8a05ba08dc0950c8a04c40b240c7812a19140b7819502ca300c29181308133046c83980a91116040c7818e85003601340b48149001602d419580890132031c0d88197062e12bc0c28c010426111204cc0990236222c839832b029202242178c3a8133046c445907306560224054810302ae3a1402f801b02d205240058099196a01cc32c863d02de0c5c0c288bf180102660a5811b20e602a40ab8e85003605a40a48175191a02646438c8b17fe0e4c6428233179905d664381fd02ea3004649889f0cb61f1c090414b8292052a0bec393042605f20b4c14902ae31e20a4c1ef027a07bc08d888b20e60cac0448181016a3a140a481570016006c0b441858ad612bc1f7852d030a216c2d785450a860fea0c2c7c1106a116a0b4cf03018e41cc054888b0206017c1d4858705fe06c40cb835f092a0cfc1c78169062e068458d88bf100e06120d0c3ef0cbd065e2d9841482d30e3c58a8b0d0b1a0f6c3fe8803208a1fd40cb85b102d105260f78148833732b4172418588ae06720c0c11b195207bc0c040998b0e0ea439e86e70dbe06ec23e8185079e02640c684b9111506060c0800b168906060cd8180833b0eb4682419b8292055c005811b00be222c839832b196a02a40448659033a0ab4039863d02de0c5c13285290335067665a86590b0e0ea439e86e70dae040c0dd801b0bc632b433c91210ca212e41c583cf0336148c5868b1b06820dba0cdc6290f9a3aec57d414982ae05220c1c4db1195060608d8e8503060602098c13119cd060e005811b0b4a0286445811320e6161c0dd8cb500e6168c05085d50c65060608d8e8503de055c005811b0b6e06045a48b4318e209f42d78523168906065a18b4910c6201442e877b10b620d43e3888b20e602a408185b7071e09f45a284cf0a4613ac36b847f0cb209ac359826906e2092c187417d868621d20b4c6f7082a0c5a0abcb61023504de07b8136829b084c549414b80162c9a0a4c00b166d04f60058ae6826b20bc22c82d082630ab47e8412f83d22c9a056c2730159030e06181ef03ea291208dc00b01b3030c064c1ef0509030e55481e90509025e005801b161607a4544408f85720d0414b407f8ffa41140198ad280af09ec03b400b80ae09ec00580778482414c150864d0f39015e02b800b011e030403b80c3012e01fc07080d9026a0ef411081310566138461f407f83ea01fa04bc0c102322dea03fc0770016023c04b80c101922a7c09784e100fd030e0608c5e80ef)) (q (ReplayFast.packedGroup 6 0x13403d85030b4a3a1402f80a1009f1d8444581131e06001c21d8be30ec23a741d4907305fa013c2c382eb196a196436b907311160cac0448103015232cc098808b173a22fc62a408b80da31445bf8213095e010a036c0b51749017e742804d0a061694050888b02263c0c21d807b000e0bf474290730656022408180a90b0e0bac74e83a9009e32d432c86d70262097c304805f01c2174461e821f0911017e3048ced00be22fc5c1405f84be321426784eb10721f9c2dd8488809b32a417e805f009a0bf44b9805f011601ec03a806d0b0e0bac74e86d7133e268c4cd899d134202d61c69073111602a4081823080bf0bf402f8973196a161c175865900f632cc839888b01520cac04480b5026207bc5e68bff0c1231e45c2839308361fc4244831707de321205ac07b196a25cc2c382eb0cb23a7436b80999116040c83980a9196613b404c8b0b1116040c83980a915ce02d445f8af2816b0d341c6888b020641cc054824681332c1c57288bf162d01ee03d8b61055a32d474e860107520f3c0dd8547089e082436f818d195a340c89088c11115022e023808a80f70ab465a8e9d0752161c04c807b055606ec28185a50c7e074436f829d11160a0c0898182815f324c3ae8c9481332d84024407b80f619d42284071829a29aa018c00b0062001c4f0801b8552006a034c00b131d00c601885a1037a01a4281801d0b0602ec0e082a120a6176c2358f05080e136a018c01d16c20b1c281800b006201c44cc88d7026628cc0a9810b1df101c601880690b16007400580710b52148c2c188d7150a0aac4e98a310cb20802038c0310e6a0b1c034801d0016235c046839d055623bc09989d11df20ef42c289bd1bd63df40c7889e80d301a400e800b16c21694683804080d301a4038409183e607dc554406980d2007417e81f303ee007400582b3011f0b1c0468d0914ba04cc55580df0c6901fe03a802b03d22612038c2ad000d01a6159803100bb2d8400e4031801601c200ec06900ba09e400e800b0062186202ec069055601fc034801d0016000c018808f0122235c04c805d144227b40fe8a1880bb02bc06e807500ba41cc65a80a90cb202d44f38a3f138a054c08740b58b1e189c4fb81fd146102be4ec89c903fa274a02ec1e903aa0174010899901a6260a04cc2af00d10246005801d0062023c06e807f03aa000c4ea80f7025628e451b8a2301a626fa047c78f00d101fe159806980160074026c1ef004b00c44fe401d8062002c00e82af05560acc00d802b004a01a44d389b1009a266a034c00b055e006c022c1cd20d6235c20e4025801600c400e82ab00560acc1578025134e25fc4ce89b1133604d446b89aa804b0abc005800300d2002c0188a17055e0aac15988d700360e743c788ef09f60092019c9d5132628dc5168135137d009600d800b02661a6401880af0006035c04789d1030e3bf48118e011f223edc16c80ed059a0554750804501562b4a00ec0310016009400e807f0552006c019827b012100ce03f82a90036009400580030062026422880330839026603f82a9003600740128031001602464d389b11336267c026c4b30426010e839804d088900ce154804308a20da40b9813b04362784019911d04263d1203fc01d004a002c0018031005601fc0668973134e268c0e4899d13620e34064407f801600c4015801d004a000c066809900fe269c0e4899d136631c4060407f8016288c03f838d0062026403a800320e6222c78181cd015202d408182810172035c05789d101b616bc0a98091017e28da06dc85910c6411440285850b864392066c01d004a338c15a401d801600c401280cd1352002c158801b055a13d4839888b1e0601340e680b501d6007414090ab06d20912066cca9004903268398a230152188c4cd40c18b0226c205fc5eb137d02e64e789fb13da04544dd4091800600c42d280390a46054c1c6809113e1023e0188a2880ff00c411d89ca80fb28040fa8992806727144df89b7011e26d2015c075000e267a012c07d00170064157800a803300940f48018804b00cc05c8b270172009404a800b05520ac41d381070d3200ac76c8edf064e01fc26f837f07020394209829f010e0f0428d859b086d00ae05c800b020e323400582b10172030408382a900562f3431d80190bfe15b409388a50fea03e2015c00b055203040158107019618ec1d382b10bfe04648668659179a02fc6508c991886088c016405184463232012c00b056217fc15483a7020e18ec01282151db23b7c26c838107560394073843700fe0144143865919162f3405fcc8d044621fa012c00b020e0ac400c856d004a032431d85ff0b5e30ec42c9045017e3232012c00b074e048c2d282b1099a17fc154835f0e3a0f24772815904de045c2a880e501b6039c0d48419070a0b0423780250d9601441438667019a0ce420f811118d9048e00582b10232169426685ff0192405a07cc5af01ab09dc64340cb8b8a2f4c1da8c44819331b42948c86817307d400c407f82b606aa01ac1c303d2034200cc00b0562002c157800b14462aa400c80c8805b0ae406a4019801602e4554800b020e002c05c8ad1001602e401a80f90196057c154801914ea2b4c07a865909ed00662b5800b055202e4015838d0196048c01680c1003204f40ad8433067e29d403f90e4827b) (ReplayFast.packedGroup 6 0x9401a87610052126c00f804703de058a023c5bf003e1d8400b802f000e3b641bb81010ec2011c0fa8a6a808f23bc10987610b5607d47948227154500d61588017005e2ffc01a80290936009400f806b006a00a424d8025003e3d5401280290936007c06585bf008e2c5c0f48a94808f0e4c12985ab0096089c1a18d99023900d60148017005e001c76c837711de00d201ec393042600f201acedf170a16b40748d00803f06ec00f83a91d3a32d4839888b07a6018a014c017006a009417e80270ec200a201ac017004a009c3b0803503de2d6201ac017004a009c3b080490472013c014c1f515bd009623e8017004a00a4026803503ee07bc03e8973135900d6500804718f9009600b802f004a013460f4025802e009401a80ad009b0574626837f06ee021c03787d50bb900d601280171d3a32d451184ed00e641cc44586d70cb205740548103013207bc5c488bf187d009e00b8c86804b005c0de83310052168407990530456015c13f80a502a2262c2b280b70b0e2b3200bc0170556009c01287630bad009601280270cae322a013c0170556005c13d8027006a1d8c0974035802e09ec01380250069009e00b82ab00ee1d8c0444017802e025403a8025009a009c04fc09f01622a42013c027073a21cc05740b98266266456c807102120d42057c095004e005c057875d009a02e40f9804d004e025400b80af0eba02e403a88d70266009415288d71466042c4ec8395036e0abc34c8187138a354c27840b9873a266453f8aa3006e050404690c914d6196409f40af804e0e74439802711ae005c04a8025009a02bc0f98025012a28a2057cae318ba265c07d8ad6802f005c3c78026802f005c0038095014301d405081ed1615028603a89e0813f07cc03f4017812a013404f80a121ba005c86d40a1804e0f1430d804d012a027c15780a1015e02d60f48942815f291c0f689868143009c04a804d073a01d447785ab0042089c1098f28813f009c04a8503066902560138799012a027c3ae8027009a028400382bb152607a458a40a1804e0abc1b38095013e1d7402682c701660e7446b88ef014229fc0f48b0281431d7405081e9058e29ac0388aa30726094c5c840a194ae2c8c5a98af1036e0e541a1810b04a6084c6bb8138813f009c3cc8027004a013404f800705762a440f48b12813f009c1578367012a009402682c7013e0e7454b88ef0756028453e81e91601028605081b703d20e545ae8aef1642094c1a1811c814331745348a550572089c1a182530726084c3c9409f8166009a04ac02700f30f1454b4077804a01345684027804e009402685030b4a010404a87630eba027c0f9863f1396041c30980f320a608ac13f8077136e27a437b867b019e04ec4ff83b500f1027e4c48ab3006e184c2d0905307a20a842c1848c812b209c0f981f7156101b63b18ad0804f009402680270ec607d4568406b94de07a457a404b851e058a013c04d0486009c5934015802a04da013c04b0eba009c0838c8c804f0094025875d009a3234281827f00ae05440138007058e01b4554404b804a322a01ec2b906860782015c02b0426266a01cc213148100961598025009600f4035876103d22c9c1638038807b013401e8761155100f6012804d00962acc16381ef02c600e605e8006804b00943b0804b009a0862012c03d00723424012408b860201ec2f940398a06169401e8039009a04cc2d680851de6130c0124085860201ec0f98a82807b02142bf82eb040e022c2648645012a119401e84090b56339a045c0850afe0bac281804b040e0934684879d0dd21ebc2698513007a19842ac8669109e0df42af81910c7a16ac2d686c105d9021604285830cda1ce404684c3009a140c15687bd043a2aa40458645012a027c23286c50a46031c49d810b19c216b4779408b8b9e162c12f8c85099e06dc36b85ad0116042c24e8833107a1ec441680a907e6129c30684691a8e153a04fc4c918022e1c10985a70235021604284c90c8a025423383210b56046a042c2b1170a0134044825f190a31b42e7808518f1022e00380c2810b133c1f78bff021602144174089809a2aa203dc10502122aaa025c04b009a01ec014812880f7012c01480248097012c02682d28097012c0268241013e11f40fa83d7050a03cc829822b04fe1bdc33d80cf02762b2c5308a7500f30434194911480971d0c34f876711561ee41208029013e012c0bc81f900db31e45938b85190a2ffc079827f105e1bdc09d831c80bf29741098a82809b01ec2c38cb50cb2013402f8ea504f2288c83d906f009202a4081806d00ea1e3c15280790eba279c45f89c480f301d40cc88bf138501b665a8e9d0c02013402f8ea5144619e42ed858720de41ec13c81bb0a061694742811f0226136c2b1405f809a01b402f8b610315017e5b08ca900f601b403a804d14460a7402f406d809a288c03d8b611d0a32cc14e805f0c9e3a7465a86df0506222c08990730a06136c0e581030152196436b85a50b46001c03c80890ec61d84634806d17dd02260038393015e33b429184cf191613ac3ae88391d5a2f4a02fc88b020632d483980a90cb23a7436b89730586017c3b18c5d03de2c0457780b51625017e6768bcd0a0603545ff8c85170a133c129839309d61084135404d85660bf4026804900be17f417e802500bf))) (q (q (ReplayFast.packedGroup 6 0x273401a8009013a0acc155800500a2016c01180550dbe003444b878f002e0c9438f8133000205c429d80ef02f501460cf8008809f0aac0028b62809b21a4004404b91c6084c6c3404984c21c8c30a805b0cf2176c38f4027887e009a023c441004d011621e8026808714940134041886a009a01fc431004d00f621480268077109c0134039884a009a01bc449004d00d60d180088067174c2e480050cf100c633e8058805f06cc0b68000805712c401340139126004c200401982f20062012c189004d005e00b8367033e01543cc800500b61b9c323809280370ff4364801a80471ba43ce84031a1e08142dc401b8dce185200cc08b00f62a0a005c0050569001e0f28aa8800b002404e800705620abc6458007000a0ac40054007800e0022002cc4b0009004e30383dc800f312c00980058af200142cb800680270aa401285390042004c1578c79055e0aa45e68027055e0aa429c80250042004c1588c8507de006433d80510b3216e4172809b004603a464384bd0056149400d401998960abc01382a9004a14e4010801300322aa4642857107de00c443e87c1106a00bc09084170a92071427786d71a1500c631c86af005f19642bc8332804f008418b4013898203140788013004d00ae01f83fd06ee172a014c5b90011009e2bb885f0932156c736402585ae0022011c5990702095412c840b029d00860bf8008803f19f462f401b9f3e3fc41468ec0803312c463c401798e60022000c0010249003e0008060801b0004002800c8017000466840078002001c006400980020032003c1a518e6001c2bc817f0b7216d426084c70ab2003c00585b9098e1304256800903ce2cdc32d8b0b16661edc5a1400b95a62b445668abf0ebe196c55a8acb07de14947fb86c92059001e003800b02fe00642bc85b90b6a16240bf801b002d007635584191eda33840d5401b895a0e9c39f865901ea0aa40f38afa8033079c5a5401783ce2b9a005c00b000d003e37487af0f39002e0bf800998e6079c5a4400782fe2b345268c7315a22b4c2dc84ad0af2001c1548a60800f164c53083a70e7e196407a8a74800713042dc4001800207d40fb800b000e263a000c001003a000c683801a8007003c00581f3038600040018009035e00c4155807c8013169415580408007003c0058017003600641e1800103e600c40e1807f00ea0074001839d0b061e3c0048a850e7a0f7c2ea86590e4600cc4ea8147006a26fa00cc001011a007200bc001003a07a40f981c300061694020899d136604b43c7808d0cfa007c05a400b8002002a007c00f0002005c683801c802f003c0038001001600744c48019011e2a0a007c00700360aac568801700061a64000800b00ea003c53a8001001619f446b81331dfa064c817401f8106008200dc0070002002c2f040178006001c559801700330004005801b00e9005e00180070002002c4cc839d003a160c549808d11ae04cc00b8ea900e23b9a00bc109020a2b62007c00100d1000e007800700060242007c00700060004007801700620cc403e40178006000400c400f800e000c06c400780020172001c2ab0002000c003800b0141000e1e28023073a0b1c001800f0002005c0bc8097041e02342c1859d007607b437f8f1304f204ac01c852b1ef9005e0078001001609e44c7400f835a003c0598334801f07cc46b81c3058e0e741e281e90dfe2a5c3c7899d13560ba415789430c36042c113802b11de3b4a001c0f30dfe09fc11580a301fa1c8c44c82751a19000600f80290002000c752800f004e009400b82ab005e027a000c029003e005c1b382af055600bc1938000806706f403383c104ea0b12007c01f05560e74014800f0006160c39e82c7011a1ef410e8ea511ae009c01285ab0b5a00cc16383df078604b43ae80470c3d00ce39382cb19ce03bc176400f803e00a4155839d06b616fc1b382af058e000600785ab0b5a093c077823d000100a600f8017004a009c46b85a50b5616b415d802900663a943de808d025614bc10e80ff03d20004587821315d500ce0138025002e01240198a390eba28da019c017003e009401385ab0b5a00a43c782bb0556235c1b382af006614bc0f48b3b15d62c745a6803d161d00ce14e9073008608d407680eb047d00a63c782bb0556235c1ce82af078602cc27d81470d3223bc1ef80290b061cf4393901301de339a014c007009201140198a1a804b007c00b81ad00523a940128335025500d612983950426099c3e287d105ee07cc4f94029803e06b400b802504f200dc51240278566007a012c079003f00a400f8641004a0cc40148763003e009c5b08034804f00940148763003e0cc4013806d03d22d2201ac1ef01a100a600f85d9004a313c00f8029011a0ad2014c025003e009c5548331025d009e2c381b50335009600b801f0a62009a00fc2ad004a005c017804b0ec2309401a804b0ec2005c0178029003e000c15880250b4a138425b83050ee201341b481f50171012e00f8029000600d402585a5096e013602083790e2e05ac2f782cb01c5012e014801f0006012c4e582fd03e629ba025c01f0b4a00d40208035002e00bc014801f00060ac400384e1096e0c1409983770ee2078c1b4804b13d22dd403d83a4809704cc26185ad010a089c774404783e602e201ac029003e0bf4001401f8562) (ReplayFast.packedGroup 4 0x8c00d400d80120014000800d006a00a407784cb003a06942bc80490066007c0078027005600dc0238fda805700ac7264027807e010401d8e44801f009c0078e5d0072391a007c00f007a3fb2013cfdd200e009c72740338e4e113432380330e71007e00f900b1ca2011c7ef401d86ca008c00e4035813a0022006c00d0063225c004400d801a000200ac37b11360a9a006c009004200342dc809d01de03b401181b1005e41cc00a402d968607940f58aaa805739040228e4e803f007c01f80391ff1007e813803b1fe9005e004809d002e0acc155800500462adc02a819f02fe003444b878f0d321b5c3b88659009a00ac00f8031005a06e401a85930086133c0a282b9076a089c1a183110fd21fb43e387dd10860fb428786fb174900d65d088e3199d00b614a8035005a012c5754035876a2bc4129821305ee0d0c6c38d8b054500c65858c250062307a00fc771003e2fc462c8b790086084c7bd402b800a002455b817f002e2d0c62b81b91992307433e88e3005a2e9a00bc00910d2002455b802b001202741558005002e2da453f802300aa003444b878f17ce1b5c5de8beb179215c40858043099e05f470f84ea80571e440044017809e0aac53a803505560024015809d112e16e42608af9002e0794000402b80120274238802b0156)) (q (ReplayFast.packedGroup 3 0x219400081eb0002005c00340038012001404e8002800b002c006801b001215e40008017000a1c040088527001d004600c817902663b740f2805e801f006c00b8001004200b2006c00b03d60002005c00b00360084526400b8002008400b81f1164d000e01180088003002400180090002003400e8029098e03bc26580e90606004400b800b001206940098081001e0092009c3c7003e009420080150025007e43586fd0d563d62008c01108320094029835f005d007600485b90012005c26384cb01d2019400583c702860d7c3b580a7054e08bc32385fb0a210036006801b978200a2006c009112e00d4004800d001f) (ReplayFast.packedGroup 1 0x1880030002008400281eb1689001600180170062321a001c0090b72002c001800901da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28684 : (runProg 6 (evenMask 217) (s28684,get4 s28684 0) p28684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h72 h80 h84 h88 h103 h108 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,Z7770,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5006,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z5601,Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R Z6697 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1137 88),Z5115,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1940,Z5721,Z1940,Z1940⟩,⟨Z2809,Z6955,Z2809,Z2809⟩⟩,⟨⟨Z455,Z4238,Z455,Z455⟩,⟨Z1358,Z5231,Z1358,Z1358⟩,⟨(R Z2188 u108 108),(R Z6026 u128 128),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3023 u60 60),Z7309,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z569,Z4906,Z569,Z569⟩,⟨(R u93 Z1490 93),Z5454,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),(R Z6375 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3351,Z7554,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3671,(R Z7811 u128 128),(R u65 Z27 65)⟩,⟨(R Z933 u84 84),Z5028,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1818,(R (R Z5627 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R Z6799 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1181 88),Z5133,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1971,Z5749,Z1971,Z1971⟩,⟨Z2842,(R Z7033 u128 128),Z2842,Z2842⟩⟩,⟨⟨Z498,(R (R Z4484 u39 39) u103 103),Z498,Z498⟩,⟨Z1391,Z5254,Z1391,Z1391⟩,⟨Z2241,Z6114,Z2241,Z2241⟩,⟨(R u124 Z3080 124),Z7490,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z593,Z4925,Z593,Z593⟩,⟨(R u93 Z1532 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2424 109),Z6434,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3422,(R Z7604 u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z993 20),Z5058,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1834,Z5658,Z1834,Z1834⟩,⟨(R u124 Z2665 124),Z6839,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u72 Z287 72),Z4084,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1292 93),Z5158,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2071 72),Z5802,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u88 Z2882 88),(R Z7130 u108 108),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z522,Z4564,Z522,Z522⟩,⟨Z1414,Z5284,Z1414,Z1414⟩,⟨(R u45 Z2301 45),Z6182,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7519,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4961,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z5522,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z6554,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3505,(R Z7696 u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R (R Z5094 u39 39) u103 103),Z1095,Z1095⟩,⟨(R Z1866 u108 108),Z5688,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2762 126),Z6869,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u72 Z334 72),Z4162,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1330,Z5186,Z1330,Z1330⟩,⟨Z2150,Z5954,Z2150,Z2150⟩,⟨(R u124 Z2976 124),Z7210,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z548,(R (R Z4648 u39 39) u103 103),Z548,Z548⟩,⟨Z1451,Z5421,Z1451,Z1451⟩,⟨(R u109 Z2324 109),Z6258,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3274,Z7535,Z3274,Z3274⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4983 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5561 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6634 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3568,(R Z7740 u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R (R Z7781 u108 108) u128 128),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5012,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1786 u39 39),Z5607,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),Z6748,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3852,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1148,(R (R Z5119 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1947,(R (R Z5727 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2818,(R Z6991 u128 128),Z2818,Z2818⟩⟩,⟨⟨Z475,(R (R Z4338 u39 39) u103 103),Z475,Z475⟩,⟨Z1369,Z5238,Z1369,Z1369⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,⟨(R u124 Z3028 124),(R Z7313 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z573,Z4910,Z573,Z573⟩,⟨(R u93 Z1496 93),Z5458,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z6386,Z2382,Z2382⟩,⟨Z3372,Z7558,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R Z7823 u108 108),(R u65 Z31 65)⟩,⟨(R u20 Z944 20),(R (R Z5032 u39 39) u103 103),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1822,Z5634,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z6807,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z3888,Z247,Z247⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5140 u39 39) u103 103),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1975,(R (R Z5763 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2852,Z7084,Z2852,Z2852⟩⟩,⟨⟨Z502,Z4526,Z502,Z502⟩,⟨Z1395,Z5261,Z1395,Z1395⟩,⟨Z2247,Z6134,Z2247,Z2247⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z7494 u108 108),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4929 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5489,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u16 Z2453 16),Z6502,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3452,(R Z7612 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1003 20),Z5062,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1838,(R (R Z5664 u39 39) u103 103),Z1838,Z1838⟩,⟨Z2681,(R Z6847 u128 128),Z2681,Z2681⟩⟩,⟨⟨Z291,Z4103,Z291,Z291⟩,⟨Z1309,Z5164,Z1309,Z1309⟩,⟨(R u72 Z2075 72),(R (R Z5822 u39 39) u103 103),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u49 Z2895 49),Z7165,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z534,(R (R Z4590 u39 39) u103 103),Z534,Z534⟩,⟨Z1419,(R (R Z5288 u39 39) u103 103),Z1419,Z1419⟩,⟨(R u45 Z2306 45),(R Z6206 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3233,Z7523,Z3233,Z3233⟩⟩,⟨⟨Z714,Z4967,Z714,Z714⟩,⟨(R u93 Z1591 93),Z5531,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),(R Z6574 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3530,(R Z7711 u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1118 u24 24),Z5098,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1871,Z5704,Z1871,Z1871⟩,⟨(R u126 Z2771 126),(R Z6877 u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4172,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1343,Z5215,Z1343,Z1343⟩,⟨Z2158,Z5974,Z2158,Z2158⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7219,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z556,Z4656,Z556,Z556⟩,⟨(R Z1460 u84 84),Z5430,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2330 45),Z6278,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,(R Z7539 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z781 16),Z4991,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5572,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,(R Z6646 u108 108),Z2522,Z2522⟩,⟨Z3574,Z7744,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7798 u108 108),(R u65 Z19 65)⟩,⟨Z883,Z5016,Z883,Z883⟩,⟨(R Z1791 u39 39),Z5613,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2577 49),Z6754,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3857,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1170 u24 24),Z5123,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1956,Z5733,Z1956,Z1956⟩,⟨Z2831,(R Z7009 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z485,Z4350,Z485,Z485⟩,⟨Z1381,Z5242,Z1381,Z1381⟩,⟨Z2232,Z6062,Z2232,Z2232⟩,⟨(R u124 Z3032 124),Z7317,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4914,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1503 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),Z6406,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3380,(R Z7563 u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R (R Z7831 u108 108) u128 128),(R u1 Z36 1)⟩,⟨Z982,Z5038,Z982,Z982⟩,⟨Z1826,Z5643,Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z6813,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4052,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5144,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2042,Z5770,Z2042,Z2042⟩,⟨(R Z2864 u24 24),(R Z7088 u108 108),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z507,Z4534,Z507,Z507⟩,⟨Z1406,Z5267,Z1406,Z1406⟩,⟨Z2257,Z6150,Z2257,Z2257⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z7500 u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4933,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1556 29),Z5499,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6518,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3458,(R Z7622 u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3732,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u20 Z1011 20) u24 24),Z5067,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1850,Z5671,Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z6854,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4134,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1317,(R (R Z5168 u39 39) u103 103),Z1317,Z1317⟩,⟨(R u109 Z2110 109),(R (R Z5828 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),(R Z7181 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z539,Z4604,Z539,Z539⟩,⟨(R u20 Z1427 20),Z5294,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2313 109),Z6218,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3255,Z7527,Z3255,Z3255⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4971 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1595 93),Z5537,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),Z6594,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,Z7725,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1122 88),Z5105,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1924,Z5711,Z1924,Z1924⟩,⟨Z2776,Z6946,Z2776,Z2776⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4210,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1349,Z5221,Z1349,Z1349⟩,⟨Z2162,Z5994,Z2162,Z2162⟩,⟨(R u126 Z2989 126),(R Z7247 u128 128),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z561,Z4676,Z561,Z561⟩,⟨(R u29 Z1474 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),Z6350,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3324,Z7543,Z3324,Z3324⟩⟩,⟨⟨(R u16 Z789 16),Z4995,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1733,(R (R Z5590 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u49 Z2527 49),Z6658,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3591,(R Z7750 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7803,(R u65 Z23 65)⟩,⟨Z927,Z5022,Z927,Z927⟩,⟨(R Z1813 u103 103),Z5620,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6772 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u88 Z1175 88),Z5129,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1963,Z5739,Z1963,Z1963⟩,⟨(R Z2837 u103 103),(R (R Z7021 u108 108) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z491,Z4426,Z491,Z491⟩,⟨Z1386,Z5249,Z1386,Z1386⟩,⟨(R Z2237 u108 108),Z6090,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3038,(R Z7352 u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u16 Z582 16),Z4920,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1527 93),Z5476,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),(R Z6421 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3386,Z7582,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R Z7845 u128 128),(R u1 Z40 1)⟩,⟨(R Z986 u84 84),Z5046,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1830,Z5654,Z1830,Z1830⟩,⟨(R u20 Z2647 20),(R Z6832 u108 108),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z281,Z4074,Z281,Z281⟩,⟨(R u29 Z1255 29),Z5152,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5791 u39 39) u103 103),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2872,Z7092,Z2872,Z2872⟩⟩,⟨⟨Z511,Z4556,Z511,Z511⟩,⟨Z1410,Z5278,Z1410,Z1410⟩,⟨(R Z2268 u60 60),(R Z6166 u128 128),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7515 u108 108),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4956,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6538,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3475,Z7688,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R u93 Z1077 93),Z5088,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,(R (R Z5681 u39 39) u103 103),Z1857,Z1857⟩,⟨Z2734,Z6858,Z2734,Z2734⟩⟩,⟨⟨(R Z326 u39 39),Z4150,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1324,Z5177,Z1324,Z1324⟩,⟨(R u109 Z2122 109),Z5842,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7206,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z544,(R (R Z4632 u39 39) u103 103),Z544,Z544⟩,⟨(R u124 Z1443 124),Z5302,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2318 109),Z6238,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7531,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z741,Z4978,Z741,Z741⟩,⟨(R u16 Z1625 16),Z5547,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2514 113),Z6614,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3542,Z7733,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1132 88),Z5109,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1930,(R (R Z5717 u39 39) u103 103),Z1930,Z1930⟩,⟨Z2783,Z6951,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z440 65),Z4229,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z5226,Z1354,Z1354⟩,⟨(R Z2183 u108 108),Z6010,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3012,(R (R Z7277 u108 108) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z565,Z4706,Z565,Z565⟩,⟨(R u93 Z1485 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6362,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3333,(R Z7547 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5001,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1749,Z5597,Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z6674,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3596,Z7757,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,Z7772,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5007,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,Z5602,Z1762,Z1762⟩,⟨(R u113 Z2554 113),(R Z6706 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z139,Z3843,Z139,Z139⟩,⟨Z1138,Z5116,Z1138,Z1138⟩,⟨Z1943,Z5724,Z1943,Z1943⟩,⟨(R Z2813 u39 39),Z6956,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z459,Z4250,Z459,Z459⟩,⟨Z1359,Z5234,Z1359,Z1359⟩,⟨Z2189,Z6034,Z2189,Z2189⟩,⟨(R Z3024 u60 60),Z7310,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4907,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1491 93),Z5455,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6378,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3352,Z7555,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7814 u128 128),(R u65 Z28 65)⟩,⟨Z934,(R (R Z5029 u39 39) u103 103),Z934,Z934⟩,⟨Z1819,(R (R Z5628 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z6800,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,Z5137,Z1190,Z1190⟩,⟨Z1972,(R (R Z5753 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2845,Z7039,Z2845,Z2845⟩⟩,⟨⟨Z499,Z4494,Z499,Z499⟩,⟨Z1392,Z5257,Z1392,Z1392⟩,⟨Z2243,Z6118,Z2243,Z2243⟩,⟨(R u124 Z3082 124),Z7491,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z594,Z4926,Z594,Z594⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5483 u39 39) u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2433 u103 103),Z6438,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3427,(R Z7605 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z997 20),Z5059,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1835,Z5659,Z1835,Z1835⟩,⟨(R u124 Z2668 124),Z6840,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4090 u39 39) u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1293 93),Z5159,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u72 Z2072 72),Z5807,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u88 Z2885 88),Z7147,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z524,Z4568,Z524,Z524⟩,⟨(R u20 Z1415 20),(R (R Z5285 u39 39) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2302 45),Z6194,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3211,Z7520,Z3211,Z3211⟩⟩,⟨⟨Z671,Z4962,Z671,Z671⟩,⟨(R u93 Z1582 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2496 49),Z6558,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3510,Z7697,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,Z5095,Z1114,Z1114⟩,⟨(R Z1868 u108 108),Z5693,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2763,(R Z6873 u128 128),Z2763,Z2763⟩⟩,⟨⟨(R Z352 u103 103),Z4165,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1333,Z5189,Z1333,Z1333⟩,⟨Z2151,Z5958,Z2151,Z2151⟩,⟨(R u126 Z2978 126),Z7211,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z550,Z4649,Z550,Z550⟩,⟨(R u124 Z1452 124),(R (R Z5423 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2326 109),(R Z6266 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3284,Z7536,Z3284,Z3284⟩⟩,⟨⟨Z776,Z4986,Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5565 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6637 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3569,(R Z7741 u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,Z7785,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5013 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1787 u39 39),Z5608,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),Z6750,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3854,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1161,Z5120,Z1161,Z1161⟩,⟨Z1948,(R (R Z5728 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2820,(R Z6994 u108 108),Z2820,Z2820⟩⟩,⟨⟨Z478,(R (R Z4340 u39 39) u103 103),Z478,Z478⟩,⟨Z1370,(R (R Z5239 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2199,Z6047,Z2199,Z2199⟩,⟨(R u124 Z3029 124),Z7314,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z574,Z4911,Z574,Z574⟩,⟨(R (R u93 Z1499 93) u125 125),Z5459,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2383 45),Z6387,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3373,Z7559,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,(R Z7825 u108 108),(R u65 Z32 65)⟩,⟨Z962,(R (R Z5035 u39 39) u103 103),Z962,Z962⟩,⟨Z1823,Z5637,Z1823,Z1823⟩,⟨(R u113 Z2613 113),Z6810,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3892,Z267,Z267⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5141,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1976,(R (R Z5764 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2857,Z7085,Z2857,Z2857⟩⟩,⟨⟨Z503,Z4528,Z503,Z503⟩,⟨Z1396,Z5262,Z1396,Z1396⟩,⟨Z2249,Z6138,Z2249,Z2249⟩,⟨(R (R u124 Z3100 124) u128 128),Z7495,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4930,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1553,Z5490,Z1553,Z1553⟩,⟨(R u16 Z2454 16),(R Z6506 u108 108),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3454,(R Z7613 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3727,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1004 20),Z5064,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1845,Z5666,Z1845,Z1845⟩,⟨(R u49 Z2682 49),Z6848,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z293,Z4104,Z293,Z293⟩,⟨Z1310,(R (R Z5165 u39 39) u103 103),Z1310,Z1310⟩,⟨(R u72 Z2076 72),(R (R Z5823 u39 39) u103 103),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2921 113),(R Z7166 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z536,(R (R Z4592 u39 39) u103 103),Z536,Z536⟩,⟨(R u20 Z1421 20),(R (R Z5291 u39 39) u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2308 45),Z6210,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3234,(R Z7524 u108 108),Z3234,Z3234⟩⟩,⟨⟨Z715,Z4968,Z715,Z715⟩,⟨(R u93 Z1592 93),Z5533,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z6578,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,(R (R Z7717 u108 108) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1119 u24 24),Z5101,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1905 109),Z5708,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,Z6887,Z2772,Z2772⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4174,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1344,Z5216,Z1344,Z1344⟩,⟨Z2159,Z5978,Z2159,Z2159⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7220 u108 108),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z557,Z4660,Z557,Z557⟩,⟨(R u29 Z1469 29),Z5432,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z6282,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,Z7540,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z783 16),Z4992,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5576,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z6649 u108 108) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3575,(R Z7747 u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7799 u108 108),(R u65 Z20 65)⟩,⟨(R u20 Z894 20),Z5017,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1799,Z5616,Z1799,Z1799⟩,⟨(R u49 Z2578 49),(R Z6757 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z182,Z3861,Z182,Z182⟩,⟨(R Z1171 u24 24),Z5126,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1957,Z5734,Z1957,Z1957⟩,⟨(R Z2834 u103 103),Z7012,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z486,(R (R Z4390 u39 39) u103 103),Z486,Z486⟩,⟨Z1382,Z5243,Z1382,Z1382⟩,⟨Z2233,Z6070,Z2233,Z2233⟩,⟨(R u124 Z3033 124),Z7318,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4915,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1505 29),Z5468,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6410,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3382,Z7578,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,Z7833,(R u1 Z37 1)⟩,⟨(R Z983 u84 84),Z5041,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1827,Z5646,Z1827,Z1827⟩,⟨(R u113 Z2617 113),(R Z6817 u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z273 u8 8),Z4054,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5147,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2044,Z5779,Z2044,Z2044⟩,⟨(R Z2866 u24 24),Z7089,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z508,Z4536,Z508,Z508⟩,⟨Z1407,(R (R Z5269 u39 39) u103 103),Z1407,Z1407⟩,⟨(R Z2263 u60 60),Z6154,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7512,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4936,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1557 29),Z5502,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6526,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3469,Z7625,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z5068,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,Z5675,Z1851,Z1851⟩,⟨(R u113 Z2719 113),(R Z6855 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4138,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1321,(R (R Z5171 u39 39) u103 103),Z1321,Z1321⟩,⟨(R u109 Z2115 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),Z7202,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z541,(R (R Z4624 u39 39) u103 103),Z541,Z541⟩,⟨(R u20 Z1430 20),Z5297,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2314 109),Z6219,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7528,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z721 u80 80),Z4972,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1604,Z5541,Z1604,Z1604⟩,⟨(R u113 Z2511 113),(R Z6598 u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3538,(R Z7726 u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1124 88),Z5106,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1925,Z5712,Z1925,Z1925⟩,⟨(R u126 Z2777 126),Z6948,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z406,Z4212,Z406,Z406⟩,⟨Z1350,Z5223,Z1350,Z1350⟩,⟨Z2171,Z5998,Z2171,Z2171⟩,⟨(R u126 Z2990 126),(R Z7265 u108 108),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z562,Z4689,Z562,Z562⟩,⟨(R u29 Z1477 29),Z5438,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z6351,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3326,Z7544,Z3326,Z3326⟩⟩,⟨⟨(R u16 Z790 16),Z4996,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1734,Z5591,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z6662,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3593,(R Z7751 u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7804,(R u65 Z24 65)⟩,⟨(R Z930 u84 84),Z5023,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1814 u103 103),Z5621,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),Z6793,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1177 88),(R (R Z5130 u39 39) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1966,Z5742,Z1966,Z1966⟩,⟨(R Z2838 u103 103),Z7027,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z492,(R (R Z4438 u39 39) u103 103),Z492,Z492⟩,⟨Z1388,Z5251,Z1388,Z1388⟩,⟨(R Z2238 u108 108),Z6094,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3043,(R Z7376 u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u16 Z583 16),Z4922,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1529 93),Z5477,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),(R Z6422 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3390,Z7584,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,Z7846,(R u1 Z41 1)⟩,⟨Z988,Z5047,Z988,Z988⟩,⟨Z1831,(R (R Z5655 u39 39) u103 103),Z1831,Z1831⟩,⟨(R Z2649 u60 60),Z6833,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z282,Z4078,Z282,Z282⟩,⟨(R u93 Z1281 93),Z5153,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5792 u39 39) u103 103),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u88 Z2873 88),Z7093,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z512,(R (R Z4557 u39 39) u103 103),Z512,Z512⟩,⟨Z1411,Z5279,Z1411,Z1411⟩,⟨(R u45 Z2298 45),Z6170,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7516,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4957,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),Z5516,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z6542 u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3496,Z7689,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z5090,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R (R Z5682 u39 39) u103 103),Z1860,Z1860⟩,⟨Z2750,(R Z6862 u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u72 Z328 72),Z4152,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1327,Z5178,Z1327,Z1327⟩,⟨Z2133,Z5843,Z2133,Z2133⟩,⟨(R (R Z2968 u60 60) u62 62),Z7207,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z545,(R (R Z4634 u39 39) u103 103),Z545,Z545⟩,⟨Z1445,Z5306,Z1445,Z1445⟩,⟨(R u109 Z2319 109),Z6242,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3263 u125 125),(R Z7532 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z771 u80 80),Z4980,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1628 u24 24),(R (R Z5551 u39 39) u103 103),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2515 113),(R Z6625 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3563,(R Z7734 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1133 88),Z5110,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1934,Z5718,Z1934,Z1934⟩,⟨Z2787,(R Z6952 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),Z4232,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R (R Z5227 u39 39) u103 103),Z1355,Z1355⟩,⟨(R Z2184 u108 108),Z6014,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3018,Z7285,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z566 16),Z4718,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),Z5448,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),Z6366,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3335,(R Z7548 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5003,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1756,Z5598,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6678,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3613,Z7761,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z7775 u128 128),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5008,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,Z5603,Z1763,Z1763⟩,⟨(R u113 Z2555 113),(R Z6724 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z141,Z3847,Z141,Z141⟩,⟨Z1140,Z5117,Z1140,Z1140⟩,⟨Z1945,(R (R Z5725 u39 39) u103 103),Z1945,Z1945⟩,⟨Z2815,Z6957,Z2815,Z2815⟩⟩,⟨⟨Z471,Z4332,Z471,Z471⟩,⟨Z1360,Z5235,Z1360,Z1360⟩,⟨Z2196,Z6038,Z2196,Z2196⟩,⟨Z3025,Z7311,Z3025,Z3025⟩⟩,⟨⟨(R u16 Z571 16),Z4908,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1493 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6382,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3355,(R Z7556 u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,(R Z7816 u128 128),(R u65 Z29 65)⟩,⟨Z936,(R (R Z5030 u39 39) u103 103),Z936,Z936⟩,⟨Z1820,(R (R Z5631 u39 39) u103 103),Z1820,Z1820⟩,⟨(R u113 Z2604 113),Z6801,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,Z5138,Z1193,Z1193⟩,⟨Z1973,Z5757,Z1973,Z1973⟩,⟨Z2846,Z7054,Z2846,Z2846⟩⟩,⟨⟨Z500,(R (R Z4522 u39 39) u103 103),Z500,Z500⟩,⟨Z1393,Z5259,Z1393,Z1393⟩,⟨Z2244,Z6126,Z2244,Z2244⟩,⟨(R u124 Z3087 124),Z7492,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z599,Z4927,Z599,Z599⟩,⟨(R u93 Z1534 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z6494,Z2435,Z2435⟩,⟨Z3430,Z7607,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z998 20),Z5060,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1836,Z5662,Z1836,Z1836⟩,⟨(R u124 Z2671 124),(R Z6841 u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4092 u39 39) u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1304,Z5160,Z1304,Z1304⟩,⟨Z2073,(R (R Z5818 u39 39) u103 103),Z2073,Z2073⟩,⟨(R Z2887 u128 128),(R Z7151 u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z531,Z4570,Z531,Z531⟩,⟨Z1416,(R (R Z5286 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u45 Z2303 45),Z6202,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3216,(R Z7521 u128 128),Z3216,Z3216⟩⟩,⟨⟨(R u16 Z682 16),Z4965,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1583 93),Z5525,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2499 49),Z6562,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3527,(R Z7704 u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1116 u24 24),Z5096,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1869 u108 108),Z5697,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2768 126),Z6874,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4166,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1335,Z5211,Z1335,Z1335⟩,⟨Z2152,Z5962,Z2152,Z2152⟩,⟨(R u126 Z2979 126),Z7213,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z551,Z4652,Z551,Z551⟩,⟨(R u124 Z1455 124),Z5424,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6270,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R (R Z3285 u60 60) u62 62),Z7537,(R (R Z3285 u60 60) u62 62),(R (R Z3285 u60 60) u62 62)⟩⟩,⟨⟨(R u16 Z778 16),Z4987,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5566,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2520 113),(R Z6638 u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3570,Z7742,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,Z7789,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5014,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u39 39),Z5610,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,Z6751,Z2575,Z2575⟩⟩,⟨⟨Z176,Z3855,Z176,Z176⟩,⟨Z1167,Z5121,Z1167,Z1167⟩,⟨Z1950,(R (R Z5731 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2822,Z6996,Z2822,Z2822⟩⟩,⟨⟨Z481,Z4345,Z481,Z481⟩,⟨Z1375,Z5240,Z1375,Z1375⟩,⟨Z2209,Z6050,Z2209,Z2209⟩,⟨(R u124 Z3030 124),Z7315,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z575,Z4912,Z575,Z575⟩,⟨(R u29 Z1501 29),Z5460,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z6394,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3375,(R Z7560 u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R (R Z7826 u108 108) u128 128),(R u65 Z34 65)⟩,⟨Z979,Z5036,Z979,Z979⟩,⟨Z1824,Z5638,Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R Z6811 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4050,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z5142,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2030,(R (R Z5767 u39 39) u103 103),Z2030,Z2030⟩,⟨(R Z2862 u24 24),Z7086,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z504,Z4530,Z504,Z504⟩,⟨Z1402,Z5263,Z1402,Z1402⟩,⟨Z2253,(R Z6142 u108 108),Z2253,Z2253⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7496,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4931,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1554 29),Z5494,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2455 16),Z6510,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3455,(R (R Z7617 u108 108) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3729,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1005 20),(R (R Z5065 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1847,Z5667,Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R Z6849 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z298,Z4122,Z298,Z298⟩,⟨Z1315,(R (R Z5166 u39 39) u103 103),Z1315,Z1315⟩,⟨(R Z2077 u103 103),(R (R Z5824 u39 39) u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u113 Z2927 113),Z7174,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z537,Z4596,Z537,Z537⟩,⟨(R u20 Z1424 20),Z5292,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2309 45),Z6214,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3235,Z7525,Z3235,Z3235⟩⟩,⟨⟨(R Z718 u80 80),Z4969,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z6582,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3533,(R Z7722 u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1120,Z5103,Z1120,Z1120⟩,⟨(R u109 Z1906 109),(R (R Z5709 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 Z2774 126),Z6903,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4186,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1347,Z5217,Z1347,Z1347⟩,⟨Z2160,Z5986,Z2160,Z2160⟩,⟨(R u124 Z2987 124),Z7223,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z559,Z4672,Z559,Z559⟩,⟨(R u29 Z1470 29),Z5433,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),Z6286,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,Z7541,Z3320,Z3320⟩⟩,⟨⟨(R u16 Z784 16),Z4993,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R (R Z6651 u108 108) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3578,(R Z7748 u108 108),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7801 u108 108),(R u65 Z21 65)⟩,⟨Z908,Z5020,Z908,Z908⟩,⟨Z1800,(R (R Z5617 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z6761,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3866,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1172 u24 24),Z5127,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1960,Z5737,Z1960,Z1960⟩,⟨Z2835,Z7014,Z2835,Z2835⟩⟩,⟨⟨Z488,(R (R Z4392 u39 39) u103 103),Z488,Z488⟩,⟨Z1383,Z5246,Z1383,Z1383⟩,⟨Z2235,Z6078,Z2235,Z2235⟩,⟨(R u124 Z3034 124),(R Z7319 u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z580,Z4916,Z580,Z580⟩,⟨(R u29 Z1506 29),Z5469,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2398 45),Z6414,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3384,Z7580,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,Z7835,(R u1 Z38 1)⟩,⟨(R Z984 u84 84),Z5042,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1828,Z5649,Z1828,Z1828⟩,⟨Z2626,Z6829,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z275 72),Z4056,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u88 (R Z1249 u84 84) 88),(R (R Z5149 u39 39) u103 103),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z2047,Z5782,Z2047,Z2047⟩,⟨Z2867,Z7090,Z2867,Z2867⟩⟩,⟨⟨Z509,Z4538,Z509,Z509⟩,⟨Z1408,Z5271,Z1408,Z1408⟩,⟨(R Z2266 u60 60),Z6158,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7513,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z618,Z4954,Z618,Z618⟩,⟨(R u29 Z1564 29),Z5505,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6530 u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3471,(R Z7626 u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z5069,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z5679,Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R Z6856 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4146,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1322,Z5173,Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2942 u125 125),Z7204,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z542,(R (R Z4628 u39 39) u103 103),Z542,Z542⟩,⟨Z1440,Z5298,Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6222,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7529,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z724,Z4973,Z724,Z724⟩,⟨Z1606,(R (R Z5543 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6606,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3539,(R Z7729 u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1125 88),(R (R Z5107 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1927,Z5713,Z1927,Z1927⟩,⟨(R u126 Z2778 126),Z6949,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4222 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,Z5224,Z1352,Z1352⟩,⟨Z2180,(R Z6002 u108 108),Z2180,Z2180⟩,⟨(R u126 Z2991 126),(R Z7271 u128 128),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z563,Z4694,Z563,Z563⟩,⟨(R u29 Z1483 29),Z5443,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),Z6358,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,(R Z7545 u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u16 Z793 16),Z4997,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1735,Z5593,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6666,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3594,(R Z7752 u108 108),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,Z7808,(R u65 Z25 65)⟩,⟨(R Z931 u84 84),Z5024,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1815,(R (R Z5625 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z6795,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1179 88),Z5131,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1967,Z5743,Z1967,Z1967⟩,⟨(R Z2839 u103 103),Z7029,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z496,Z4448,Z496,Z496⟩,⟨Z1389,Z5252,Z1389,Z1389⟩,⟨(R Z2239 u108 108),Z6102,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3044,(R (R Z7382 u108 108) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u16 Z584 16),Z4923,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5480,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2420 109),Z6426,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3412,(R Z7587 u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R Z7847 u128 128),(R u1 Z42 1)⟩,⟨(R u20 Z991 20),Z5050,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1832,Z5656,Z1832,Z1832⟩,⟨(R u124 Z2659 124),Z6836,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u72 Z284 72),Z4080,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1286 93),Z5156,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2056 u8 8),(R (R Z5795 u39 39) u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2878,Z7123,Z2878,Z2878⟩⟩,⟨⟨Z518,(R (R Z4558 u39 39) u103 103),Z518,Z518⟩,⟨Z1412,Z5280,Z1412,Z1412⟩,⟨(R u45 Z2299 45),Z6178,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7517,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4958 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),Z5520,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),Z6546,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3501,(R Z7690 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z5091,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,(R (R Z5683 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2757,(R Z6863 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4158 u39 39) u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1328,Z5179,Z1328,Z1328⟩,⟨Z2136,Z5846,Z2136,Z2136⟩,⟨(R Z2970 u60 60),(R Z7208 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z546,(R (R Z4636 u39 39) u103 103),Z546,Z546⟩,⟨(R u124 Z1446 124),Z5309,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2321 109),Z6250,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3272,Z7533,Z3272,Z3272⟩⟩,⟨⟨(R Z772 u80 80),Z4981,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u88 Z1637 88),Z5554,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2516 113),(R Z6626 u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,Z7735,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1134 88),Z5111,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1936,Z5719,Z1936,Z1936⟩,⟨Z2796,Z6953,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),Z4234,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z5228,Z1356,Z1356⟩,⟨(R Z2185 u108 108),Z6018,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3020 u60 60),(R Z7289 u128 128),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z567,Z4720,Z567,Z567⟩,⟨(R u93 Z1487 93),Z5449,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),Z6370,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,(R (R Z7551 u108 108) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z5004 u39 39) u103 103),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1759,Z5599,Z1759,Z1759⟩,⟨(R u113 Z2551 113),Z6682,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3614,(R Z7762 u128 128),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R Z7776 u108 108),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5011,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z5604,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6743,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3848,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1146,Z5118,Z1146,Z1146⟩,⟨Z1946,(R (R Z5726 u39 39) u103 103),Z1946,Z1946⟩,⟨Z2817,Z6982,Z2817,Z2817⟩⟩,⟨⟨Z472,Z4336,Z472,Z472⟩,⟨Z1368,Z5236,Z1368,Z1368⟩,⟨Z2197,Z6045,Z2197,Z2197⟩,⟨(R u124 Z3026 124),Z7312,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4909,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1494 93),Z5457,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6385,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3359,Z7557,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R Z7821 u108 108),(R u65 Z30 65)⟩,⟨(R u20 Z941 20),(R (R Z5031 u39 39) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1821,Z5633,Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R Z6805 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,Z3886,Z244,Z244⟩,⟨Z1200,Z5139,Z1200,Z1200⟩,⟨Z1974,(R (R Z5762 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2848,Z7082,Z2848,Z2848⟩⟩,⟨⟨Z501,(R (R Z4524 u39 39) u103 103),Z501,Z501⟩,⟨Z1394,(R (R Z5260 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2246,Z6130,Z2246,Z2246⟩,⟨(R u124 Z3093 124),Z7493,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z605,Z4928,Z605,Z605⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5488,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2452,Z6498,Z2452,Z2452⟩,⟨Z3451,(R Z7611 u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z999 20),Z5061,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1837,Z5663,Z1837,Z1837⟩,⟨(R Z2677 u84 84),Z6842,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z290,Z4102,Z290,Z290⟩,⟨Z1307,Z5161,Z1307,Z1307⟩,⟨(R u72 Z2074 72),(R (R Z5819 u39 39) u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2893,(R Z7153 u108 108),Z2893,Z2893⟩⟩,⟨⟨Z533,Z4576,Z533,Z533⟩,⟨(R u20 Z1418 20),(R (R Z5287 u39 39) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2305 45),Z6203,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3232,Z7522,Z3232,Z3232⟩⟩,⟨⟨Z696,Z4966,Z696,Z696⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z6570,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3528,(R Z7705 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1117 u24 24),Z5097,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1870 u108 108),Z5701,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2769 126),Z6876,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4170,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1341,(R (R Z5214 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2156,Z5966,Z2156,Z2156⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7214 u128 128),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z555,Z4654,Z555,Z555⟩,⟨(R u124 Z1458 124),Z5426,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2329,Z6274,Z2329,Z2329⟩,⟨(R (R Z3286 u60 60) u62 62),(R Z7538 u128 128),(R (R Z3286 u60 60) u62 62),(R (R Z3286 u60 60) u62 62)⟩⟩,⟨⟨(R u16 Z780 16),Z4990,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5571,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6642 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,Z7743,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z7797 u108 108),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5015,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z5612,Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z6753,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3856,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1169 u24 24),Z5122,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1953,Z5732,Z1953,Z1953⟩,⟨Z2828,(R Z7002 u108 108),Z2828,Z2828⟩⟩,⟨⟨Z483,Z4348,Z483,Z483⟩,⟨Z1380,Z5241,Z1380,Z1380⟩,⟨Z2212,Z6058,Z2212,Z2212⟩,⟨(R u124 Z3031 124),Z7316,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4913 u39 39) u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1502 29),Z5463,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),(R Z6398 u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3376,Z7562,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R (R Z7829 u108 108) u128 128),Z35⟩,⟨Z980,Z5037,Z980,Z980⟩,⟨Z1825,Z5639,Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z6812,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4051,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5143,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2041,Z5769,Z2041,Z2041⟩,⟨(R Z2863 u24 24),Z7087,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z506,Z4532,Z506,Z506⟩,⟨Z1405,Z5264,Z1405,Z1405⟩,⟨Z2255,Z6146,Z2255,Z2255⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7499,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4932,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1555 29),Z5498,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2456,Z6514,Z2456,Z2456⟩,⟨Z3456,Z7618,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3730,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1009 20),Z5066,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1848,Z5668,Z1848,Z1848⟩,⟨(R u113 Z2713 113),Z6850,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z4124,Z300,Z300⟩,⟨Z1316,(R (R Z5167 u39 39) u103 103),Z1316,Z1316⟩,⟨(R u45 Z2084 45),(R (R Z5827 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),Z7177,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z538,Z4602,Z538,Z538⟩,⟨Z1425,Z5293,Z1425,Z1425⟩,⟨(R u45 Z2312 45),Z6217,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,Z7526,Z3237,Z3237⟩⟩,⟨⟨(R Z719 u80 80),Z4970,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1594 93),Z5536,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z6586,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3534,Z7723,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1121 u24 24),Z5104,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1920 u103 103),Z5710,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u126 Z2775 126),Z6918,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4198,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1348,Z5218,Z1348,Z1348⟩,⟨Z2161,Z5990,Z2161,Z2161⟩,⟨(R u124 Z2988 124),(R Z7241 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z560,Z4674,Z560,Z560⟩,⟨(R u29 Z1473 29),Z5434,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R Z6290 u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3323,Z7542,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4994 u39 39) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1723,Z5583,Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6654,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3589,(R Z7749 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R (R Z7802 u108 108) u128 128),(R u65 Z22 65)⟩,⟨Z926,(R (R Z5021 u39 39) u103 103),Z926,Z926⟩,⟨(R Z1812 u103 103),Z5618,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2586 49),Z6768,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3868,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1173 u24 24),Z5128,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1962,Z5738,Z1962,Z1962⟩,⟨(R Z2836 u103 103),(R Z7015 u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z489,Z4402,Z489,Z489⟩,⟨Z1385,Z5247,Z1385,Z1385⟩,⟨(R Z2236 u108 108),Z6082,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3035 124),Z7328,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z581,Z4917,Z581,Z581⟩,⟨(R u29 Z1508 29),Z5472,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z6418,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3385,(R Z7581 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,Z7844,(R u1 Z39 1)⟩,⟨(R Z985 u84 84),Z5043,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1829,Z5653,Z1829,Z1829⟩,⟨Z2628,Z6831,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z277 72),Z4070,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1254,Z5151,Z1254,Z1254⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5790 u39 39) u103 103),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u88 Z2870 88),Z7091,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z510,Z4550,Z510,Z510⟩,⟨Z1409,(R (R Z5277 u39 39) u103 103),Z1409,Z1409⟩,⟨(R Z2267 u60 60),Z6162,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7514,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4955,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),Z5511,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6534,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3472,(R Z7629 u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨(R u93 Z1076 93),Z5072,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,(R (R Z5680 u39 39) u103 103),Z1856,Z1856⟩,⟨(R Z2731 u125 125),Z6857,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4148,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1323,Z5174,Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z5839,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z7205,Z2946,Z2946⟩⟩,⟨⟨Z543,(R (R Z4630 u39 39) u103 103),Z543,Z543⟩,⟨Z1442,Z5299,Z1442,Z1442⟩,⟨(R u109 Z2317 109),Z6226,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7530 u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u16 Z729 16),Z4974,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u16 Z1616 16),Z5546,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2513 113),Z6610,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,(R Z7731 u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1131,Z5108,Z1131,Z1131⟩,⟨Z1928,Z5716,Z1928,Z1928⟩,⟨(R u126 Z2780 126),Z6950,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4224 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5225,Z1353,Z1353⟩,⟨Z2182,Z6006,Z2182,Z2182⟩,⟨Z2999,(R Z7274 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z564,Z4696,Z564,Z564⟩,⟨(R u93 Z1484 93),Z5445,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6359,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,(R Z7546 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z796 16),Z4998,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1736,Z5594,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z6670 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3595,(R (R Z7753 u108 108) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,Z7810,(R u65 Z26 65)⟩,⟨(R Z932 u84 84),Z5025,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1817 u103 103),(R (R Z5626 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),Z6798,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1180 88),Z5132,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1969,Z5746,Z1969,Z1969⟩,⟨Z2840,(R Z7030 u128 128),Z2840,Z2840⟩⟩,⟨⟨Z497,Z4450,Z497,Z497⟩,⟨Z1390,Z5253,Z1390,Z1390⟩,⟨(R Z2240 u108 108),Z6106,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3051,Z7390,Z3051,Z3051⟩⟩,⟨⟨Z585,Z4924,Z585,Z585⟩,⟨(R u93 Z1531 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z6430,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3417,(R Z7590 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7848 u128 128),(R u1 Z44 1)⟩,⟨(R u20 Z992 20),Z5053,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1833,Z5657,Z1833,Z1833⟩,⟨(R u124 Z2662 124),(R Z6838 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4082,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1287 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2069 72),Z5797,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u88 Z2879 88),(R Z7127 u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z519,(R (R Z4560 u39 39) u103 103),Z519,Z519⟩,⟨Z1413,Z5281,Z1413,Z1413⟩,⟨(R u45 Z2300 45),Z6179,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7518,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4960,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),Z5521,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2491 49),Z6550,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3503,Z7695,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,Z5092,Z1091,Z1091⟩,⟨(R Z1865 u108 108),(R (R Z5686 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2759 u62 62),(R (R Z6868 u108 108) u128 128),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4160 u39 39) u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1329,Z5182,Z1329,Z1329⟩,⟨Z2138,Z5859,Z2138,Z2138⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7209,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z547,(R (R Z4646 u39 39) u103 103),Z547,Z547⟩,⟨(R u124 Z1449 124),Z5420,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2322 109),Z6254,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3273,Z7534,Z3273,Z3273⟩⟩,⟨⟨(R Z773 u80 80),Z4982,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5560 u39 39) u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2517 113),(R Z6630 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,Z7739,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1135 88),Z5114,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1937,Z5720,Z1937,Z1937⟩,⟨(R Z2808 u39 39),Z6954,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u65 Z447 65),Z4236,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,Z5230,Z1357,Z1357⟩,⟨(R Z2186 u108 108),Z6022,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3022 u60 60),Z7307,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z568,Z4904,Z568,Z568⟩,⟨(R u93 Z1489 93),Z5453,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6374 u108 108),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3339,Z7552,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5005,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1760,(R (R Z5600 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z6694,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3615,(R Z7769 u108 108),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28684 ok28684)
