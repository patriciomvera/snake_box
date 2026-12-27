import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s26392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 237595) (lf 7379508360984463310872) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 882790748243132424) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 747674506507845644) (lf 1892581) (lf 1892581))) (node (node (lf 22541666230281) (lf 85770229014556) (lf 22541666230281) (lf 22541666230281)) (node (lf 125906229502117) (lf 810734797835272222) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 138005219278868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718439) (lf 1098969578610147350) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961376916589078724614) (lf 1008911880586788928) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 91276186993368266130636814) (lf 139646433460264) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123158994157712) (lf 1130512369932877872) (lf 123158994157712) (lf 123158994157712)) (node (lf 3211529) (lf 118759605190694) (lf 3211529) (lf 3211529))) (node (node (lf 99516339658901) (lf 774698303698042896) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 9371954895824997842998) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905638552) (lf 6124958618387998687240) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3506487))) (node (node (node (lf 1597579) (lf 878288798419763216) (lf 1597579) (lf 1597579)) (node (lf 990895282651873428) (lf 6346391615862070296604) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 85221546655756) (lf 4362592303) (lf 4362592303)) (node (lf 893029) (lf 738668406630514702) (lf 893029) (lf 893029))) (node (node (lf 110511187435657) (lf 107213926793256) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486322024707295297670) (lf 100066161770526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 90170355646496) (lf 13490512009) (lf 13490512009)) (node (lf 134705476960436) (lf 118758396182560) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 9346855575561) (lf 1144026463994478659) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112149942421) (lf 138004682702958) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162391) (lf 118760410644548) (lf 3162391) (lf 3162391))) (node (node (lf 30238650327047) (lf 95667175669776) (lf 30238650327047) (lf 30238650327047)) (node (lf 1396149973036613654) (lf 112163608428616) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1826971) (lf 1107967980832210952) (lf 1826971) (lf 1826971)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 702645109250031640) (lf 11074084997) (lf 11074084997)) (node (lf 35736342749213) (lf 6420241642551826022428) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325151) (lf 698139315632504846) (lf 17114325151) (lf 17114325151)) (node (lf 843815) (lf 1062968268845580302) (lf 843815) (lf 843815))) (node (node (lf 15944059559947) (lf 810742501865848876) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417261) (lf 1144001175227432990) (lf 1417261) (lf 1417261)) (node (lf 12249052438445024641036) (lf 16510050336) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2056435) (lf 118760409694240) (lf 2056435) (lf 2056435))) (node (node (lf 97316511015053) (lf 139646433460291) (lf 97316511015053) (lf 97316511015053)) (node (lf 91880723694654925561987088) (lf 1008901982364893230) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1540282755446358086) (lf 1130533262130511942) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 3473695) (lf 1108015263993659462) (lf 3473695) (lf 3473695))) (node (node (lf 118209782210711) (lf 109960827043856) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974297) (lf 1008918475039309900) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241755165) (lf 1107975677413720072) (lf 6241755165) (lf 6241755165)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 10939990040) (lf 4764852231) (lf 4764852231)) (node (lf 53330676293657) (lf 7527172387765978988572) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630403) (lf 1071941932995690510) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 972885281584218132) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552868493) (lf 11678277678) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 1008911876090232872) (lf 130304007577741) (lf 130304007577741)) (node (lf 1826959) (lf 101166211096614) (lf 1826959) (lf 1826959)) (node (lf 1024065) (lf 972868789983297572) (lf 1024065) (lf 1024065))) (node (node (lf 14161207443) (lf 7084252365015470014480) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 8265096207105371308084) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 138005085782124) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3359023)) (node (node (lf 84122774184073) (lf 8264843990133075312664) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 107762542403652) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 8707745983091911983112) (lf 17114603743) (lf 17114603743)) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 105563317338136) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 118757658787848) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 134149814091788) (lf 1876131) (lf 1876131))) (node (node (lf 79790579942186610048679940) (lf 783715955963707422) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1026919682161262724) (lf 963857187447570462) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503777927) (lf 792718756635082774) (lf 15503777927) (lf 15503777927)) (node (lf 1144045712696983726) (lf 972885281718435862) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 87420906365063) (lf 13087801408) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122137102) (lf 95669054717996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929188018558074372242) (lf 1071953478740197424) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3178765) (lf 1062968270456193062) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 900799095143464976) (lf 117108525670533) (lf 117108525670533)) (node (lf 6936804533563976614036) (lf 8265060184905422045248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761939) (lf 8707502788712033533960) (lf 761939) (lf 761939)) (lf 3506491))) (node (node (node (lf 872488965) (lf 810737552788455440) (lf 872488965) (lf 872488965)) (node (lf 18144022421519) (lf 8264852999531353325596) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 792718755963994124) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 118756785520654) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803497552822404) (lf 109962102112296) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26940786663433) (lf 109961766567966) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502109321) (lf 138000520839200) (lf 119310502109321) (lf 119310502109321)) (node (lf 140204310323383) (lf 891809487940616224) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 26939175854089) (lf 14362001475) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 139649520484396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771141) (lf 1130512371275055172) (lf 134704738771141) (lf 134704738771141)) (node (lf 3408153) (lf 16510779576) (lf 3408153) (lf 3408153))) (node (node (lf 84023517546404981246148614) (lf 810727106085814288) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 9371900862525073948744) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056395) (lf 101164196823048) (lf 2056395) (lf 2056395)) (lf 3408201))) (node (node (node (lf 13221601413) (lf 83567380332568) (lf 13221601413) (lf 13221601413)) (node (lf 53328528793625) (lf 94568469331996) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691389105) (lf 738675560569667598) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577847527) (lf 828744804740546580) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 954857684640227372) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 918828887084204072) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738501) (lf 792723704772952100) (lf 14832738501) (lf 14832738501)) (node (lf 1148555360443678942) (lf 1062958370958917664) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11879456911) (lf 6420151563962208682000) (lf 11879456911) (lf 11879456911)) (node (lf 11215908654132547092496) (lf 8264961099116549947444) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 135804250415315) (lf 138005085470790) (lf 135804250415315) (lf 135804250415315)) (node (lf 3178789) (lf 16510779608) (lf 3178789) (lf 3178789))) (node (node (lf 7896026202252887867526) (lf 8265096187314162008080) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532897460) (lf 123159530176596) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101304989) (lf 8707610875103090622472) (lf 15101304989) (lf 15101304989)) (lf 3539287))) (node (node (node (lf 9597689991) (lf 711654507528044572) (lf 9597689991) (lf 9597689991)) (node (lf 319523) (lf 918820094212669468) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 85222083526676) (lf 46734412161093) (lf 46734412161093)) (node (lf 13429788191944845590572) (lf 1107994369916977172) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 112711552966797) (lf 819754099167117364) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 963880277192015912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040648847) (lf 891803996086911014) (lf 16040648847) (lf 16040648847)) (node (lf 3187075) (lf 1107982276362633252) (lf 3187075) (lf 3187075))) (node (node (lf 29138736029715) (lf 85771570872336) (lf 29138736029715) (lf 29138736029715)) (node (lf 16308953267) (lf 123157382692916) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 138005219999852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178801)) (node (node (lf 119307280507017) (lf 8264852997332330070040) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564851) (lf 698136016694919176) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 1107994369111670792) (lf 14967038111) (lf 14967038111)) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 18143888187405) (lf 112160387203096) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389107741) (lf 1071941932593037320) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 118759604977676) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605869320014209030) (lf 918821190502998046) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 56628540203047) (lf 7527046288075924013086) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 1130511268676403222) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880275) (lf 747687700647411744) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911371) (lf 954873077803057219) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221931) (lf 7527136367765052981292) (lf 131403519221931) (lf 131403519221931)) (node (lf 1531274456545771540) (lf 107764488822852) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 3293453) (lf 135252279689264) (lf 3293453) (lf 3293453))) (node (node (lf 7822230220957885309074) (lf 79173159026704) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 9371900858127027437632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608356753915930) (lf 972858892499451912) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 900827137522073616) (lf 1409392645) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 774704900767809564) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 891797947766325260) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 1107975677816373262) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 1335336) (lf 1006739467) (lf 1006739467)) (node (lf 3288670245) (lf 8265096195010743402526) (lf 3288670245) (lf 3288670245)) (node (lf 1679563) (lf 138001863180320) (lf 1679563) (lf 1679563)) (node (lf 1144050111280234678) (lf 134152230141984) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 26940249612301) (lf 15033983072) (lf 26940249612301) (lf 26940249612301)) (node (lf 26941189365777) (lf 8264961095818015064110) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510330671253) (lf 1130533261996294212) (lf 121510330671253) (lf 121510330671253)) (node (lf 3391773) (lf 1107994373138202692) (lf 3391773) (lf 3391773))) (node (node (lf 100615985504407) (lf 7379562399781945344016) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669463) (lf 1008916276016054344) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 1062924286098145288) (lf 6510321749) (lf 6510321749)) (lf 3440973))) (node (node (node (lf 7231862348606289805445) (lf 810731500307120152) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 18143888220177) (lf 810733703155580956) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115624304816) (lf 101165472792590) (lf 106115624304816) (lf 106115624304816)) (node (lf 16577781927) (lf 118757188173844) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 94566322036780) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318390292645) (lf 900815587817930792) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 891802896575283236) (lf 130305886822541) (lf 130305886822541)) (node (lf 9408965512754617893054) (lf 16376332320) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11879456905) (lf 7822104113566684741648) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 8265006135112823734324) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804250415303) (lf 130856380489838) (lf 135804250415303) (lf 135804250415303)) (lf 3326245)) (node (node (lf 18143619768341) (lf 1008885489690476560) (lf 18143619768341) (lf 18143619768341)) (node (lf 499763) (lf 139652204838996) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 8707655911099364409352) (lf 1826911) (lf 1826911)) (lf 3473755))) (node (node (node (lf 10134610055) (lf 819744752848519196) (lf 10134610055) (lf 10134610055)) (node (lf 1466531) (lf 117658213859356) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 138001058529300) (lf 117111747289221) (lf 117111747289221)) (node (lf 1067481769849749676) (lf 747680004065984534) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7527046286980976582794) (lf 98964368547892) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 13690830888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679505) (lf 1062940781927301158) (lf 1679505) (lf 1679505)) (node (lf 3293443) (lf 972885282657959972) (lf 3293443) (lf 3293443))) (node (node (lf 46731190542357) (lf 6346391609265000529936) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387141674136125476) (lf 8265006136212335362102) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 123709622509769) (lf 16846340340) (lf 123709622509769) (lf 123709622509769)) (lf 3375413)) (node (node (lf 119309428007061) (lf 810731499300388888) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466539) (lf 137997836353544) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 1099008060578168840) (lf 1843297) (lf 1843297)) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 684626312694005776) (lf 1335431) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 9371954879332323426328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 138005219180552) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 135254426877964) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370119) (lf 10603749406) (lf 110511187370119) (lf 110511187370119)) (node (lf 819750800901554310) (lf 8264952079822667284510) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512069) (lf 1062934734277804054) (lf 13490512069) (lf 13490512069)) (node (lf 134706416615636) (lf 135250936365088) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 11745222791) (lf 954875276826345539) (lf 11745222791) (lf 11745222791)) (node (lf 131403519221903) (lf 109962706092076) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311307530437) (lf 14497022107) (lf 119311307530437) (lf 119311307530437)) (node (lf 3408145) (lf 1098987172541284400) (lf 3408145) (lf 3408145))) (node (node (lf 1237015) (lf 7084324422609508073488) (lf 1237015) (lf 1237015)) (node (lf 11437260579116744491030) (lf 12885917760) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056413) (lf 675614713043927048) (lf 2056413) (lf 2056413)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 9664225296) (lf 4630683653) (lf 4630683653)) (node (lf 999903581552459918) (lf 918820090991149084) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 1071941932861472780) (lf 12819292319) (lf 12819292319)) (node (lf 1099008066820014244) (lf 1107982274886238222) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 11476787339) (lf 783720896249823267) (lf 11476787339) (lf 11476787339)) (node (lf 11745468587) (lf 1008893186271871006) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 129752774836256) (lf 59928551710789) (lf 59928551710789)) (node (lf 1040507) (lf 14497021984) (lf 1040507) (lf 1040507))) (node (node (lf 10035244966473436872716) (lf 1597564) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 35737416605737) (lf 109962840309806) (lf 35737416605737) (lf 35737416605737)) (node (lf 9002984002601856041108) (lf 138005219672132) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3522845) (lf 1108015263859441732) (lf 3522845) (lf 3522845))) (node (node (lf 100615985488019) (lf 9371810759746200797200) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 1144024264971616328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 828752500516749320) (lf 6241820749) (lf 6241820749)) (lf 3391829))) (node (node (node (lf 2617319431) (lf 900803493190197272) (lf 2617319431) (lf 2617319431)) (node (lf 53328528777233) (lf 7822284264148849655836) (lf 53328528777233) (lf 53328528777233)) (node (lf 581699) (lf 1130512367651176462) (lf 581699) (lf 581699)) (node (lf 1621351947657871400) (lf 828759098391920660) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 86321394720901) (lf 918829986595848227) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915728511141) (lf 1008905279020367912) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663119) (lf 1071946881670430756) (lf 1663119) (lf 1663119)) (node (lf 1040481) (lf 135255903027232) (lf 1040481) (lf 1040481))) (node (node (lf 10134659219) (lf 702640709391581200) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 900818889842688052) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 118211661586583) (lf 16846340312) (lf 118211661586583) (lf 118211661586583)) (lf 3309863)) (node (node (lf 10330320810210796666888) (lf 5829873772398985314328) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1007679) (lf 15033401440) (lf 1007679) (lf 1007679)) (node (lf 6376054815) (lf 118759604944904) (lf 6376054815) (lf 6376054815)) (lf 3408225))) (node (node (node (lf 13355901063) (lf 954848888547205148) (lf 13355901063) (lf 13355901063)) (node (lf 88255274378863047984037892) (lf 10469998620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 118757658886164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 1062931982679539734) (lf 1957999) (lf 1957999))) (node (node (lf 25839664226315) (lf 1008906383028650038) (lf 25839664226315) (lf 25839664226315)) (node (lf 61026184060943) (lf 123153624596520) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101173961) (lf 138001058758704) (lf 15101173961) (lf 15101173961)) (node (lf 3514795) (lf 135256306122788) (lf 3514795) (lf 3514795))) (node (node (lf 99516071190675) (lf 7526983229984559317008) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740181) (lf 116560447045686) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622493337) (lf 972854494452875272) (lf 123709622493337) (lf 123709622493337)) (lf 3359031)) (node (node (lf 972878684850667668) (lf 7527046284777389129752) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056363) (lf 792718755695558664) (lf 2056363) (lf 2056363)) (node (lf 123709958095064) (lf 8707502790911056789516) (lf 123709958095064) (lf 123709958095064)) (lf 3309935))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 253979) (lf 100065759117336) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 1130511267736879112) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 792710503452639244) (lf 1925349) (lf 1925349))) (node (node (lf 40133852274697) (lf 1144000075715338268) (lf 40133852274697) (lf 40133852274697)) (node (lf 810742502000967812) (lf 819741997224230942) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430052551) (lf 85222217744406) (lf 14430052551) (lf 14430052551)) (node (lf 140203773452463) (lf 1107976777864888342) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961448974183116652550) (lf 1008913531800387648) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 6641611587432091074604) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167571) (lf 118759068229680) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 1062950678270148646) (lf 3227913) (lf 3227913))) (node (node (lf 117108525703317) (lf 783705503087001616) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 12214829110) (lf 134702591025317) (lf 134702591025317)) (node (lf 977398781112287384) (lf 6493893499862860808200) (lf 977398781112287384) (lf 977398781112287384)) (lf 3359035))) (node (node (node (lf 1335443) (lf 89619861667856) (lf 1335443) (lf 1335443)) (node (lf 990895282651873420) (lf 6641539521041959993372) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 738675560435449868) (lf 4362592287) (lf 4362592287)) (node (lf 827461) (lf 747675606019473422) (lf 827461) (lf 827461))) (node (node (lf 684626317392527492) (lf 95668450738216) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663461) (lf 8265006123018195828766) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125705) (lf 91269867290656) (lf 119310502125705) (lf 119310502125705)) (node (lf 140204310421719) (lf 135251070599200) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 18143082831885) (lf 963886874261880899) (lf 18143082831885) (lf 18143082831885)) (node (lf 8781442908838841073806) (lf 1008900882853265452) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704470319253) (lf 16846323896) (lf 134704470319253) (lf 134704470319253)) (node (lf 3211543) (lf 118760544862278) (lf 3211543) (lf 3211543))) (node (node (lf 47832447049751) (lf 7527082309176361648144) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 918844283468480584) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728715) (lf 738665108095631368) (lf 1728715) (lf 1728715)) (lf 3260743))) (node (node (node (lf 13221568645) (lf 878287699444989976) (lf 13221568645) (lf 13221568645)) (node (lf 53328528793629) (lf 7084324429206577840156) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 698140415144149006) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 134154915266574) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957921293) (lf 819749701120606252) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 783720896249823272) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980293) (lf 16846340128) (lf 13758980293) (lf 13758980293)) (node (lf 2056427) (lf 1062957271447273504) (lf 2056427) (lf 2056427))) (node (node (lf 9731956877) (lf 5756068777307456864272) (lf 9731956877) (lf 9731956877)) (node (lf 11215908654132681343016) (lf 9371954891426951331886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12617996332616565440534) (lf 1071965573368102982) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3490079) (lf 1071986468182671468) (lf 3490079) (lf 3490079))) (node (node (lf 6715326495144419672198) (lf 900799098633388048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 9371954907919625748556) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369885) (lf 6494001586253917896712) (lf 8389369885) (lf 8389369885)) (lf 3408215))) (node (node (node (lf 2617434119) (lf 10201096216) (lf 2617434119) (lf 2617434119)) (node (lf 53330676293649) (lf 7822320292945868685340) (lf 53330676293649) (lf 53330676293649)) (node (lf 1663171) (lf 1130534357884059662) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 8707745989688981749780) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049477) (lf 13087653934) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 12885426216) (lf 103915460010125) (lf 103915460010125)) (node (lf 1958031) (lf 138001058676774) (lf 1958031) (lf 1958031)) (node (lf 8389402689) (lf 8707610890496253411364) (lf 8389402689) (lf 8389402689))) (node (node (lf 7748434236364146507923) (lf 7379400270195359711248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 954862085371232308) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 135255768793115) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440943)) (node (node (lf 101715094462613) (lf 85772107743256) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 130852286586990) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 1107993269600026632) (lf 15101321375) (lf 15101321375)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 1269907) (lf 7822320290746845429784) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 138003205914632) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 135249325719564) (lf 1925351) (lf 1925351))) (node (node (lf 79791760533807327459983364) (lf 810737553727979550) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 1008893184392364062) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 101165472858134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577896691) (lf 8707745990788493377558) (lf 16577896691) (lf 16577896691))) (node (node (lf 96216999387271) (lf 105564056027200) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943849737030778894) (lf 7527082324569524437036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 134152231018544) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 134154915463206) (lf 3195149) (lf 3195149))) (node (node (lf 117110136348821) (lf 963849490866176016) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 112163071557696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778315) (lf 1098956383530893320) (lf 778315) (lf 778315)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 819744752043212816) (lf 1409359877) (lf 1409359877)) (node (lf 86440483642843358226989070) (lf 86871887822876) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341871) (lf 101165472776204) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 1062927584633028622) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803498022609030) (lf 109964249595944) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288670247) (lf 900806795214782494) (lf 3288670247) (lf 3288670247)) (node (lf 14564270217) (lf 12349300768) (lf 14564270217) (lf 14564270217)) (node (lf 140204310192311) (lf 118759067353120) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 26940249612303) (lf 1144031961552699459) (lf 26940249612303) (lf 26940249612303)) (node (lf 1450033) (lf 7527082325669036064814) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 118760410406980) (lf 119311307415701) (lf 119311307415701)) (node (lf 3424537) (lf 972886384317087812) (lf 3424537) (lf 3424537))) (node (node (lf 87421443301523) (lf 9371756716550672252944) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802505339063) (lf 117661166649416) (lf 135802505339063) (lf 135802505339063)) (node (lf 1663131) (lf 882780298318970888) (lf 1663131) (lf 1663131)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 774708756306296856) (lf 11074183301) (lf 11074183301)) (node (lf 35736342749201) (lf 95667980976156) (lf 35736342749201) (lf 35736342749201)) (node (lf 106115557171377) (lf 747682759824424974) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911047) (lf 972859992816402452) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 11544059948) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90671650296583557193433100) (lf 1008900880973791272) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15906480325) (lf 1130500274499485732) (lf 15906480325) (lf 15906480325)) (node (lf 1148555360443678910) (lf 134153706717216) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 97316510998665) (lf 6641512492847125954576) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783085) (lf 100067638165556) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441748119) (lf 138005219688518) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195173) (lf 1108016366055440492) (lf 3195173) (lf 3195173))) (node (node (lf 7896026205551489900678) (lf 116557896908816) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717040857240) (lf 1008922873085821012) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832804045) (lf 1098969577670623240) (lf 14832804045) (lf 14832804045)) (lf 3359067))) (node (node (node (lf 10134560903) (lf 878288799225069596) (lf 10134560903) (lf 10134560903)) (node (lf 1351843) (lf 9371864809538799108124) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 738675560972320788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13429720636300764741676) (lf 1062968269248233492) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6346382602072256233604) (lf 954862082686738484) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 13422362664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978770662473870) (lf 1130512369261789222) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 3195139) (lf 118759605174308) (lf 3195139) (lf 3195139))) (node (node (lf 29139004465171) (lf 702640715028725776) (lf 29139004465171) (lf 29139004465171)) (node (lf 8929043885775664726162) (lf 1008905280899776564) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709622509781) (lf 134156391768174) (lf 123709622509781) (lf 123709622509781)) (lf 3211569)) (node (node (lf 119309428007063) (lf 86871619387416) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564843) (lf 698139315229851656) (lf 1564843) (lf 1564843)) (node (lf 2089183) (lf 1062968268442927112) (lf 2089183) (lf 2089183)) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 85837127537679366701088780) (lf 117657945423896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559221) (lf 134150821576712) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 972885281047347212) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869320014209028) (lf 954849988058832926) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88859811084653856798556166) (lf 94568603549726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528713) (lf 891797948437413910) (lf 4899528713) (lf 4899528713)) (node (lf 16577880243) (lf 792723697592205344) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671480971) (lf 13423370312) (lf 10671480971) (lf 10671480971)) (node (lf 105015240155303) (lf 8265006130714777223212) (lf 105015240155303) (lf 105015240155303)) (node (lf 1531270608053633044) (lf 138001864130628) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 972885283463266352) (lf 3162383) (lf 3162383))) (node (node (lf 7822230218758660702340) (lf 1143993478645350416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 117660629778496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827037) (lf 8707529810309797806088) (lf 1827037) (lf 1827037)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 918813493921603600) (lf 2483134469) (lf 2483134469)) (node (lf 855771350710796430) (lf 783712100156768284) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 1130512367516958732) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 6494001589552452780046) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 1597480) (lf 9597722763) (lf 9597722763)) (node (lf 2751766537) (lf 116558836432926) (lf 2751766537) (lf 2751766537)) (node (lf 13758980235) (lf 108862053597216) (lf 13758980235) (lf 13758980235)) (node (lf 1112522164304265398) (lf 135251741769760) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 26940249612297) (lf 123156242071648) (lf 26940249612297) (lf 26940249612297)) (node (lf 35737416622121) (lf 100067235512366) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704470204565) (lf 1071964473856475204) (lf 134704470204565) (lf 134704470204565)) (node (lf 3440925) (lf 1062968272469459012) (lf 3440925) (lf 3440925))) (node (node (lf 118208171548823) (lf 8265006115321614434320) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968418967) (lf 9371954905720602493000) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321741) (lf 134149545656328) (lf 6510321741) (lf 6510321741)) (lf 3457357))) (node (node (node (lf 1105927) (lf 819744752580083736) (lf 1105927) (lf 1105927)) (node (lf 35736342732825) (lf 100066027552796) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624272048) (lf 882790748645785614) (lf 106115624272048) (lf 106115624272048)) (node (lf 15503777959) (lf 1062930883167911956) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743115) (lf 1144008874291871788) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292621) (lf 1008901980485435432) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1130512369127571492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1040509) (lf 16510550048) (lf 1040509) (lf 1040509))) (node (node (lf 792713258540826760) (lf 8264825971336519286800) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 864788446912544912) (lf 105565196386356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441649815) (lf 138004682965102) (lf 119311441649815) (lf 119311441649815)) (lf 3162407)) (node (node (lf 13745439023113) (lf 9371954874934276915216) (lf 13745439023113) (lf 13745439023113)) (node (lf 1007677) (lf 123159664394326) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 1098975075228844040) (lf 6510338135) (lf 6510338135)) (lf 3539291))) (node (node (node (lf 11208351879) (lf 878307490923020316) (lf 11208351879) (lf 11208351879)) (node (lf 29140078370853) (lf 123155772080156) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 882790749048438804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307833036972) (lf 101165136347158) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7527046286980775231620) (lf 1144013272338382900) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 14227767336) (lf 1433647) (lf 1433647)) (node (lf 1843401) (lf 1071947981182058534) (lf 1843401) (lf 1843401)) (node (lf 3350935) (lf 972886382169604132) (lf 3350935) (lf 3350935))) (node (node (lf 46732801155093) (lf 6420178585559972954128) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387141674136125460) (lf 105565330604086) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 123709622509721) (lf 630578716770140168) (lf 123709622509721) (lf 123709622509721)) (lf 3424565)) (node (node (lf 119309428007049) (lf 900803493189976088) (lf 119309428007049) (lf 119309428007049)) (node (lf 1466523) (lf 738675560167014408) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348640) (lf 1108015259832909832) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 702640711203520528) (lf 1597575) (lf 1597575)) (node (lf 103914386137229) (lf 10201563160) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 698136016963354636) (lf 12685058205) (lf 12685058205)) (node (lf 1990819) (lf 1099008060846604300) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 13087522846) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035927981531652258) (lf 98966650126366) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119310502125765) (lf 1071941933532561430) (lf 119310502125765) (lf 119310502125765)) (node (lf 134706416615604) (lf 792724797103849504) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 11745353871) (lf 13691543628) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971407) (lf 7896125292435443646508) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771155) (lf 16846094520) (lf 134704738771155) (lf 134704738771155)) (node (lf 3457297) (lf 1108015262517264432) (lf 3457297) (lf 3457297))) (node (node (lf 30238650343447) (lf 7379472327789397770256) (lf 30238650343447) (lf 30238650343447)) (node (lf 1396149973036711974) (lf 139650862661696) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1810587) (lf 828744803935240200) (lf 1810587) (lf 1810587)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 13087408144) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 954848888546983964) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 134150821609484) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 972885281181564942) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 783720904101576748) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 9371954882630858309662) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 130852286480416) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007731) (lf 16376070176) (lf 1007731) (lf 1007731))) (node (node (lf 10035244966473436872712) (lf 17046986878) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 26941055115281) (lf 112161863598126) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002017000365523092) (lf 118760544624710) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3359007) (lf 1062968272603676742) (lf 3359007) (lf 3359007))) (node (node (lf 118208171532435) (lf 7527172381168909221904) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 116561923440716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 972867688592605192) (lf 8389369941) (lf 8389369941)) (lf 3424597))) (node (node (node (lf 4764803079) (lf 918817891968114712) (lf 4764803079) (lf 4764803079)) (node (lf 53330676293661) (lf 8265006121918684200988) (lf 53330676293661) (lf 53330676293661)) (node (lf 614467) (lf 118757658837006) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 1098975076034150420) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 918829986596020270) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 12080021544) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827015) (lf 134151425712164) (lf 1827015) (lf 1827015)) (node (lf 1040449) (lf 16510779424) (lf 1040449) (lf 1040449))) (node (node (lf 12013707411) (lf 6346382602065745772560) (lf 12013707411) (lf 12013707411)) (node (lf 105564995960976) (lf 9371846808334429126708) (lf 105564995960976) (lf 105564995960976)) (node (lf 135804116164759) (lf 1071986464089030764) (lf 135804116164759) (lf 135804116164759)) (lf 3326247)) (node (node (lf 1261025489527685140) (lf 6346382606463792283672) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 417835) (lf 139653010145376) (lf 417835) (lf 417835)) (node (lf 8523603999) (lf 134152767733768) (lf 8523603999) (lf 8523603999)) (lf 3440993))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (node (lf 88255274414891845003001860) (lf 139648446742556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 1062934734143586324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1648378493627318318) (lf 134150485180438) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 25839664226311) (lf 12215148598) (lf 25839664226311) (lf 25839664226311)) (node (lf 25841409253391) (lf 1144037459110920232) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758963857) (lf 882802294390292528) (lf 13758963857) (lf 13758963857)) (node (lf 3547567) (lf 8707655927592038826022) (lf 3547567) (lf 3547567))) (node (node (lf 117108257235091) (lf 8264852992934283558928) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573461) (lf 117659958689846) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307448473) (lf 8707493781512778776584) (lf 119311307448473) (lf 119311307448473)) (lf 3408183)) (node (node (lf 972878684850667656) (lf 94568200896536) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056347) (lf 1130500272620437512) (lf 2056347) (lf 2056347)) (node (lf 876645) (lf 666609712812425228) (lf 876645) (lf 876645)) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 221203) (lf 7379562404179991855128) (lf 221203) (lf 221203)) (node (lf 4362575901) (lf 891797947497889800) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 118756651302924) (lf 1990885) (lf 1990885))) (node (node (lf 40134926016521) (lf 89620801191966) (lf 40134926016521) (lf 40134926016521)) (node (lf 1026919682631049378) (lf 864777994169024542) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503909063) (lf 738675561106538518) (lf 15503909063) (lf 15503909063)) (node (lf 16040911023) (lf 1107982275423109142) (lf 16040911023) (lf 16040911023))) (node (node (lf 87420906365067) (lf 12886237248) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957880799342247591950) (lf 7084333445201925619756) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430150867) (lf 138003206242352) (lf 14430150867) (lf 14430150867)) (node (lf 3293449) (lf 972885282792177702) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235077) (lf 819734300642836496) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025301) (lf 139650191573046) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627771322520) (lf 828740405888663560) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 774708755769425936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 7084261378811794538524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 747682759690207244) (lf 4228309039) (lf 4228309039)) (node (lf 827429) (lf 792711602964267022) (lf 827429) (lf 827429))) (node (node (lf 7379382255801213173892) (lf 100066497314856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 105563719991326) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270277) (lf 137999849668640) (lf 14564270277) (lf 14564270277)) (node (lf 140204310421687) (lf 101166881308704) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 26939175854093) (lf 116556554731587) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715651726) (lf 9371954890327439704108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510599237829) (lf 16846340280) (lf 121510599237829) (lf 121510599237829)) (node (lf 3277079) (lf 134153707651142) (lf 3277079) (lf 3277079))) (node (node (lf 84022336846697872777953286) (lf 7822230214356251344912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 116561655005256) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056403) (lf 747672307484590088) (lf 2056403) (lf 2056403)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 878288798956634136) (lf 10000375941) (lf 10000375941)) (node (lf 18144022437905) (lf 7379472334386467536924) (lf 18144022437905) (lf 18144022437905)) (node (lf 4362477601) (lf 85221680873486) (lf 4362477601) (lf 4362477601)) (node (lf 7449927719) (lf 135254426894350) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143965709) (lf 918828892922937388) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416805) (lf 864785690750451752) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980237) (lf 747687708499165220) (lf 13758980237) (lf 13758980237)) (node (lf 14020088513050138345532) (lf 135253084110880) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 97316511015049) (lf 5829855753602429288464) (lf 97316511015049) (lf 97316511015049)) (node (lf 11215841098488869093392) (lf 11677958190) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1540282755446358038) (lf 1130534361642156102) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 3522847) (lf 134156258050156) (lf 3522847) (lf 3522847))) (node (node (lf 7895918115861830975622) (lf 9371846788543219826704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 13691224140) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 828753600028393480) (lf 15101305045) (lf 15101305045)) (lf 3424599))) (node (node (node (lf 4764917767) (lf 83571205759000) (lf 4764917767) (lf 4764917767)) (node (lf 87045020344130017658339344) (lf 109961632350236) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1728707) (lf 138005085011982) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 972886381095862292) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 95668451377198) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 105561438289960) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681671) (lf 882796796832153638) (lf 16040681671) (lf 16040681671)) (node (lf 794689) (lf 1098969579549671460) (lf 794689) (lf 794689))) (node (node (lf 1220629) (lf 7822122127965194256400) (lf 1220629) (lf 1220629)) (node (lf 16308936883) (lf 9371900851529957670964) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 135255769178220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457327)) (node (node (lf 119307280507029) (lf 711652306692849688) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548443) (lf 698134917183275016) (lf 1548443) (lf 1548443)) (node (lf 1827031) (lf 972886380290555912) (lf 1827031) (lf 1827031)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 1269899) (lf 109961363914776) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 1062934733338279944) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 8707655913298387664908) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605864921497911300) (lf 819744752982736926) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 10603528222) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 138001058545686) (lf 1646665) (lf 1646665)) (node (lf 16443662547) (lf 972886381230080022) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671497359) (lf 105561438314560) (lf 10671497359) (lf 10671497359)) (node (lf 97318524510375) (lf 98967589650476) (lf 97318524510375) (lf 97318524510375)) (node (lf 1531274456545771588) (lf 138005085290544) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 3244301) (lf 1108015261846175782) (lf 3244301) (lf 3244301))) (node (node (lf 6641530511650192507012) (lf 1008885487810969616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 8265096213702441074752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1007711) (lf 666607513789169672) (lf 1007711) (lf 1007711)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 878307490117713936) (lf 2483101701) (lf 2483101701)) (node (lf 86441664369572614550798358) (lf 711654511353249820) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341855) (lf 138001058463756) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 134149948309518) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803498022609028) (lf 112161125400616) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 2751782921) (lf 9371846796239801221150) (lf 2751782921) (lf 2751782921)) (node (lf 972888033719779464) (lf 16845832224) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1144050111280365782) (lf 1062946276330831904) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 18143082815497) (lf 15033720928) (lf 18143082815497) (lf 18143082815497)) (node (lf 26941189365801) (lf 810743598760230958) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704738771093) (lf 138003206406212) (lf 134704738771093) (lf 134704738771093)) (node (lf 3473689) (lf 8707755023276515573828) (lf 3473689) (lf 3473689))) (node (node (lf 118207768879251) (lf 8264961079325340647440) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 963880279742267464) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956932425629850) (lf 891787497707929608) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375437))) (node (node (node (lf 13221666949) (lf 783715955561054232) (lf 13221666949) (lf 13221666949)) (node (lf 53328528793617) (lf 7379508363183486566428) (lf 53328528793617) (lf 53328528793617)) (node (lf 869299194305118384) (lf 1130494775464869902) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911015) (lf 8707538824106122330132) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 13087637548) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651620) (lf 11543085096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758931085) (lf 101166076878884) (lf 13758931085) (lf 13758931085)) (node (lf 1148555360443547838) (lf 135253218344992) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 9731940489) (lf 7084234350616960499728) (lf 9731940489) (lf 9731940489)) (node (lf 97318524526737) (lf 819754096549871668) (lf 97318524526737) (lf 97318524526737)) (node (lf 122610110881991) (lf 129756868862060) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227941) (lf 135256306712684) (lf 3227941) (lf 3227941))) (node (node (lf 7896026205551422750854) (lf 117657408552976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897432) (lf 9371954912317672259668) (lf 105565532897432) (lf 105565532897432)) (node (lf 14832803997) (lf 828759097586614280) (lf 14832803997) (lf 14832803997)) (lf 3391835))) (node (node (node (lf 11208302727) (lf 89620666974236) (lf 11208302727) (lf 11208302727)) (node (lf 1368227) (lf 116558702215196) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 747682760227078164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307833233612) (lf 134154915315732) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7526974222789667537028) (lf 12080930868) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 109959484866600) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679561) (lf 118758397141030) (lf 1679561) (lf 1679561)) (node (lf 3219847) (lf 1062950678135930916) (lf 3219847) (lf 3219847))) (node (node (lf 46731190509587) (lf 9371648630159615164432) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 9371954894725486215220) (lf 1482805) (lf 1482805)) (node (lf 119311441764553) (lf 138005085798510) (lf 119311441764553) (lf 119311441764553)) (lf 3244337)) (node (node (lf 101715094446217) (lf 774702701744554008) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564827) (lf 698140414741495816) (lf 1564827) (lf 1564827)) (node (lf 1826975) (lf 134154915217416) (lf 1826975) (lf 1826975)) (lf 3244397)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 85837127663781805736280084) (lf 123155503644696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559213) (lf 138005084962824) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 972886380558991372) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432583) (lf 1008913529518686238) (lf 84122371432583) (lf 84122371432583)) (node (lf 88859811120682653817520134) (lf 8264925058224903012382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899512329) (lf 1130512368188047382) (lf 4899512329) (lf 4899512329)) (node (lf 16309182643) (lf 101166075904032) (lf 16309182643) (lf 16309182643))) (node (node (lf 96217938911367) (lf 109959484866627) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524477583) (lf 105564659515436) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544200348022960848916) (lf 108864000450630) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3244303) (lf 1098986073029640240) (lf 3244303) (lf 3244303))) (node (node (lf 7822230220957683957892) (lf 6420241635954756255760) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 1098959682065825800) (lf 1810643) (lf 1810643)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 954842291477438480) (lf 4630618117) (lf 4630618117)) (node (lf 999886538786652302) (lf 810733698323644444) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 118757658820620) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 8707655914397899292686) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 10939760680) (lf 11476770955) (lf 11476770955)) (node (lf 3288670217) (lf 117658348077086) (lf 3288670217) (lf 3288670217)) (node (lf 1663115) (lf 138001997414432) (lf 1663115) (lf 1663115)) (node (lf 1144050110474928310) (lf 107764488110112) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 82208726765350394861289480) (lf 1335420) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 26941189333009) (lf 8265006131814288850990) (lf 26941189333009) (lf 26941189333009)) (node (lf 8117540287063797563540) (lf 134153573195844) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3473693) (lf 1071975471724216388) (lf 3473693) (lf 3473693))) (node (node (lf 118207768879239) (lf 105562780467216) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968320663) (lf 13422788680) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 135249057284104) (lf 8389402717) (lf 8389402717)) (lf 3539277))) (node (node (node (lf 1006706695) (lf 819738699561877528) (lf 1006706695) (lf 1006706695)) (node (lf 53328528777241) (lf 7379562406379015110684) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115490054320) (lf 1130511268139532302) (lf 106115490054320) (lf 106115490054320)) (node (lf 843817) (lf 134150350962708) (lf 843817) (lf 843817))) (node (node (lf 95118293049483) (lf 810743601377476654) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577771) (lf 11677319208) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663175) (lf 118758262923300) (lf 1663175) (lf 1663175)) (node (lf 8523849825) (lf 134156257165344) (lf 8523849825) (lf 8523849825))) (node (node (lf 1543675923) (lf 83572547584016) (lf 1543675923) (lf 1543675923)) (node (lf 105564995961004) (lf 7822320306140008218676) (lf 105564995961004) (lf 105564995961004)) (node (lf 135804250415255) (lf 16376332443) (lf 135804250415255) (lf 135804250415255)) (lf 3211559)) (node (node (lf 18143619768329) (lf 9664692240) (lf 18143619768329) (lf 18143619768329)) (node (lf 516147) (lf 14362312790) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 882806691161735176) (lf 6510338079) (lf 6510338079)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 900805692213452828) (lf 13355835527) (lf 13355835527)) (node (lf 29140078338053) (lf 1008892086760243228) (lf 29140078338053) (lf 29140078338053)) (node (lf 7822338331541218279556) (lf 891797948303196180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1067481769849749676) (lf 891795194289324054) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7527046286980976582788) (lf 1144013269854871604) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 26941189316623) (lf 14362001448) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646737) (lf 138005085208614) (lf 1646737) (lf 1646737)) (node (lf 3449251) (lf 1062968270321975332) (lf 3449251) (lf 3449251))) (node (node (lf 46732801187861) (lf 7084261372214724771856) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387141674136010772) (lf 109963377180726) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 119311441666201) (lf 6124949611188743929864) (lf 119311441666201) (lf 119311441666201)) (lf 3506485)) (node (node (lf 828746454143238280) (lf 1008889885857480728) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056371) (lf 747682759421771784) (lf 2056371) (lf 2056371)) (node (lf 15101321433) (lf 135256305893384) (lf 15101321433) (lf 15101321433)) (lf 3244399)))) (node (node (node (node (lf 1204363) (lf 878287698908119056) (lf 1204363) (lf 1204363)) (node (lf 846763051944411276) (lf 139648178307096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 698139315498287116) (lf 12684992669) (lf 12684992669)) (node (lf 8929278100447367282850) (lf 1108015260101345292) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499205) (lf 1144001175226966046) (lf 110510650499205) (lf 110510650499205)) (node (lf 1035923583015338118) (lf 810734802667208734) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 135250333319190) (lf 110514274869385) (lf 110514274869385)) (node (lf 134706416484532) (lf 101166210138144) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 6420178585566483398790) (lf 13690830915) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 112161729380396) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530389) (lf 129754721378412) (lf 119311307530389) (lf 119311307530389)) (node (lf 3522833) (lf 1108016362028908592) (lf 3522833) (lf 3522833))) (node (node (lf 47830836387863) (lf 94567664025616) (lf 47830836387863) (lf 47830836387863)) (node (lf 1396149973036711958) (lf 1144019866925105216) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1827027) (lf 972859992011096072) (lf 1827027) (lf 1827027)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 79173159247888) (lf 9463472261) (lf 9463472261)) (node (lf 18144022470681) (lf 1008892084880736284) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819226783) (lf 138005084995596) (lf 12819226783) (lf 12819226783)) (node (lf 909415) (lf 8707745986390446866446) (lf 909415) (lf 909415))) (node (node (lf 7453250302387237781643) (lf 783720897659125804) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 10604216350) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710733) (lf 16375832608) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007723) (lf 16510287904) (lf 1007723) (lf 1007723))) (node (node (lf 10035244966473436856328) (lf 17047249022) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 35737416605713) (lf 117659421818926) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834291348) (lf 138003206422598) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3408159) (lf 134154915725382) (lf 3408159) (lf 3408159))) (node (node (lf 100615985488007) (lf 7822320286348798918672) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 117661435084876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 8707601867903835865096) (lf 6241820701) (lf 6241820701)) (lf 3473749))) (node (node (node (lf 1543626759) (lf 954846689523949592) (lf 1543626759) (lf 1543626759)) (node (lf 35736342700049) (lf 105563585773596) (lf 35736342700049) (lf 35736342700049)) (node (lf 680003) (lf 138003205963790) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 118759605043220) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293082253) (lf 963865988708352046) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 1008906378532012072) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958087) (lf 792724804284579878) (lf 1958087) (lf 1958087)) (node (lf 8523620417) (lf 6494001601647080685604) (lf 8523620417) (lf 8523620417))) (node (node (lf 14161191059) (lf 6420169578360718196752) (lf 14161191059) (lf 14161191059)) (node (lf 105564995944592) (lf 7822338320538517733428) (lf 105564995944592) (lf 105564995944592)) (node (lf 135804116066455) (lf 1130534364192292972) (lf 135804116066455) (lf 135804116066455)) (lf 3375405)) (node (node (lf 1261025489527685128) (lf 7084252369413516525592) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 94905178124558540946620442) (lf 1144037459111149664) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 135252279361544) (lf 15101321431) (lf 15101321431)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 774706000279437342) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 1071941933398343700) (lf 1630279) (lf 1630279)) (node (lf 17114718443) (lf 135249996808214) (lf 17114718443) (lf 17114718443))) (node (node (lf 25840603766799) (lf 100066497888310) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 1015848) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101173905) (lf 1130511270421233712) (lf 15101173905) (lf 15101173905)) (node (lf 3383707) (lf 1098975077242109990) (lf 3383707) (lf 3383707))) (node (node (lf 99516339626131) (lf 86871082516496) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 123157516910646) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622395033) (lf 1107962483273990152) (lf 123709622395033) (lf 123709622395033)) (lf 3424567)) (node (node (lf 972878684850651272) (lf 8264925054926368129048) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9224227824150015983770) (lf 101165472743432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827459) (lf 8707529812508821061644) (lf 827459) (lf 827459)) (lf 3252619))))) (node (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 1286299) (lf 8265006119719660945432) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 1130512367248523272) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 1062926485121400844) (lf 1876163) (lf 1876163))) (node (node (lf 40134926082057) (lf 774708756708950046) (lf 40134926082057) (lf 40134926082057)) (node (lf 1026915284114751620) (lf 900806791724859422) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430036103) (lf 747682760361295894) (lf 14430036103) (lf 14430036103)) (node (lf 17114718383) (lf 1062950677196406806) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956875) (lf 12885450816) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 8264925065921484406828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 1062946279485440048) (lf 14430134419) (lf 14430134419)) (node (lf 3326217) (lf 972886382303821862) (lf 3326217) (lf 3326217))) (node (node (lf 99516339626117) (lf 864770297587630096) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 109964048269376) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 972855593964519432) (lf 778333) (lf 778333)) (lf 3440955))) (node (node (node (lf 1089541) (lf 783715955024183312) (lf 1089541) (lf 1089541)) (node (lf 1302559) (lf 7526983236581629083676) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 1130494775330652172) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 101164599476238) (lf 7315693637) (lf 7315693637))) (node (node (lf 900799099506311300) (lf 105564055535656) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2751782949) (lf 7527172388865490616350) (lf 2751782949) (lf 2751782949)) (node (lf 13490495625) (lf 96767425511456) (lf 13490495625) (lf 13490495625)) (node (lf 140204310323415) (lf 882802288551657504) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 18143082831881) (lf 1144030862041055299) (lf 18143082831881) (lf 18143082831881)) (node (lf 8781505959783715618958) (lf 11543740460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510599237781) (lf 891820488761327684) (lf 121510599237781) (lf 121510599237781)) (node (lf 3375385) (lf 135255769415788) (lf 3375385) (lf 3375385))) (node (node (lf 84023517438318590189256710) (lf 8264952072126085890064) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669491) (lf 954873080487510088) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728667) (lf 792708304429383688) (lf 1728667) (lf 1728667)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 89620398538776) (lf 11074117765) (lf 11074117765)) (node (lf 35736342749209) (lf 7527046286976412385308) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806208975238779502624) (lf 137998239006734) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6912794663) (lf 1108015260235563022) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217707533) (lf 918841537910636588) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416781) (lf 900814488306286632) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 1130494776941264932) (lf 112713566560397) (lf 112713566560397)) (node (lf 14093884496544365527102) (lf 118760543928352) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9731956873) (lf 684626310882066448) (lf 9731956873) (lf 9731956873)) (node (lf 11215908654132681310224) (lf 139649654702126) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311441748167) (lf 134153707413574) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277089) (lf 135255769677932) (lf 3277089) (lf 3277089))) (node (node (lf 7896026205551489900690) (lf 112159850332176) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864792845495992472) (lf 139651667968076) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305037) (lf 972868788104249352) (lf 15101305037) (lf 15101305037)) (lf 3490135))) (node (node (node (lf 4765048839) (lf 1143997876692082712) (lf 4765048839) (lf 4765048839)) (node (lf 303139) (lf 112160655638556) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 698140415546802196) (lf 1613893) (lf 1613893)) (node (lf 68726792233005) (lf 8707754996888236507156) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835717) (lf 1144009973803499566) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 1144019866924613672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040681615) (lf 1130511269750145062) (lf 16040681615) (lf 16040681615)) (node (lf 3162371) (lf 1098975077107892260) (lf 3162371) (lf 3162371))) (node (node (lf 15944596496403) (lf 8264843985735028801552) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282388627) (lf 117659824472116) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 135255768916076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3506479)) (node (node (lf 101715094462601) (lf 7084261376612771282968) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056381) (lf 1130480481410842632) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 8707754990291166740488) (lf 17114587351) (lf 17114587351)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 1286173) (lf 900803496679899160) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 1130533257969762312) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 1098975075497279500) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869319544422404) (lf 878307491057238046) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239724216359) (lf 6420241643651337650206) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528773) (lf 882790749182656534) (lf 4899528773) (lf 4899528773)) (node (lf 16443662515) (lf 1108015260772433942) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 918844280247222339) (lf 11745239183) (lf 11745239183)) (node (lf 97318524510351) (lf 100067101294636) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544200348022960848916) (lf 135251742646320) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3260685) (lf 118759605272624) (lf 3260685) (lf 3260685))) (node (node (lf 7822122132367603810436) (lf 9664004112) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 116561118134336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007699) (lf 828743704423596040) (lf 1007699) (lf 1007699)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 900809545336029200) (lf 4630585349) (lf 4630585349)) (node (lf 86441664369572614550798350) (lf 9371657643955939688476) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575607) (lf 882790748511567884) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 135249459937294) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 123156241842216) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 112160789856286) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 107762541953056) (lf 1663051) (lf 1663051)) (node (lf 1144050111280365750) (lf 1071953475719790624) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 26939175837705) (lf 15033172035) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622125) (lf 9371756733043346669614) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206597) (lf 1062957274601717828) (lf 134705007206597) (lf 134705007206597)) (node (lf 3375389) (lf 1098987173883461700) (lf 3375389) (lf 3375389))) (node (node (lf 87421443301511) (lf 100065222246416) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669479) (lf 123158724870216) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 118756382867464) (lf 1810525) (lf 1810525)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 783709902542848024) (lf 13221798021) (lf 13221798021)) (node (lf 53330676293663) (lf 7527082315773431414812) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115624304824) (lf 792718756098211854) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781959) (lf 101165002129428) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 94568939749420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 864786790262095912) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906480269) (lf 882795697320525860) (lf 15906480269) (lf 15906480269)) (node (lf 1148555359906676926) (lf 129756868476960) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11879456909) (lf 7379382255796850196496) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783057) (lf 9371765743541136310324) (lf 106114751783057) (lf 106114751783057)) (node (lf 122610110881943) (lf 138004548747372) (lf 122610110881943) (lf 122610110881943)) (lf 3309861)) (node (node (lf 1253401) (lf 123154966773776) (lf 1253401) (lf 1253401)) (node (lf 105565532881048) (lf 14228095060) (lf 105565532881048) (lf 105565532881048)) (node (lf 14832738461) (lf 972874285662470152) (lf 14832738461) (lf 14832738461)) (lf 3440987))) (node (node (node (lf 13355786375) (lf 107212853018652) (lf 13355786375) (lf 13355786375)) (node (lf 1400995) (lf 954848891231698972) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 792718756500865044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307833233580) (lf 1108015260638216212) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7527046280383705464964) (lf 98966986260532) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 1144024264971190312) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843405) (lf 138003206160422) (lf 1843405) (lf 1843405)) (node (lf 3227907) (lf 134152767963172) (lf 3227907) (lf 3227907))) (node (node (lf 29139004497941) (lf 711647908646338576) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363464594523139899412) (lf 12080611380) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119311441764505) (lf 138005220016238) (lf 119311441764505) (lf 119311441764505)) (lf 3309873)) (node (node (lf 119307280490633) (lf 783709901133512728) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056383) (lf 85221278220296) (lf 2056383) (lf 2056383)) (node (lf 17114587295) (lf 135254426845192) (lf 17114587295) (lf 17114587295)) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 734170311808974864) (lf 1204359) (lf 1204359)) (node (lf 85837127663781805736280076) (lf 1008889887736987672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 135250333204488) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 1062968268711362572) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 10940039198) (lf 110510650499207) (lf 110510650499207)) (node (lf 100617059360903) (lf 783713204902936606) (lf 100617059360903) (lf 100617059360903)) (node (lf 1477220814650114056) (lf 138003206029334) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 134705544077493) (lf 118758261948448) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671480967) (lf 1144024264971190339) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221927) (lf 7527172396562072010796) (lf 131403519221927) (lf 131403519221927)) (node (lf 1531274456545656852) (lf 138001998348358) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 3375377) (lf 972886382974910512) (lf 3375377) (lf 3375377))) (node (node (lf 7822230220957885309060) (lf 6641602564839673528336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 30239992635415) (lf 1008911877969543232) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810635) (lf 1107966881320566792) (lf 1810635) (lf 1810635)) (lf 3227973))) (node (node (node (lf 2483200005) (lf 10939924496) (lf 2483200005) (lf 2483200005)) (node (lf 999903581552459926) (lf 864776894657396764) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 1062934733606715404) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 1098975075631497230) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 139648916504616) (lf 13624254603) (lf 13624254603)) (node (lf 3154485291) (lf 123155906297886) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 14496784416) (lf 1679437) (lf 1679437)) (node (lf 1024123) (lf 108863999754272) (lf 1024123) (lf 1024123))) (node (node (lf 10035172900632860393480) (lf 1015875) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737416622097) (lf 105564793733166) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002018649834406036) (lf 138005085454404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3490077) (lf 135254427336772) (lf 3490077) (lf 3490077))) (node (node (lf 118209782161559) (lf 864770301614358544) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 139651399532616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 6493992579054663139336) (lf 6510321693) (lf 6510321693)) (lf 3375445))) (node (node (node (lf 1543577607) (lf 878307490654584856) (lf 1543577607) (lf 1543577607)) (node (lf 35736342732817) (lf 7527136358968959959068) (lf 35736342732817) (lf 35736342732817)) (node (lf 565315) (lf 891797947900542990) (lf 565315) (lf 565315)) (node (lf 598057) (lf 135249862590484) (lf 598057) (lf 598057))) (node (node (lf 112710479093899) (lf 819750800632234030) (lf 112710479093899) (lf 112710479093899)) (node (lf 95119232770189) (lf 954862082686615592) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958091) (lf 1062939682415673380) (lf 1958091) (lf 1958091)) (node (lf 8523849793) (lf 135255768793120) (lf 8523849793) (lf 8523849793))) (node (node (lf 82814444134824463330082835) (lf 5829873768000938803216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318457409680) (lf 109963242962996) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804116164807) (lf 16846323928) (lf 135804116164807) (lf 135804116164807)) (lf 3227943)) (node (node (lf 18143619751945) (lf 139647641436176) (lf 18143619751945) (lf 18143619751945)) (node (lf 516139) (lf 139652339056726) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 891813890416492552) (lf 8523604055) (lf 8523604055)) (lf 3375457))) (node (node (node (lf 11208417415) (lf 918820090991370268) (lf 11208417415) (lf 11208417415)) (node (lf 55528894341157) (lf 9371954881531346681884) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 1130512368053829652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307430383788) (lf 118757322391574) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1171471) (lf 954863182198366262) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 15033172008) (lf 61026184060967) (lf 61026184060967)) (node (lf 1843345) (lf 101166882185264) (lf 1843345) (lf 1843345)) (node (lf 3482023) (lf 1108015261711958052) (lf 3482023) (lf 3482023))) (node (node (lf 86321931657363) (lf 7379409277394614468624) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740197) (lf 112162400469046) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622493385) (lf 828739306377019400) (lf 123709622493385) (lf 123709622493385)) (lf 3522869)) (node (node (lf 972861642219094152) (lf 10200875032) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1400987) (lf 1130494775062216712) (lf 1400987) (lf 1400987)) (node (lf 15101305049) (lf 639588115048153100) (lf 15101305049) (lf 15101305049)) (lf 3285391)))) (node (node (node (node (lf 1335435) (lf 711647910458277904) (lf 1335435) (lf 1335435)) (node (lf 990878240020267148) (lf 711654505716105244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 698140415009931276) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 675618011578810382) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370117) (lf 94568939094056) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981061849222) (lf 9371756724247253647390) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270279) (lf 138005219295254) (lf 14564270279) (lf 14564270279)) (node (lf 1103514964915290292) (lf 891803990382395424) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1187857) (lf 112158508154947) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 117659287601196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704470319301) (lf 130854233006190) (lf 134704470319301) (lf 134704470319301)) (node (lf 3358995) (lf 135256306221104) (lf 3358995) (lf 3358995))) (node (node (lf 47832447000599) (lf 7084333429808762830864) (lf 47832447000599) (lf 47832447000599)) (node (lf 1396146124410372118) (lf 7822338331533634011208) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 2056415) (lf 8707538817509052563464) (lf 2056415) (lf 2056415)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 1143993478645571600) (lf 10000343173) (lf 10000343173)) (node (lf 18144022470673) (lf 10469310492) (lf 18144022470673) (lf 18144022470673)) (node (lf 17114325167) (lf 135250333237260) (lf 17114325167) (lf 17114325167)) (node (lf 843847) (lf 972886380693209102) (lf 843847) (lf 843847))) (node (node (lf 1155085) (lf 878297596391964716) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 139648580960286) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 16846323744) (lf 59928551661581) (lf 59928551661581)) (node (lf 2089211) (lf 891820483057057824) (lf 2089211) (lf 2089211))) (node (node (lf 79724190736521) (lf 139648916504700) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416572945) (lf 123156980039726) (lf 35737416572945) (lf 35737416572945)) (node (lf 1761367) (lf 1062958374113345606) (lf 1761367) (lf 1761367)) (node (lf 3440927) (lf 135254427353158) (lf 3440927) (lf 3440927))) (node (node (lf 118208171532423) (lf 8265042144118633463824) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 123158993305676) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 1098968478158979080) (lf 8389369933) (lf 8389369933)) (lf 3539285))) (node (node (node (lf 2617368583) (lf 963853888912908312) (lf 2617368583) (lf 2617368583)) (node (lf 53328528744465) (lf 9371810766343270563868) (lf 53328528744465) (lf 53328528744465)) (node (lf 1614019) (lf 1062934733740933134) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 134152767832084) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479126669) (lf 1008901984982138926) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 12214255656) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630351) (lf 1130500274633703462) (lf 1630351) (lf 1630351)) (node (lf 1024097) (lf 828753601907441700) (lf 1024097) (lf 1024097))) (node (node (lf 12013723795) (lf 6641530507245635469328) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 134156257550444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457325)) (node (node (lf 1261025489527668744) (lf 7379400274593406222360) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1564861) (lf 17046683772) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 972885280778911752) (lf 1843423) (lf 1843423)) (lf 3309923))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 783713199668396062) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 138005085061140) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140203773485231) (lf 1107975678353244182) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81604190059559036492267526) (lf 1144014371850010678) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026049777679) (lf 17046683688) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101141137) (lf 891809493645049904) (lf 15101141137) (lf 15101141137)) (node (lf 3178761) (lf 1107982276496850982) (lf 3178761) (lf 3178761))) (node (node (lf 86321931657349) (lf 9371657637358869921808) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447573) (lf 1008906380411404342) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008925627905638600) (lf 639585916024897544) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3473719)) (node (node (lf 1269787) (lf 95667712540696) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 138001058430984) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1098959682334261260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p26392 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x78c7e55001a00219b2807c7310e791e568078794a0f309a43238294a0ef09b414f507585ea0a4a839c1f301554096812880120e31f8432c506f888217bc11b506d90021bfc047506b8a56063a16fc2df05a60ff2834cf9d0f3d419e29683850325419635886b30c923f7a374c6e90f25153e30986888a97153c2a585aca0c70bdc14950018c261a622b3c461093a40022b2c5650b3a159a830c5050ac53d9e319852920051e8e22f8f6687270e4c3d147058faa1c1282fc1e900d602a282ec64f00de122a82dc03d027e40ca0d3c05d0452069a82cc26905ea0a4c07f90578eae1c563fe8714a0ab1864306855309153e96007800b03851c9600581c487271fdc392438f87260f841c74f9b80f63e6a0e5c43f1f49071e0e58017038d414e6d482b31d291a86135804705051a7635086050d3919de00e80d71edd19ce33b86030ce5414625585f8a09f202c3afc7fb0ebd413615b8306a09718dc14545218a4216b2824c0b301d5411e345869a84730f941ef85e3047141160898024854310e421e82a0a087186c012504182b2071281fc6010c061a223f3c78b0fcd40f6219844ea0771ba43f0427984ce00cc1648278a07305640c950378166047281ac5e50b5940ce05980ee8d6b1a2c34f46b18d62183435a4fdb88661142418c209106216b2514ca29142a09344f54a29848a097c55b4a078ca20a824f4cfdb04a2278c11f89ea93c3281c4f0477d8ffe1df24f0ca2913c208fc4f44a29848a09445144fa78b9a3d3a4eec43d1f4d088e1038222832f065c131825f04b227724f3c9e704ba092c12b89d893cf40cc4ee823f13cd40ce1228251144940c605980eca05f083410380ec89cf139c2d6502d84de0aec012502b928a250c1218952a013016c804502988621132813c6ff0dd31ba4812c79d08fd408e00c861ca043191c23fc45908fd407e1b083fca03b0f941fb82e6a03701340c7501984da193430e50179ec61bfa80ac1610a961422809c64d00da0a727f3c0691fcd4046046874b8e96403e40187008edb1ff43b6500d8cb20a4c7b187e0a01720043b4500988b211fc04690078f3a200437f500590121eee3ff87baa007117c2549001808611e27ffc9b512d209044be4ffd8c3a1b0434885ac9ff729cc4e7823f156d11ae22b846a9ff31d247fbc8010f393a4e74982b105563a42749ce93054e3a6a7fac26704f13fce03580a49c93075c0ea8e489fe32514120894c9fdf08a44b74fed9fd62fb40e88bea9fd7075c0ea8c668d1b1b043464fe98e1a1d32346c68d0b593f9e15c80b902393f960ac818e81eb17bc22086ce81e303c400680f48273093409c4f6988723da27f1c6bf0bce1aac3664fe18406109c0cd822c846f082411b4fdf8bc23f7635f84350d9d15162a286f58dea1cfa7edc9e3048a28aa52dc6d317b5281e12f8259049a276222acb9517b61b5c5ec4197832e278412b8a06832f094412e8a5a83230644007819688a709ac020863507060a22056c45507be114a055c0ad001602aa7e4c06b01551bb602684748dd7002437686ea898b02dc26280ee9f170d2c7c5472b8ffe1caa74fc05700b2016c029812d1f9239d474f8fdb0ca23b327edcfd71d6d3f6631282789f9304b402b80551f92137c70f4fc9825a016402a80531f92194c37984df1c513f5e1368fd68de711843794fd7875a0a7a7eac52d0b013f4e28f852f0b593f461da87509f9f1a2c1d886b29f9b0d841dc4fcb82b20722368c6bf0da13f2626f8e229f87117c7e14fc788be09ac02780249f8b14142d64fc388f613b423c4fc18b9616b23f8c8010fe1156626a84db0ab216b2631cc6318c216b27dfcfbb0fc53ef631b804f08ed1e663ea87989f77200c3a547518d161aca379c553093e122a189c6f30ea102f610680bc861b0c4c18683fc9f5b137c26e83248e773eb439d4fb98d7e0a8432686510da13ede328829e9f6b09b41504fb382be070a7d8c15903851cde2e487369f5f10741104fad90221f5a7d5c17b030a00927d4c4df19fd08862e682209f4f17b4104811b04713e5e1038f969f4b1afc2f586870d9d3e8e136865305413e8620b84508e1b1ff43864f95840e3e523f6c7fd0fd93e7e2e48a688eef1a2c34c46fb8df61dda7cec8030f293e6e329829e8f8320443e047dd8e621f623e3c7dd0f8d1bd637a87c49f331f1c3ee87809f2f173c7cac41704453e4e3cc87d50e9d3d562e78f549f231dcc3ff87328d971afc3654f8f8c021aba406c6f910193e3632486ae9f1710542264f89878a3d5a7c3c0e504453e16137827107f93e0e15c82ec9f030a9c74c46f78dee1c6c09c478f8f1e1cc640387309063058411b446388c611942d6482f906220bc0124f7f8a0614427bec5030a893dee073827f05dd3de61b08f77857210641fe4f758402170c10a4f73883606047a74f719382092c55446fd8dfa1f042a2494f929e094c12e8962929f253c12b89de9edf088c10f841b03253db618383db07393dae1af839c9ed308240d882369ecf18cc23c4f658e923d8e40087529ec303f471247658ff61d923b0c8110ec13d7e0ac80249ebb082411c4805900e20127adc78d1eb3204439d4815902a1d0e3ee87429eaf104c2264f55840e03a439bc41d04451be637c87369ea7080406182171ea304e438cc731100e1c62110c207030608827a7c2070441) (q (ReplayFast.packedGroup 6 0xcc02e826702aa084406587090e1e1c4438986e70e8e1d3c07f85fd04ca0ccc7fa400780ba1c4c390800701fd43e687c8658a24b017c17a864120150b8e1718282a24700f40534f79a0ee0a741448f79050d448631b8288a23f010c25380a6a23b18dc143510fa21e3d1a88dc2db050d44661148ed6a22f01ac0f380a2a21f12ac887511584f63bda887c151221d444e02082828a7b07bc29e51118bda08da887d0731e4d443625080a6a217060420d85cf1e9d410632082ad05251ff60ac87fd2081149e18e8fb88a3b149c28e4fd18ca23f42884c3c308994266030907905f24262883c361071144168349078a2070be433d51018c1619b27a9c4331ea543fe1798356a1fb10ec1fe43a5874a072287dc5c50a6943e63f08ff720412ba62f78f5c90231fec3ab85fb10212a1e4f98ae9033a2a1a87bc2f5052500260048102a1eb0d841c5505785ea415a879c06d015143c620b8f4ea1df10cc11950ed887208ca875c36302c543a603680a68e2b26bc0d189cc80131c5400450e7862e404a3d1c5e3046914ce29987a2a1cb17bc11d4cd399a2334c2d650e38bda08d2870d0dd0c4600e43f18f9d08d9437e02f82f50c820a4a86ec6230cb14356325848aa18b079c05450bf82b23dba84bc0d1004941d62f18f5ca0cf172410f505981620bfc82bc10320ae0a4a806c7a70eb60a4a7ecc3171f73193414e4f878bda11047ae4f6f838a072421c8f538bda3d72408c7f50cf5201e329848a8a63118c298451f893a147a401c05f20b120061038f6e8fff10347a947fb8c8240323fbc20921891f7e1368fb88fab117c86e47d380d243523e8c1f120cd1f3e02a90be8f9b016483a479184ce3f6210ac201042908ae101822a845f080c117478b8b9e3e1a362c6b70d8909f6133827c84f7099c13d42178402085a10cc2010431084e100821288df115c2374231840608c2116c2030459120622c8480852709a414946c78d721b1a3a2c7910e891ce63c887388e3b1e4438e47078f161c1a378c7d50de11e963ea87a48e231f5438847b38ff61eca3d5c7fb0f551c6e3fd871a8ee71ffc3b94785900e1e12377c8070ddd1ebe40387ae8f0f20443c341579022055a3bcc8110ef11d1e3fb87468e17200c38546e790021b9a2ffc7df0bfd16463e985908f971f3c2c847898fa216423c3c7cb0b211e163e6859087bb1e241ee471f8f0e0f72377c78507b9055e38f815680131bbc00446e78dce0022378c6f1001142161039096a0f30184842505580f2415282ec06720f1412e230905c854309b4150501584d6412a809c26d202509e6314827888cb119480a502180ce4082376c45f0dd93e2e2188f8a9faf01dc7eb46f380f21bca39bc2070e6d3e7e2e38f9e82c7082c0b142bf84de0afa364c6bf0d911b3635f86cc8d9f1afc367429d84da0a7214dc26d05350876103821c843f081c10f4225840e0892145c26b05150a261358288850b09ac142428784d60a1a14cc26d053111d622f847488f7117c23d448b88c2122a1b5c27106d514262328508850709ac1414235841208d211dc209047508ce104823288ef117c23b447388be11ca7dbc0771f6d42c632790b085ab09bc16a4fe388763f8a07ac6bf01e93e8e03d8fa29f7b117c7de50dd899a11da86dc3f107d60ee286cc3cb08260f3286bc5050abd3f260d580248ffb0414012456783ce3f22297c06d04da0c5414e42f1896a16b2175c2eb07c60bc228fc04308c218cc2b384770a5e147c3fe50d5828a028a869c14520e53fbe0958feea01b0aac80650d1894611842a8905ca19f1974336506d8c5e41b27bbc35b1eee0d727bcc4371ef14336036878e93cb08a44f2475b8f161d6a865c5950abd0e4e1d183fc834b089c23f839303494036134900ca193188c31f9024a01b0bdc80650c7808612a482f4fb784da0ed47db50c584da0a84119507d8b4615a23dcc26d075e194414d429f84da0a7c14e83a3061919de2e786768f1f09b483e468d900e1ee2330c78f088d14c634685ad02c21422290c5310a4111b622b846c852b09a414a42d58cc20b52861c1210119281e03b826d076a281a860c63f08fd3e6e1368f9aa0c709a483147c58a8216443e287ff0f9d3e6e1d68f9aa17f190483a50bd816e16b285dc623217318f432c50b78826114283fc68b0c6641fa83ec65120f91f9e38387e70cb142d63f38706a15707b485550b3a02e022228ec51d0b5942c623080790aba122a3f5c8030fd51ff625885ac8e27200438947f58ffa1fd2857c2c70c4e12fc33547538ea60d12849c1eb2125402e134900aa15b07bc855c03f015142a62948582800f001c0d2478390221e0c1ee50a7886a114283ac269055241d2852c68b0d59428e84c9084a14309b47cd509fa0ae040a29ec03f014514e629c85950a79427620a82e688f3117c23c509b88fe426608187150f41425e2e6821ea0170a4c1a38753a0161d4a390c8010e4142562d1855ea0db117c024906ca12715541d881c6a1230bcc33d437f86fe0de41fe466b8cb619aa1d5c3a707560b7a847c11f06b5423634983fca11705540d450898c1e1844012506d89a211da3ced06d0f39421e321867aa10b190c23f42d5861e0b5405c82bea107078c1e5508180b611fa83fc533070a1a7a049c65d0ce102460488001012541f61d7829ea0f7115c017846c9f97) (ReplayFast.packedGroup 6 0x27964f283851e4d279672381a51e36446477b915113ca064c2968f46a2a303fc6f982b5008a013470e8f39213e12543a787052185279600b8e8f01fe37cc0d28f1b056a04043268e471dae1fdc0ea89e4a27f1f0c2a05133809211d2851c4dd0201427e312912c88f718dc027847a9e971db41a24d698c7e124c01683a38c4a440a0d2c3a30349198e33182be8747040418b864d05363d2c08083170c9a0a74005829b01fe37cc6b48d6505663c9c77b83a9074644ca7a5c6030d120b8e2f585fa834b040472380ff1be6069417184930bfb13747a042e381fe37cc02a90c31c3a0b8c77b802d22a90b8e6b48d65008e0b8a0d2c0ff1be6391c02a81a48bf710ec36641a581fe37cc37f8ff702020c5c326829d00f63d0424990c082033d2c0808e8f01fe37cc2fe80ff1be606942fd8e1d213e1f9438290a2a157189431e870f22593d2e7a581a5213e42ac77b90b98c4a42e2851c0292145430e0148055218542ae7a3913f0e0a1f94855513f82023a3c07f8df3227e17f602c805b1e1a17f47a0514d8aa6126c403513fa13e03fc6f985fb1c3a00a40d290a3a1460232893c04f221d446602583872255443e1c18288a157427c7a5863d034a196486e861f1e723d342528529204f013c23c410181fe37cc02b909f1e9618f40808f41204e069484f80ff1be617ec70e8057005242ac04751038fce0232080c0ff1be617ec70e90a301fe37cc02b909f0bf6387401481a5011a1bfc38984df1c8e02c488c8100a13f427c8818e8ea13f17ec70e80ff1be6124c7a08f47221e3d2c379865309be3c34723805905fe02c484f9152a20717ec70e80ff1be6443c01481a500ae440c8558088a20703fc6f984951e723d1c2498f41091a35a46b286ff1ec6449c89f9103229313542a65103899214948818472a24f3d2c07f8df300f601d4893513f81fe37cc2498f41091a3d2c40384df224f3c348a98e468a9b15342a385ac8bf703fc6f985fb092612547a08f39229e440e3198f4c8bf717ec77b86251e9618f40d291270fce440a893d1491e8203fc6f9805700b23a3c2fe8f0ca20745440d280ff1be602348a4913e8bf745448a48f41034a03fc6f9804722ae39bc8ac8e4700aa17ec047808d03a63d1c0948e8f1e361bcc16d91268bf745647238f4b0c7a069437f8705229a1fc43f28f1b0cb217ec8815157a2ae391c8acd14909be3d028abc04722a245648ab8f1aa2b303fc6f980551e9618f40d282f90252023438187050eda1f941a290dd05823ce480a83871e99455e07f8df300aa45440d2914d22ab431c046514d81fe37cc02a80471e961bfc7b1914d1e1a454e17f9040a2a345247a080ff1be600b40178ef71e7218dc8a7c4990fa9452607f8df300b63d2c31e81a52292012479c8623204945366b48d6505c70b8c79351499e9603fc6f9805b0c7a3b5c8a4847ea29714ac376514981fe37cc02d81a50f4e1c1c8a4808f03aa075c7938e8f1cde3d1c0ac87d11e99452607f8df3005a00bc77b8f390c6e1f542528f4689c3136427085aca28f013429947d580921f523c4c7b30f11418e3229062a28b0e0414446a18c8a00a409086a0a2870d841dd51418c8a0a4a89fcf4101fe37cc26f90c71c8d44ee03d829e8d430bfc0469017052506967a581a50d4144d60a7835ca21f03fc6f990a3825a3b5a0d2c00b001a03fc6f982ad0c7a0ad41598f0d1e4e3c6c77b804f0096011c79c8e6f1c3a125489a8f4100b6069474783ad05320bcc18a8e470162048485141a581fe37cc02d81d302aa443c723831502920a6408e8395034944d607f8df305663bdc15a8f1b1e4e0ab47868d691aca194c14f82d906fa0a1431a8f4c8d433d2c07f8df31ad235943508e1d226a44fc77b82ad056a124c7868f271e3644ec7a0513f81fe0acc6f9513581fe37cc89a8081039e00a46b48d65055a0ad41598f0d1e4e3c6c77b913d002e01ec03b80731e823a3c72381d3016241e4737879f07021c2c141818d0582083c065513da2720a7c3008289050e0ddc168830d07fa0ea414c513581fe37cc6b48d65226a3d0415682b505663c347938f1b1dee44ee03d8653053e44e616c837d050544de329829ca26b03fc6f98d691aca443c72382ad056a0acc7868f271e363bdc039831505320a741d183a90c0244ce144828706fa44c616883fca21f00a409090068d4303fc6f986a105663bda863c1271dad401e02a9006a157075476b46a181fe37cc79386a1055a3c32350c0ff1be635a46b282e3056a3c6a171c2e305b60a1c35086010c060ddc14f830d002a0a6c15f83a907f9401e83c900701150b8e1be82e281ff03fc7a38f2703e612ac0a680aa81ff431c7478e1d1e8e3c9c0f9910f1e3612ac055811f028e391c76b80b1045203fc037806d1e823c3432382ab100503fe7a38f2703e612ac0558ed7028e391c08f90c71d1e38748878f1b215602a4737804103a203fc77b50c79e8e12ac70e8f47218e3ce401a806b1e4e07cc8878f1b215602ac82f8e6f023e010477b82b1058618ac896874d0e1a051c7238ed701620844065512f83d23fca834c4b708fe41a4235512d80660b0c7fa47cb8a221eec3e5512b8c6a0a22894c361086e0eea893c601050d43160d68162a06b0aac17a8ad08e8f01ac862470f9f761f8c32c45fd9f363c9a132c505206903fe11480b10586))) (q (q (ReplayFast.packedGroup 6 0x47b615882ab1989478e1f283f705da2284105820d186e33c48f1802504d6335c16182a3113d478e1f283f705da22846788c3708be11846978d3f006a191c03391e319ae0b0c31582a31fea1d247b190f709c6317a8f3c14702392286105820d04da009430391e7186e22841438cd6a3d318fc80448a185860ac445051e78b3616ac22f84d323d2479a8f5c70f0f2147a616288cca3cf181c22f91e7058e231c25f8287199d479e1438c22917f082c10688bf117600928f2c2c51845478e3038286a3c330ec31a91db1855477e0478df300b6306c8eec4df1861455e329807b22ad476e1c18284a3b3032410b51d784de09b418f51d58b6e459a130c25b04c2250a8e9c1bb037e00921c3c5050ada14d2145c3870515474619d80810279473e21c85e9038208da8e2c5b704b228928d8c5e9036608d28c2c5e9036608da83ec439037a08ca771c5e520fa13aa512c40d0186085a2a4c54912c2090c4ba454984b2093451243ab8a9216b21bcc379155246141d58b869b7b17ac36643279b7a0ab4771428b8c6a0a2a191c32707d60c8a0c1c183210946a620d91b0a30b0de45c38aa9049613dc8c251a78b923dca8b8c6e117690de65548379082e4734532823f23513bbe21a91bc86f30de427b91cc86f30de455491c514c90de61bc91a7239a17247a791710b923d3c0c0817f0506088458c8aeb16ae09cc34e8eeea39b2ebc8e5c6df17694726328829aa38f1b645db51c5847e27028e1c50702c5470601f80a6a37f105c737518b8b92105c7a784350bc2462c22751bd88260f1422751bb80e60a627b8c5791ee146e63b98370a36f10d422751b58bce3f721bac40704e60dd28d9c431069e11328d8c181043946be3188286a2ab10348aa8739101e467a2a7c60d0a9d46b60ae91ab8d2214227d8c3ad00ee3ec240ac6c7102a08c28d3ca0d1552469c12291a989ee27028d3cbaf049228323a1c743060d46962f58fdc9d0f3a1c781807705311d9e31882848e871d0c3b3480da33e203410c50c78b8a431a7d3c4171f4d468e1ed8370a343037c7cb519f8cce16fc362519d82ca143a083c4b5020d44262179108a3370d44228437986f22aa28cbc0db232d466615c834d021e1a1c21f8324a32f034c0124107820e02f28cac6fb0f7d464e2e4916ea31b17248c651918bb2068c7be518f8bc217e28c6c7371e9e011406a81770049462e0f885f8a3131df439f51878c6611da8bbc64d05353dc62f0911486f30de45c391771ee1461637089c2a2ef0de45c38241075629945d8c41d17610eae12783aa97671ce43df4bb18b923d5a1d5c6e117610de620a837906a2429c8c1437987562ecc20a9183214e0de4532823f22ed0de620a90a7040e3c342e483791e9d460e1d58bb697672ecc21a841508a22ebc126917697672ecc12689c4a30306041c6517f882a0d2c8af517d8a0a15828bdc28f073545e606e821ca2ef0d444e051758da6270a8b9c5dd0ae617e28b8c1f122df177c2fc43ab8da62ed21bcc4150d7e10d42f082df0d9a113c349815b06f20eac1b5516d8eca1dfa8b5c42f08a145a62f18f68a2cf05bc10a418b83163d3a8b2c66714f1458e3dd850ca2c30d3c8afc43108a145762e490f0a2b70d7c3c150c78bba431a8acd0a30981455620385b9019245460ba8218a24f2eec2bc91158b8a17e2863c56b0bf1428e3d98734a04301040544f5f8c6a0a127abc0dd04451ca639887289e9b18bc17382bd0cd93d1e76082111cc13ce6316869b0c2619b2793c42f077e3d5a786c5c91f293bde14282830c023a7e005829c9d1f17241114e6f885e0f0c2274139818e03f4198822f0272391e38d87409c3b18ac8964df380aa04a40444d6780e23d7a6b1c647052517f60ad836a8a6700b40979011213d149e2f482368937023c74f80908203189432c40ff8202138c07f42fd8c6e12943ea41a580e6149a07fc5331cde3c9c07f81f11e8d03fe793849b01fe37cc723805505fa3ce40179021011a1bfc7b181a51e1a17f414a83950c460f2c793849b01fe37cc723805505fa3ce40179021011a1c047dd8e6f06da0e0488a45fd834a1904786449b820203fc6f982fd1e7212442fe42fd9cde069478680ff1be6391c02a8d631ace126c70e85331e8e14ac7a68ef7005a0bec747808d091a133437642fb8c4a00b432080550e021bfc7dd8f630f2209ec3e79041052a0d7c20382fb05fa1e0c3ae82ce9e9b39bc7a3852b09363874266847a8a67069478680ff055a37ca24dce6f009a126c2998f4c9daf0db40f881908937069478680ff1be60ab4723848d21861bfc7fb8f4709363b5a737ce6f1e4d409e31b804f050d3d0602382869cdf3d0473750219d1e391a7a0c0ff1be6391c86381a51e1a190407f8df3055a00ac72380552146023438287e521ba3ce432c861f0c4a3bdc8938f4c9e3718dc8134ed7a0423d02747c0ff218e37ca4f2c5e91eb91a3e347836a834b03fc6f98e47034a3c6c09481010c9a0ad485189e5039e024437f8ed722aa0a7483b82f3072a001c8a88e8e800f08a400351578c6e013c7bc5155a14603fc6f981a51e360ad4723812913ca073c04886ff1fee015403d90c11e812796080864d22a203fc6f981a51e360ad44f28e6f1d1e074c4fb49e5820219344f2915180ee41dc1d68f2693cb27947a650a381fe37cc24990a31e81) (ReplayFast.packedGroup 6 0x1db48fc84df18bd35961bc8cb88ff30d2445087a51a5e30dc013812f0ff2359426f8d3e9acb125463ac2b523d11fe61a488a10f4a34bc0138c37092a0ad40978c5f21861bfc3828d4d1ec61f9486f8cf12176356c3fc84dd201234fa3fcc63f1aca34fc2a8849f100d1e9661b8027009e010c02688c519ae303463d82af025e1e946a687ef19321e443a48f630ff2126c044849300b234fc8a68cf08ff3082c10481cf1f4a071468e83950aa60eb469f905d19e11fbe02b81d301111e9661b82af0e023eec84f43498f4a0f941fb82ed11420d243fc87ef058e16ac2cd8c7508ce12fc26982091522081c52383e507da2fbc1208451162131d61f283f705da22841a487a50ff21fbc1638207180201345f58bef026208444ad84e302a51fe63f782c7040e010c01f8c750ff231cc6578211056228c263ac59b0b56010c26982c723c529062478cb28fdf009c5f28043008230bc4628c230c4e0ac43c88fbb0fc61374618848f0c7e19623d2c3490f4a1fbc26e8c308fdf1e941a488a1004e138c60d81290fd11e961a488a1004e0f941fb82ed025e1e943f4c05b0c420ad4249863f22051e9601384dd025e0b1c15a87a50e021d543b5834505e61fa40268c7509c6315c86f8df319d2074c3268fb523ea324a3f4c5ab0b36134c8f18d268f4b18842d5820b0b42166c2d3820d1f3a3eec13c8cd31f8e349c25f849508d51dbe3a7870509350d263b782b506911e663f7879908d50d263b788a10692119c8f24349a3ba2f941f283f705da22841a487a50cb60bcc60090af0fd21fc48438a40a3bb22841f283f705da1dbc3d291dd23cb0ac43fc51dd87ee0fb41a488a10082166c2d5865b0ede0bcc2d085a70562308c85787e90fe219ec3218fad19a51e962d582070b3630e460882c7008600fc2698d3318fa12fc8f7476f86922284013876f0f4a1fe416286291fea1d243f891dd1822010c69951dd85e60fdc1f6865b0cf6190c52080431f5a349a520c3f707da3eb460247a587ca0fdc17682f30f4a0fb419285ab0b36119c2698a4123ba196c8f28be5215e1fa47d687f1210e30128f2c041184604c465051dd9822010466c4a418c4e009c1628ff50e921d343f887ed148247c461c4a418cb619ec857864323b91e9601387a514822f940218041185e23146118627068a3fd48f0cfbb0ed5290616383450ed61fac7dd90af04f21fe63fc804f00862fca3fccc010082333a3d2c5ab0b3630e460882c7008647ca3b7c3f707da0d24190832505e62284013876f118a29043148ff50e921d343f8876d068a0fdc1f682f3025e30e47d6865b0cf6190c618476f87ee0fb41a48321064a0bcc45083e505da16ac105859b041a3f1c269876f025e30e48fd8fad0cb630c4321805b0cf611fc3d287f88edf012c106820b1f8e0bcc013820923ca47dc8f091fb058e0d143b5876f0fd61c14857808918e6073c0e98c8f1a2247f61d68fa4a3f730bc24891dca3c30234381876d068a0b1c8f051f7987234cc16391f0a3cb08341058fc723c947d61d68d14a3cb016c8ee91e509be350a8f2c2c7068a1dac3f590af09be349a520c0270b5616842cd85a7118a308c66c812f068a1dac3b787eb0e0a42bc667804d18d62334044805b09be334a466c20b0412073c0e98ccd190a0eb40e14349919a29041a491e507ca0fdc17688c51599479615a8bf286930ac48fa8a4107ca0fdc17688a1119a4794462820704f21d343f690af069230040268beb23ee2fba1a4d1f507ca0fdc17688a1119a479432d88c50c5209e43a687ed0eda19a40978349133a13dc3718b20a3ef084452451f5948223344628c2317ca0abc8fa508b8a7e0e5402b81d3211547d61f283f705da2b32520c3e507ee0bb445088cd23ca23148fa8c23056218a4013820704123fd43a6876d23ce306c17c8a41151e0d1411f8c20a3cf083410491e6a3eb166c2d588a10086134c1f283f705da23348f288c5041a08248fa91f704f21d343f6876d215e47e48f38c52a3f30be40928344a3ef010c8f88ccea3eb010c15891e3199d479646285ab0b3630e466c91e51822010c2698d33097e0ac456451e5987216ac103859b055e28c48f28c7d009a47ce2698d3323e312fc56451e5a3ca30e28f7ca4723cb084465d48cd8b3616ac106820b1f8e134c450804107ca0fdc17691e1058e23348f1c4bf163923361638c01056a2b321ddc551077522861f283f705da231c1f283f705da2284462820b041a2332462c8c523ca30da462c2c3058e335a45fc8bf05f20bd467948bf8b5616842cd85a718960bdc63148a191420f941fb82ed0b56082c1f6859b041a08246838c291a12332446282c909a6117c012826d0642337445f82ff189e13c408e48a187ca0fdc17685ab0416166c10688a11a0e30a48f18cc905922314269845f004a09b466e82a7113d231666482c90416083446284bf19f6117c012826d0c12337423b84a717f20a9444f51e387ca0fdc17688c691430f941fb82ed118e0fb41f283f705da2284271831f23c616ac105859b041a47c416391ef117e009422f84d3118a12fc67282f518a547c66128c1b18460bd416288bea3df478c16383e507ee0bb48f1889f1142082c10691f1058e233646691ee918f082c10688c6a3e30aac61251ef91960092463c28704d6181c01248c58416083446288c70049)) (q (ReplayFast.packedGroup 6 0x15417c8a4b01922cac45c816f0c3d22e6064816b11b2236c375476b825e00a415a876b0e163eec3fc8c490162015417c80cb117222f4581816b0dd51dae09780290e021dac3f791f9068a310c8a688be93b7349c69d862f099611cc2948d4691531f3c081848d00a203045f28c1117e60b0c158909f0e9a1db48fc8be909be30142478c09180218bc26584730a52304a3e7c10300a20fdc10583ed041a3f1c3e78c111802123c60284df17d20c9417c8ad5055644dc5fa47cf841a082c7e38051056a12542498d2709be34cc1fb83ed064a314c17c8ad48c3f1c04044410380a222a415a861f13b600a409781030f9e47a44fc47cf820622a4028861f13b608341058fc704d61184012804b025e0ad41fb83ed09be3eb452386ff0e0a3d8c39087e518ea127c64d8c6100aa1f3c6798653100e1bcc29f8c7c993742ec59c82f918a531f66308c7d19361f3c0aa81d319e606a41ca8fb498eb354485d8d2a9637015402b8c5b0de6310a523c0290936430c04681cf18b6015c1da8c4293f304bc014820d04163f1c15a82091a86349c85d87e50e0a126c04681cf00b2015c6748713992647d40e141039152014430f89db025e0ad44fc84e309ba315c058805521861bfc7b187130f9e040c67482f31f7127e645480510c3e276c0978a4693b708341058fc700a230d461789f913b630e24fcc20d04163f1c617802f0c46014415a863d21762c6c3f08c311fee42024edc02f09ba30c44ed8c748f4b18bc3d249db89c6276a30fc05111520ad40608fb1005204bc30f8d6913f2342c66a49f987ca0fdc1738207093e27e45328b19019213c45d0461f8c7e016c522808d19aa1c143f2865921ba187c6678cdb203312942658fff8a5211ca7d8c051056a30d46118625005a2c6c618863f00b6409258dc051056a137461c89f90c7a047c32c90b516353ea62b7848a9daf0ed46474d69856a16ac2d0859b0b4e334c29990ab00b201546a18ce9034a315a687cd27148a333a685c2b50a6642ac02a8d5109d2316a58dd1df011a073c02b83b5183d291e0148c74948b016c6b449f989be127c028898913b704a40978c1a93b30de45f748a980a22f941f2820707da08245f78451026211141bc8fff154a297427f82431729228603387fa90af02c40929098908b018484d48438c6219b23fcc2b1213d1f4626e8d268f4b132c049479b8cba40623b7c2070412210c422824110ad1ba61538cc880c718bc384405180c601443748bf9008233241538cf719ba433468746e9855a33dc66e878f1a1d134e1fb83ed1f59014603186e91a0630a40608051091a1dbc5fc849519f6132c26984728edf081c021803f19f631bc2478cff194e08447d48c4f02461dbc04d89588edf081c10483b5191207442b6c22913b10ed610582090aa60712028cd0302ce018c35a86e9004e340c6148bf9076a15b40288cf68adb15b404646b58c46189467d804f199101463808fbb1a1e1dbc35a80511a161a2c1c1869e80a3009c1038cc900a23b5c13d46b5804e013c664827b06da1ad4685476f9f3a009c285846d09a633ea1dac20b0412016c02c805719fe33746448553039a0ed468746e9818218b4685416980b6016402b8cff19ba3e6c64440639a06082c1068063004a181c106820b1a06018c012846119fe03043888cfb091e059c5fc805b0c7e188c614803502d2142c374846c86270acc67b9145199105a668180c1041a082c03180250ede05a4685406381821c4467d834918520fdc1f2826b04da0b9c6648cdd054e1e6c2478cff0de6137426f8ca719123424627812300c60c4a3cdc26b199209b466e82a7040e22a444f886d0186032441184fb1159059e10484ab02cd05a63888cfb08c233fc2478c290d3e05a42558bf919ee0db42478623006a082c10483830fa2332463782b304f61d3c3828d0f0936424c0e98c888edf082c106861920851c4631784a50e13132c23b44d38a52342a1a4c20b041a4222189c64520b105a6104816786f2329a060c8a102d20c4c67d804f008633245fc82b307ca0fdc17688a102d2341c614831319f6340c027804d18de010c0138cc904f21d3c38282c904ce2fe410384a50e12134c67f845900b6124c1a4808d148a059c06086f089a71bcc269470997f21c242498cff0c9e343a384ccc905922b1a269c4df1912313c09087ee86931dbc13c431382d230a468388a10c4e12fc18982c9199201045fc8495009631bc0208bf9004e11ac3cb879b0e1a1c1c26983490adb04b46534349811600141a480cc89a7012c637804117f2075c653431382d20f941fb82ed062633dc685846f8c6a476a189c59b0b56119c26981691852341c25f88a1004e0f941fb82ed19921c245fc805119ee0c4c1c28d0a86270c4c0f88d02862712fc1048a910c4e081c4fc81910a1611bc3cd831304f2021c1528b1719ba3ec4644819d163615b46814709840e291c01f8c6f06930844653416991420f941fb82ed0b56166c1a48c370f4a134c69787f9181a0104462908702d21b9e2558d4c82d334fc0b48c5f040e051c247827d933629140628b1682d334fc0208cd70c56099c01f8c7b08ae009c10380b1024a018465c821112b6032c04d87090e22276c373874f02d209f2881c2091ac9421e26e834911421fe4606804119ae23143d28d2f186e356c1588e1d0e9a) (ReplayFast.packedGroup 6 0x334386870282db0acc3d28c370066099c0a480c1040e116431f849300b62c0c62f80b10242430c4b189bd0e0205b43754b03841a082408e82f3062a11fc8068cf0934731f46a64997932e03244d141498f4a030461b820b041a082408f81510292303465c8c5f16060de405880550926125469f8d2f1a9a3f1c66b82b31656013463d81d704220224380870b019a12dc63ecd5f11b718cc46d4b2b88c2082c10680250c1213c423b47a587ee082c1f28207041a08243d2814d029e303465c8379092a34bc7e38049099a2caa3d2c20918ea34bc3d2803d181a12546b247a598fa34fc26e8d5b0c7a118463a8d2f0c46082c103820d01d6307c01284df058233c41358c5f19ae017c17f803b054e1e9263ec20918fa359263ac04918e931f6249848f181a34bc01e8c75899a40ba635c3f707ca081c10680ed01e2011c1744c35892211fa617c14d2245308e17d808c983f082c106826d00f60092595c2e901e52b1e315803b20223fd23d2c7a51fe929f6105820d18e929061d68298947b0e0429b4a338bb608ba4f7c2ad19e127b631082ad0cb121b65708a3d04822a2a2a4c207041221b410382090a9126e64bd823d12cd260636c86e5137125762498cfe92b7026c03780ab03e613fa4a4c10300a2313c6228445116601f40a982b5130d22ce04d806f18a6123c62b48ad892a34aa44fc07b226d21b64368957049e259a436c25b048225ea416cc7d194d2086105820720d51d4e15682b519b90d063fc818da3c20d12085c2f70ea6418a03ec05100fa2fa40398bf517f2040c5f2810b05ee138c608410b97d22fe40398bf50556014c03a8c050c8e0a4c3ab876d031a30340058207041220841a0886d021625bc416895890db081c1048a7f146620b61208bee80fb014403e8c0500f22fb45fc807b17ea0bd41f680f707ee0c7c416418d858e0d1203ec05100fa01dc5f68c0901ee2f945fc8103040e08240a98bef04523fbc4ab82b104222fcc5f5818d17f920861608820905b03dc081820902a62fbc114897280fb302423e80f717f201441fb83ed17ea0c7c03e82f517ca040c103820902a62fbc4ae8973042208f45f581e51291208616191af17e5040e0818051104230a4096812317f201a46274821826604c40958be500d2306a081c051194e3084092812f188a01a45f740518182040c04d8050903b081c104881d1042090441645498a9226ca411cc2f091e30c2384c37909ff34ac27dc48f1a75134e02f9056813718bc02184a70e110146081805107ee0f941f6809b04d609b417391ed113e134c16184fb23ce138c19044fb84da30941f691d718360bd445144d3840e21b41358c230192030c45684f11045026e08180510b560fdc1f282070b42166c2d3820909f6010401f82e709a613fc4ad8c9b1166308c63581310422287c4ac8147013a026c62483790452123c6428cd3076a3352459c10309f60f941fb804105ce134c27f895b007e014445982c3183922ce27f84d307ca0fdc08184fb00820b9c0288207041222cc617898113da027c1bc848f186230d426f81e918363fbc60f49ed815612ac61a4981820601441fb83ed0412051c04e809b18360de42478c31186a13741da8c39064a307c17c81d113dd256e103820914fa28c411e823f13da026c4c048b385862caa27fc4d307ca0fdc08184fb00820b9c02884ff184232bc16187f90e9a1db465b84ab158e290426e84df197647e462244ff80823282269c10309f600fc02080510562308c63584d319420f941fb810300820b9c0288209026208441bc809d09fd134e8f68d0b09a644da27fc05107ca081c1f6895b067211444b044fb820601441058207041a0824012860711660ac415584fb014613fc19f8fb11f7221cc11f888e89ff028c3038fb104122084103881d0c0e09047dc882c89f70144106820b004a22cc3038461020603041fb83e507da08246b584ab09f613fc05082e7051235447ff8cab089a1dbc11e825304aa2a8a7ffc38118f232dc1088c349fd330bc6888caf04220e046394d6b85560ac41a4820901523ec41bc8d0b05123fa42478ce51ad634427f4cce91ad63452685c2b11a16123c6684fb986920f941f68f8922120a2483b91ec9f630d246508ca319560a246b5c3c120ed35a65208cae89f7185430384fb0ce135461058207041a010443f80249a170ac466748c78082231a64dcc9b185d336e66282f5189126ee105820d08be010c012499b9376258c064899a99370b0c6674c7d8556328a63ac26b0082009262dc3f707da0834104811d09d20c82595c21114612c0e105820d0c3e3f1c46c4a4780b242cc83149f982a6260a0c6c20b040e012c1c081f10319236e2528ffe91b300a40178c2e917b16ac2d084ea91730cbc4ce48a98c8640223e8cfe9019d1e967b282928c3f00b40148c22820703041fb820b07ca0834081861f0f9e3f1c17387a48f9f13743b5849509261f423b5cc05091e300230fc103091a014406083f707ca1f3c17388a9092a124c30f8c35185e18bc26584730a5230ea30fc9db0c3e3544699862f099611cc2948d6a8c3f137c15a88b90c3e33543b58c5a9173333c3b58c528c3f137c15a83e507e618bc38884cb009a11cc29483910c3e31ac620876b8586427c8f091f88c3f0fdc1f684df064a04bc01482b5040e1dac1618c490162)))) (q (q (ReplayFast.packedGroup 6 0x18c416e856923b605b46aa456d8ada02740b68c088adb05b41598cd48ad305b468c43bb809a20820b6c16d09ea1bac2b6816d029e0eec31882dd0ad20ab46518cab0f1e33022b4c285041a082c7e3820704120de404382ad092a124c6728d111fd2349c85083c113c50eee2b683bb0ad11bae2b6800b019a1dbc10487090ad201ec1bc84930dd51dbe27a816c8dd70acc668456d82da13d404e83bb17dd05b604e816d17de05b42b6863105ba32ac8ed8cbc8adb05b42b4c2b3194105b61f282090776127c2b4856d02da002c03980770dd2033437582b3189222f4642831722ee0754114835b1cde25120b6c56d02da0eea375c127025a306a2b6c56907761c2406682dd06ba15b400586ea8e130ab41598cc48dd70b741ae8631050a0334025820b04120efc1e281c31fd619cc27c87a48ad302742b48bf5054e2ff45f9863105ba476c609456987760274104816d001601cc03b86e917d22fb45f28229024625f20b6c49f0b5616840b68fd909d50eee104865706f10d260db81f882db08341048315023902760b68349013a15a410483bb06f215b42508d1521ce347c31e815106b60d74179831505c231444a48c2a877701b413689bb07da0fcc37590a112c634642a983ba8adb0fb41f2844e8ad305b4462809d0ad115260f080a282db0d2404e83f707da08240b6856d00d201b418f8549012a322c67b8c5119c204ac11482f512e515261a483ed013a0f94226856d0412081c4f3854906f2026c03786ea8a93025c27985488dd734542478d108dcf18c417282868adb014401e86eb04160834373856d00491b9e028834907da02741f2844d0dce053440e46e7840e0824439416d86920fb404e83e5089a082c106806b00a200f4375816d04da3edc4dd802508c21b9c38486e88dcf1184035820b0b42169c10481c501521dbc2af857110d61b9a384c20903d20284384486b8492091c48146e7840e0824447886b04b622522b4cccd054e33821a4ccab013b16842d38209013a07cc0f385690dce09b43c789bb0ac60d2440384ff06f233021a4c26d0f1e082c103820d0412028404f8349004a41dc1e18cc1103a21ce439888f04ae21aa439c23f049621ca374c4cf205d1b9e2b486e908c229f404e81f30dcd051609f814500a11ba62b4809d03e61ba404f86e7019a1bac02846e9813a1ba40f9820906f220b604d84fe8ad30274104809900da1ba42b483788dd320b437488c5194115a604e8099012a256a04ec09d0ad2231c036806b190e0aac64448c78ad20274028803d06921bac0b68fd7190a0ac464446eb85ca231a2b4c09d041608244628569190a01ac0e281c3076216842d3815101561284255855e8ad315a404e806d00d60a9c6434569813a16842d389a313de15a41d886eb0abe12ac41746eb813a268c4f78569075a0ed437545698b42169c1538c870f1e15a42b184a3105d27be10585a10b4e08240e182a7190e1e3c85085689347082c10481c5054e321c3c78c9c92c7128440349498162048c42248c5808203320a4c9e7118902760a4803d0016014404e8151129202aa04ec00b007a01442d0859b013a054482880aa813b002c01e8051013a20be0a880aa813b00fc04e87a5095620ba4a4c4ab196d23167f88942905f074463c47a58412081c4f0902a8dcf1b9c67646eb854e33b2374c2a7194515b6136816da3da1ba466e414981361bac0a6815100a2025c036806f029218c414483810ad90526104882d23da0de466e8149091e05b22b6c6eb029a0544028806f00da025c0a3809b0ada31b41558c6e8adb0f9410383ed041220b41bc81d108a2208c4a482110ad91bae05580a3095601b467686e7019a0aac68146e7854e33520b6c2a719a105261538cce819b0b748d740c1819a1b9c3758d3f00b6052469780c119ae00ec066848d056605b4047808d039e081c10489e9197105b63758d3f0c7e016c0a4816d1a5d1bae41780cc8183033446287a5008230340a48d2f00b618fc060816d8dd61bfa060c0cd01821e940208c0d00b6012c63d8027091a0824046808b13de073c0e98d1d23fa3262060c7a5008230340058047018230dc0a48d2f023e04840b68c5e8dcf1b9c60648c59a7e20be24f8d4c8f4b34746af87038c6a443a375cff71869052606684a51a99033606691030292317c03a80690dd5052688180cd0292326403580790dd5052607b870319e2052469780cd00160fdc1f283ed04121e94606882f12c605340a88d07063e0bb465c82f5223a08a44628a8e92c705246978207041231d40558c37197208a44ab821118f607b468e482f829234bc08f8c75186e048c65c47a58e0627bc1048cb904522a32381d103019a01ec03686eb9a7e124c6064149841235940a4849518190526066806f091e34fa066c149019a34bc8818495181a35348398d1c82db083410484e3023a137c6ad83151a7e18f4678848f00ce2c0c15682a7181a010466b40cd82da30340a480cd014d05b6106820b1f8e335c22f80cd004a09b467882a70c8205243d280c100b205b462f84df1a7e124c581416d841a082c22f80cd004a09b467881490f4a30dc1fb83ed01ee048441784931a7e13746ad832905fe209a066c7a5186e08341058fc719ae00cc021804d181a31ec15989a3096e11c40b68d3f09be317c058812100aa32e40eb82110112) (q (ReplayFast.packedGroup 6 0x35a481a8ca2874718fc1048379091e208c6728c8f063b02c4114880285f712ac17d4313801600f402841538076054a17dc053180a18fc029807d091a129460084f50c460304267808b040e1ba4078804705822fcc38781a883ff053437441a9807618ac7fa416d823e1ba408141698036408a0a9c46b1f263fd204ec09d129605c44af409d82ea05cc4a1405380fe022c06083f7040e0fb404e8053091a41b43508493092a22b42678d2702a6002c0138045008e1f3c6398ccf1a66137c192862518a6015409482f9149605a40448a470e021bfc6728fbb0e42194c4038fa304f61bcc29f839502d606a46474169839e074c76b415388c2022c0608207041a307c37480f319ca050c16082e50c82314c66787cd005a02467b2879080a70274060815300a600bc01681ff02d1014e0a984dd013a054c04884610116014c60f8049008a011c67d831d0252137c6294053813a054c0488053011603040ff8ce50746016467d8c53025205b404641ff8c5e453a0b6ccfb117e05b2029c0c1099e02fc04581ff040e0834005805300f601d4079902f05ca047c0318ccf011a2f8467282fb18a502460a9809d01160304103820d08ce0244189800b00a601d426784dd0dd203cc08f82c105ca02345638cc919b605b2189c15309ba0244311846702a6027404583f707da0c841da8cdd1a12340c24f84df06262b421dac3a3117e0ed402a816d08ff04a4046416d8dfe1c147b187e5208205b21dacc4b076a01643fd43a38286316a048c15308c2027460f8045012211fc09483a309be310223fc4df189e049c65343a389ba118460f80470ca601ec311808b02520ed423f863d0fc61f948708fbb0e0a0e8c04784df16350246045815308c2307c04e8045008e188c04884dd07ee0fb424c8325113d126607b847fa1760ed62d585a10b36169c26f8c628123002c3f187e51f3a3eec382846d011a024402b81cf0746319c1da8c7887470a2c466431d8412333c63986251a6618f432c87e50e0a02443f78d11039e47f4647428b82e609ea0b4c569199d054e04e815302d20a2c013802f005a0304103820d099e03cc1728ccf0e223352145c0c105160c7408f86e8863b0a2c375808b0182081c10684cf0dd2050c0798c5705820b9402a8cd1011a1d2c3c8428b8182197418e84cf05150c76023800b011616ac2d0859b0b4e0b0406d831d1f761e4466986eb0266328218ec31d0e021e7c0468133218232ca18ec20d0412016c02c805519d2315c18e811c8517081c078811f01821bac6a3862d0ce105a604580c119fe016c0b4828b011a1c047dd83a3099e19ca1d1c08b01820b04172879119910a2e103820d093105a602d80c1040e083408f8169004e00bc07684d119f505a608f80c10dd2047c31f808b040e011c664828b009233ec35a863f20d1054e04e816902a50a2e07882c1074505a608f808b0182081c0b4805b0c7e0a2c26786e901e2009c02382c119b20e8e3c88ff908fd0a2e31f808b0182081c14584cf205e03c40138049008e0b04667862523d50a2e31f805b011640ec85d4169811603041038d43099e1ba463a80f1004e011c69382c119a242ec7df879082a70274045820b0412054c136816905161bac6a1863d074642ec3f28705011a02440298057039e1c4a1d1c08b0182082c1068d2708be012401286e700a60e8a375c08b23d10a2e136808b0182082c1068027000600bc016802b0e0e1b9c84c86eb00e6009422f8d0f18e60b941458d348dcf16ac10385a10b36169c1068cd30dce349a383c207041a34cc3738cd88dd7081c1068c530dce31220b4c09d01160304103820d02d21266013870682a7027404580c1040e08340a98641093233fc37590090e0f00bc0168cfb19921b9e26882e501e512660a98641013a022c24c8d430dce1bae01390088dcf12645f18059017e022c06081ff040e083426786e901e6050c1728c6119b200b461144998c82016404582f71022418a0a9c09d011603046748a450ad2331204ec08b01820144081800b00a602740a980730dce12643758c250052023438287e502da1c4467646eb8dce030404e84990dd62364014802b187e3074615907f18751bae320805100a6040c045808d0dfe3d8c82086eb05ee402467f46eb8116190408190091a851b9e27181528c3f12dc2b6c62308d51266249848d092a276a0b4c95d19fe22a468441538116040c03f8153131d0276028807b013a0fb403a83f7063e014c005808b018213740318169198a3374612856d19c9018e24c806282d3014402981691a12336461c8d330adb125429941698c3e40740288053020615b43ac8705011a05a417f8ac30d42125464d46a1892a33ea2b6c64520c60a4c189c2ff189d05b667990bb19c905a624a8c52813b0274614805100ea313c03d8cdd00a6022c06081690d4213746844169891a125467d84cb1f790276028807500f6022c04e84dd117d02761f6805100ea0fdc03d831f020601fc4fc408b818205b404e875302d215a4028807b013a05a42b480510ea601cc0454169856a0acc664408b813a16ac2d0808b09d5027604e807d17f215a41588bf281171d4c326856d1fae0ad42b6895d191233fc0b482b30c7e332423f86310ad21e9c028810318521c1c005802901160c4c0e98c6e8adb0ad467b4569808e1b9a0b6c0c10ada) (ReplayFast.packedGroup 6 0x310601e80a48d9731046398bd9211e1ee41df91770d96296a639cc4118e60efc847459b8832268c16d83810b3531ce57b8c4117b2047c1ad811f078a31e452d8be118f61f4c6394c7b8d7e31144d18a8e8fa701a408e800d0fa531e652d85ef18eb03d42718f5c98e7285459f8b7d01020a3c6d24c6f851e2df2636c65100e60a72633c069014e003408e4c638cf2469238cc2170e3204d2630c36307f9317e3bc872e9883310484747838bda08dc3c18f5c98b701cc03b8e1e98af19e43674c5380d60722628c6490a9e1aba627c41908a1312e8bb91c90d95312600781c8988701b483b4c418832113a61fc01501d9054e041815286031d0407e8765060130ee0cd839c9873176c7f04c378f7245dc7d18299237630d603b8ee29863002c14c4c2ba3923e8c14c80770ac91f7e2f784410fbd231e50b8b411572231c5bf4c1198222dfa614c6ab0da130961f48363022e3d72611c5e50e111e0e0d581168b1b3d6407e87830b1a08ba60fc6e117b130760628f509837101418e4c1195f20a3c5a04c0d83d608da604c27116052b1e36182bd07f91e0e1018f590ec22b1c3c149db8bb6276a602c1af1f91300603480a697fb2c844568a7297c32f8459f46a981d21aa2574c44101ee2ba237bc6f70e81045e08b9044971b10a41174b89a2162e2208ac1151719236607e842911b12fd681b800b20652fce03b829c97db17bc7b44beb8bd61b3a5f4c69907192f960be818700492f8e210842315292f8607e8ab68fbf1f7c0398ae8971b04440124b2b82f2009258dc2371062072258bc92d12621872581c36300492b460c58b8c958f0c041cb822a8d53173c11246a58d521a9253ec17d00490c861908a7d06492a3e71182a71c41292e7a78a4b04452a1e19b833d160d29f60399076949701140774a4784463d3c0229032948b2cd457083351c4a28965708b3516e246ec4f749f99f960e424f7c28f066a3a6a4f6c36507f9276e07e822e93b3181430086b2915322a41c844479eb6111a4d1c41906ee44c24c5c01d039126263708b9492e71a4430e49638bd61b224aec06d0531256e1ed8302929702e415f4949867a2c824a3c5ef08821b42341c6830c391a96352861c912b199c44a49038dc22d4246cc5d9045d233607b8f5c918f03f40cd822a917f10e41fe48bd808e446a0c5c41b031522ce0d185d9045922b62e18a2491530fc41774895818e0b3a447c41b1e9d21ce06391d0827310a409c46f38dd61bca435c64113d914ce1588532905b194c89d4677801a19da411c433233520862e98f7c812f091404b481d80b630d2408c25523a9098613182608fdf00ac3f7480f88364602403c40922cd126e014849a8f9f0ac485547cd856629123d2c05922a50e960af83a4840b017c87b4157840a055a373c40d0dcd085e2088216834f01bc0d3478f80ce358a3c5c40f233d1dbe20e8f56831717340c5476b8aaa3f423b4c07922991d4e15590de8e9710cc83a46438c860be4390c65b0cf51c4e103878a8c5b105c110437b8bda18b20adc37b02b51c3e2308c1e8e1301ec4034707809e4052379c5ef01ea0e847b486490d651bae21991848dd3468c16546e78b824762330c5c10cc2476235ac5e30af217e2350cfbd20da0b9a347c5bb02e2104410a45fb8bc217ea338c403067a111a18ec5c1063918b621e811b0475155e3278557091516ae20e918c8b4303748d4459b8b3208922a2c427033608ac3a0873f0eca1df47b644fb838243b224cc545045904ee1178e4702750f562ec819d04590ed62f683a3821a3d721d0c5ef08821b321cfcf5d06f1085e2e18216868f104410b8739101e1b1218ec0c5042d0c4e59c8b87066e270217dc44121c90a861d083d5073d09ee150823682b7056c34741ff80b241020d3c4a1185d05b62e584b104c9059e0b382b5055a38ca0b3cd810556360a0a2c5510d6103ce3169000812f08f41248966812b18bc80c407d94c2030c58b405380a601f460480f3012a01a40a2409580fa030404a809700de13ec060807d013634aa04bc31302d90256079831300fa022c060816d07ee16841f685a7041201bc04b806d00d6025418f856115a22a1c0b340f386260304079816d83fe0142079c0f3062601f404580c10b42169c037806d013201a4035856102da0fb41fb831f0412260c4a3896f131606740b3c167191103ce045807d01e60144081806f018220b44c44167990e0bd462141538c56054a079c31301e501f603e816700de0c4c02880f383fe0302070c0e10cd901f60b3849f05f6014c03e80c120da30045fc816708c2022c103820d099e050c5f481a7183e03cc5fa82c105ca437c5f9875500763eec3c841a780a60bec03e80c120da050c5f48bef1802188c08f8bf902ce022c1fb820707da002c0138045008e13745f58bf318220c9417c8a4b063a09ec0b7816b088a44941a38bf50ed2194c40387210de614fc0d38bec863b1d247b190df113e2fd217dc05300fa03045fc81670116081c26786e901e22fbc01380470582137426f8bf30f2230445f4874d05f204ac7a5416780a6030410482fb02ce01f4836876b13b1059e18982fb011603041fb83ed013607fc0b6805100da01a418f83b5063a33fc67d848f02cd0c76035806d074633a46188cb31926190418e43b580d20824459837918890e8e035806d0746))) (q (q (ReplayFast.packedGroup 6 0x33dc07a48ad810a2eba0b4cc99023e22b468c402182d2008408e4d1983960d6a68ac5eb09ba3f7266dc36b07f922b664c821f082a46da2c6c15f0b19087e10f8c4e8b1b1a4c1b5421f843e047c7fd858d193210d445691bd023e03d42f78f87080608dc0d280ad03ce1bcc302828519922bda5e0c35f0dd3109c5e0440386320d5a10fcaf7080604d45ec8a7316d22c843748bfd0822030c10f48ad99b6110c0cb88ac99b72e5466d89e1115b04d44564cdb993210d42f782370742345450c831919b602b268acc99086a17bc11b83a1023e0d5c056845119b70ec486c48ad95ee100c5ec8a73142a2da459086e917fa104445680c30e6a0f6c66d4d11881216f48a8495b851e256c8bd495d8532257403b81f49a1f0d5c68140e58b9e05fc07246a9883a1aa2685c9dd06ad276e2199110885710ac4ed4bfd95ee09cc59046e997fa2f6210fc7350e661d7c3b986e881cb039410f4cd5822e33540124d098c9e3ff2683cc390e7e1df461d46ef856e101c3774d03882e3f6a61dc35f187533fe20586c4950f17945434cfb801a00740c949ed97b227b45904cf789c63e1a5a1c40916862f8a679c01f00320472678ca1519d305bc0ed4ce1886a312266bc42522b51a5634a850706d533468c286b0996f007400780ec994f00740764b4382ea2d0a642c03d01d931e6146830498931054228471fa3721c7a18cc0f506323e1a0b5c68b0d5d055e0b58156985310ec6144b258bda0f7c7ae431b964a1cca05cc31b01712db6022904887af1b4c5b6430982de1ca4403430586120f5c1824c1182ea0dca5f1c4090b7a05d410a48b3884e22ca5eec6010d352f0e8e491770da122b62058bc311592f360279120978705bc1b7c7330ee60dba5e0c1a30bb20e748c4822c96873e441b94b23801e005c05143478b860d1a57dc2ed05d22be6023912a95c312842b04abb98f232dc569468380963f9233fc67f0d052a5653a8c4901dd2a1e27584830a01197e32f84ea94ef002c0c74a75802a002c0774a5b807a43a2519c42d146528667c3843d08a20c6407a49ef883627ba342c68500820e2209ac13517b1285e20989fd877e113a4f7c181152a46a209aca5b039604d24f6c667177d262650a808115ed231e309860b0d651e36395873e8e870cec57047198bce1b42365d18907311a161c48ce5050d19c6318866e837b06f40dc802486030c0403b831e8cc71b044f6458d95ee100e19d8b2086031a1419241358d962a1c668811f026a0efc1a98ca9194e0f041b0845508760c046d3898908062d0420d83fd190e00540368069057e19f46424403823e19c453a8e02826b2a1c09a89ef07990e1e2e58fc4860f36941538da2860326243a141358d96047c1ab8135086a42da09ac1350826115209ac13508a902e605c8662826b100c3658a8719a20f1409a843319d20c042c98c8b1eba03dc1c380c7060e173c5e18bc0870f0a642c6811f1ae638046438c110e3229ca180c22306020c1e3c68a748603163408f8d73015625748888e01222e01ac608800f007e010c0e48dfb070e1b4c50c4135950e0f143658cd1026a33a459f80c7056e0c1c1808bc31f2e1e363698ce08807100c22a47438e86285a338cc7d007a00540754403817e100c2198af908a1163650a8afb0e85100e3658cd1026a27bc5ca8be31646100c338878d1eb227f446382b70b1a2aea4f7c6cb023e307c1a989ee826b1b2c5438cd1078a2cfc6748a15056e2f742078135156d286653b8a1902e22f32598c68b1f1e1a6253ec5070b591c4e592873e8cef062c20d82070b9e442c389867714fa223a54acce51e820e224feca95168627f461c8b30950f047c66b86cb06b22a1c7524ce5871218d41c64c578ce63ab2612c5ed18492e2625a80ee966b103c167904f0d8922fe1b088be950f2a1c62b8b34912b22545c44cd7815a2be608f86cb06ad203e40783e923791d0e0408af88e2f19e43a1413581fa33942c68cd70e2e020409a4bdd99ca2ae45ee8af913b603f467843019572231c608830099e302046784bc38da62f0a678ce47026933b601f818e98af0cdc1988b12970301c40e14b258e56076a55dc6d715752c8e5898b230dae2c9244ac40f0f16413c44a4afb9702020457d4b818da628622e8c64f0d5d0c1e212842b170108be2148f590ec208bc18385d118ad16367ac858d13b62e02674cb230da62c92672c42908562aea53acb23018629d2670ca7701862c9266ec5a50b3214d266dc75f059533666d482ad1d39335e57d8af899a33344198833515953346569833b160d30fe2f784628933140c2ec84988e531ca40ef4a458b7a3342512cc7d007a30fa4f7cb7115c22cd45128a4513de03f414c8aa319ab06bc8714cc999920ab41598edc99a7120c2b04cd182e20852667c2a71d39333616d83888d0b1a1483b831e999336dc1538dc2998b05c47bf4cbb87d2113a65cc0150531084e0628212996f0cd459f4cab81aa02f2651c4110639324e649873e8d971b2c64c8435189d327608b90e2993710447ba4c9994b62f62365cc1f172a1b2c20c834b08a12bee3698afa99271cac0ee46cb8d96313e60f8b948d971b2c6274c8f8bda322e11b80711eb9322620c818701c60872643c0a318fa00fc10e4c859d36389417f8eae98fb00f40514c7b8b26165c2754c79866a2bda639c06b0385) (ReplayFast.packedGroup 6 0x18d45f4804118292fa6300848b09be18d43188c1502f311841fc85a907ce09ac58281a70152054405e82ed004a05e414146718d861b042308be885cb1b0c338866d05ca12dc5f380350ad9354678d852b1aa13d0636086bf0ca21ab22e8c6c10d7e1742771c64f0aa21ab2770c623092a41ea76fc04f07f20f9c76f4b238d820e0c5914edf85fa1c441764141808e0b6c0a0903283cb05640f281c89daf1b0c2d483fb0b3e166469c8d2908c23422757c4bf08d53a6e29486989d231b0c16e86709c8f124c24a8d289c6715843584e239a7a123c6964e219a2e019c6714ca5873e329270fc6c30d8209ac22f86370c3935766ae90bb1a6138063118d369bef0b147fa4de59c2a123c7094b0380da2c0a6e3c9d50cce271a6e2c41704390c1e18382b3055a3a426e1c171063629126ddc257063936e611b83789b6f178c21982369b4712c47e04af987062be26c1c059055202323ccc4bf006a1e648574d81a07a02b420a83569aff10a407e85d5027506560ca91c09ad728444fd80c913c535a660084ea9acb00fc8744a77802e29da6b1caeb13ee020c4c742258b9208926afc807201e0f526a6c43d0bde3e1c11b81ab022934ce204821498db31b469942138b82084a407c3c5101d296e1238d4c8463109c118414b8296296a6adc41720791ad62e286b4904710544114811881220426aac3f700a619941f282ec8ffb01c43fe4661881a19825f2c41b17ca30241c84cd38716451c1c4417982f2334a6a8c5290719353621183d4971b03f45c64d478bca15826a1c079091534fe4c886d313252fa6329861c874f0e9c5f48d7f025e37da454c8a908e934ee300848a9a6b27741a94d339f6e43b48e44d2fa12a13aa00ec01d001e03ba0c7c15d031d33ce1358cf29a33346467c4d2b882640a204bc5f1012d347e6d382ad1d3522fe10488be9a330ad45ff494585ee2512679c26f05d133c66788ddf091e3792678c493092a3caa33ac6310ce93396332805299a7141c669438f9f7a11cc3768633071d2516322900a928705c40ed48a9809e22a204bc9e1012e17c44f0894504aa255a04bc0970486250a503ca070abd09ee3288a0704f528860628a2099a70d8c8624ccf999e3a522dac00d0016047212dc5eb128e11048588236849f334c127825b143d16c62da85b70b6229ba669ca85048628da64cc62f08e5324e1f483df07212cae01f8b2b01512fa609481251ae52c160378b038082029a567c73b0459289e06380c3144d2b1635f836121f9290e52182a705663712521cdb9055a3b7a4a6c94d054e0acc6e3494d9b760ab477042618be209840cb896104aa2532454c4190092013445443e387e20f8c1c84999818a290a45cc8b91331267e7c28b0307f926664cf899917d22b124cfcb05159e0cec4cf48b9958622e2637c60d0c021a62629c42522f52fa61968331130d1a2e1c6868b132b33945f448b99172265419c898295870cf419b833f1585262e00a898a93330cd4196899897fb04348d84195802e002c0ca42318bb2068c118480b821a3e1a3e9c2cd16d11e2e21a8c6e8eff10a41ea42cd9932072c4c48435167e1dfc53991a11f422f645df832b06a2102c5fe8b2113da0adc166875f10161e2a3bfcc9903962cfc2f58fdd13120e8c55b842915ee10d433c8c5316fa1f4c1af917b0efe1d946128b2118df10548cd4c25865a3092629cc9903962cfc4c483a3156e10a47f18c531cde10545ec85c315ee2c8419682b709e22efc4f680c91669314e5e98a15047a06741ea878d19e130ee1a88fa0984b0adc1814be1879602b21b7c17506de2f8a55dcc3b06be1bbc3bd48ad915a340a1d1c5ed08660e8a4c4c15f139d100e1af86ee860b092c54c415f989e100c64c843502be04d48de8a2882bf32640e5815f0bd63f7433c840315762cfc5f08af7156e1f4c5be8b6908520c141af916d22f5057e64c8fe30396100c0af83c31452100c4c48b3f156e2f4c50a88d9033a324a5c0c4351b792c8e31a869a82bf32640af8a8f882e46da010ccf3004218724fccd2717011f4e59f8c6f15ed100e0af84031a06313a2cdc0e30b1b05fc10e440388061f4a1d9c3b30b19100e64c83a101ea192422085ef02be081c35f811f082e3e1481e8f87191608dc45684030b36322408989310762474c612875113f122b61d08417207a11042f7823707623e1c07a82070d7e16341fe80b905be420c10e47d39932047c18c835a82bf057c08f8d1f1ff51ee6147830522da0a82379c1751b29057e0af8c4e874f380c6d381211c49087e0f3823682bf057c10f8ce119310dae5918c5282d30104051415f9932047c68c821f0f720b440b4834b082a326421a8af7026a0e9c1e58dbd193210d409a86bf0de634bc54783fd0d260dac00782890c0232642f581350d260dac359815f0a0e1f4c2ba8cd28fa7005c007811f014e22b45f08d7e8de710d435f8209211a1bca1d3c21f0f720b440b48415193210d435f83c30fa60ff41d38dbc8fa7087c1a58af7023e08246958bef0fa62a3e5f08c448f732bdc3dc8c99043e0d2c21a8c4b1a3e2a3c64c8d2f8bd6138c7ee4d27803a005c08e497388c625cc2d647b9993210d46de8af7043e0d2c0b48d1f0f72349c547cbe1151d349e0b4821f06962bdc3dc83c31a3e047c3e98d269a57020450a4d2793120c1a68fcc991a3b)) (q (ReplayFast.packedGroup 6 0x2eba0bcc03b08d9041e02780010e1e455a000c17900022f3408383831a3505e600081071a4618dc4b385990b4a14dc0278fc2820f00045e683e707ea041c2528d50820f000470f81070ca22f341c18d70820f122400084a5179a0e0c08386bf02f21b4c4f08aee82f300042528bcd0706041c4f08aec82832bfc36a8afc821707cc054400580d61522000c001000a042c5918d488217000468b408d95fe1b4c57e4005800a023459184dd1ad9023600284dd1a41001604681ff19f202340ff810b02f200145ff82951f3a346c24f80050c42041c2cf83ef1a2600bc01c856d185a12dc0a0839f19590a5631e865b020e1f8c3f9886b075e338a0ffc10b02f218f4002865b03fe1f847b187f116460ebc14a8c14875f424444f429596460a543d28cf4852b18f424082ad00b20a541ca8b230ba235c20ffcb23000a041c60a8d7110d60ebc67a410b82f200143108001020e34a46038d1702163e743f1886b19d60ebc6a5410b820e00e40858c3282f300040bc8d0102a207fc2558d3c83ff010433c85a90b3e35a20bcc1070b3e0fbc2508b0505ca187a046c0050cca0fec046804100de128458281470d0a05e469d8286811b0fec195863d000a188408383f907de023460182b50cb21f847b181ff0ed6339a0ffc2f703fd02361fd80050c42041c3cc846b011a2f9c57c8c14811b041c3108799065619e4332802f056a42ec3f2870509362be4046898f026632fa24dc3f907ce0bb42378c3c88d7001408386210f320fec1958d1921761f843f8846b09360bcc17b889f184d126e31e8721000911ae083832b1a3242ec3f087f107f618f4002865b08d619ec17982f7113e2fda235c107000a42ec017867907f61f94382808d131e04a43f087f10c7a196c235448189be3132235c32b07f20fbc33d84df1f5a0bdc235408d86560fe41f7811f0286360c046832500aa11ae44f8c4c87f700143108001020e34a43cc8c331a2e042e57c8d48800b00040858d291a8200146038d1708a63522002c569186600d47488d010c62041c36082b5025e001485d8d4509020fec25b8ceb0ada1e546c143fb8f3613b445540058c4615a46198035020e1f8c3f28f9d0e161c14235846d09360234160850b039e001402b80cb192a083c0b8868318ed042e26e810b1d22358474884610d8616a41fd859f0b3209ac31a8d0901fd0b9625081511609042e1fc83ef02161dac083859f07de0b9466f82ad14fe1284582861f828e0e7c65442e5820e167c1f782ab056a2fdc2508b05028e3292085c10b05c911ae08391af0cea009c30f42e5800209ac69886311dad042e23081070d8616a41fd859f0b3209ac1728d5d217618c408542e58fc63e74311810715d6127c2508d4f0c62120417284b7005e11aa3b5cfad113d19d63618674891333d45918ce289031b0c42140658c7e437201cc0351d5d000645080010c46344a000c1070b3e0fbc01c87e30fc23e747fb8489000234dc0328c15095628f46dc8cbe80cb18fc40e40019fee22846898635020e1b0434c850b08da00048604039891218fc45081071a46196488c86350c7e228408386c11a4a344c63880390d32142c23687931fee2cac3b58f41191a14fc0328480965718fc23e810707de1afc1fa8e2119c61204156853f17fe1ac451e83b69143041c5958b231ae218fc70083af19ea22843f0865913c30ab41558c1513c23432450c3af19ea019c31f86c10d7e3d8c7fb84810a7e1ab43588649072a35b482e88a120f20ab46868c65182a12ac86943af8d821afc32883af0d5d2cae5918d568913355c31a848894ff303c7488bfa947b0104255905e93c312ac4dcc1f3105d259e025914489131b0488c848892a72bbc3698aec8d0b0fe41f38a3c8913337434c4107820e1224338848d1e361a14605852918291a162498d3d0a523522338ce47180e123c601409793c2025c4dc8952832f065c13089531366094c4b34489820e12341fc83e7008219c41418bcd051218c42448e230d0a02ac51ec14d02a20bb2342c1f31a2d12263388bcd07de1224034859f00d608ec0368a3d091e1a146484a3d820e19c45e68151091e123471190731a2519c61f7848900d2167c035823b00da041c24683f907ce19c4055814d02a228f42478a7f0d0a409c04d82ec8d0b0fbc1fc831f19ce315467e8685196129fe64b8c911dbe409a51ec3ef07f20c7c2cf823b18b233ac64a8d01196a1a1617a8229055629fa338c685020e345c0f986708d0b123c1f383f50ce207cc0f78d131ece0e32338c107091a16642d28e231a363c6c2298a3c89130104083848908be388c24680a903e619c42478d168ce3117c6894489891a010405383f90b521224617814701791226020848d0152029c08383f907ce0fd42d2826b004a12240a88c2f0ce22cac0b181e70d0a0bb404d8e228ce30fe41f38283051218c41764489a0be42b40b14107820e12342448f1b0b3e118413585990d8616a41fd86371a1235642948d7089131b0435f8d2d1dc634e2085cd091add041e23086c30d8209ac5f4861d091209ac361846117d2167c2cc85a907f6342424a848d183209ac36086c308c21874325867107f20fd42d28041160a0a1c160810b20be42b40b18025232e041a085c11f1aa6051c0a88c5d1a0a33bc155805f02152fa624a848d0c6a2fa40378c1497d3) (ReplayFast.packedGroup 6 0x3ac0284b0584de09c420a8cf319ca0ff2157c2af0546372a57fcdd903ae3972577caef03aa075c7254aef9b2207446ce4aed8ab234ba2b0c897047e21ea093c1270ac12b7641b80fd11c12b5e0408d94959f13742b248a7916a1b844534aa186623d82541cca105920302485c6e50dbe242a53fcdc71339295600a800b01d9290618d8c9a947b068c2138f6a859f005400582ce871b0d841e0838c946b1adc2dd8784940b1b845b949f1887a41d24f2c10d21c50dfe21e89b082b7056c5b986e117050b3e2f1886b021208d20adcb8313e226bc51a8a4116ee28f450284170b923d3c747845113ca2a8410386bf1fbe462c1bf8a0309c62ccc12280fd059e2c3c16f815b1c5929062778a3d8dbe2df21bfc41708a2113c10386bf1fbe462c188837f079528d621a8a058da62e12167c667059d27c65c186df09ee2df24f2c8fb08561d765be86a78dbe2e0a215c4170b923a3c4f28f4e881f1a9c351861c859f103c2e48331056e23ec78684171e9e02fc167875d13ca2a842158245140618b45bc85bb166927966db894f0e9510ae7ac842b01fa2e1421a822e8d0f120c6a3432585720c941a6831f1f061a1c17349e18bc210d436649b18bc641d400382368e271c4c116499f8b92463a288c5bd02ea14424c2c19d0931026604f80990049033e16380ce929f02cc0228006927b3d7449cc3df04450a2e3708afc82f300dc7ce8fbb051605e223fc05508fd015e0e9805681131d4c80b8df2805301540148088926308fc65149138bba435a484c5d5159e17ca471c64d062e0e4c14d4143828640ca455c6b3158a1ab2003c0071acd22860038d4c9137001c5f2487f800e3022437c007133d06f600381bc90db001c66a486b800e3012422c007193919fe003867e8cef001c33b4783800e1e0a08bc007022d045600381148d4b001c35245ab800e16aa421c00723a520ee0038faa9063001c8cb47fd800e1ff2406c00720591876003861c804b001c0124803828e30023ffc1eb094a236c85484c90986152a3fbcadd150609344c247f1929e28144d8825114a9023e021847480af00b402b808e8ba3167c35f85a50ba238ca3eec6c10b32169434d869d0c6614d23cdcb6f161a199c5af479980da42b23cac00105620aac6634315862a29023c9c6c10c663a6a3b5c88511120cb444347478c7e040239dc14d18810d0609283408e5300fc03581e101491c9630086ac8e43057441883df1e9d1c6621a87188e1f1044064880c86830ac416183408e1b001c06c9096890312047398da903a6393a240ce491b1e07446cd446d890211b2343c0070c621e6a001c84500064022342c00f0e491a0e68f82b50556369233ac3c12251187e3dd87b0864b0ae41a683248a9317843644007800e2424370893889eb10ec36742ff9d463b6417f8e2e894338e477f82ff1e390ea606e82e6800f0ea44988007234a128224dc40d148911860f981e70ac9117e20b91088753001c7ef845e853b0f9c228400788be001c24d829c872b15cc7379064800f001c14ec9310dbe24e2003c45f000e1a1c27185f709ee187c1d4883b08c20e546224007800e0a742a44007800e13d414e893119ee19d444d824d107519d634384e31f0e38a400384f508c3118441d46358b6e18d232cca4502e21ca230fc2090c3d18d612a86348ca316dc12c87fe8c6b17cc3ee88108c531cec2f946278852357a310c0011ef1187e35f8c3e8c3316f47bf451197c62ecc288461588824612307cee71dca0aa46df460786c20efc21783b68b4309642f9412d8b4204b40998e0c8b4337440988d7a824f048c0938d7a8ac336240968df889ff138c7ef449b840e17241d4445f88be24e2230c89b01fa238a22fc6d312790e5644d823f10fd0a762798007800e244a14ac5dd0ac106c621989e481970f1469540a98bc6006e2e485f8802718a46fb40078196001c00080130036123424d80a70c1e181c230845f09fe3de405482951e0a0aac0d84295891e02a600980070002006c303860f08be118427f8f790196126c24680a9014e0a1c14485a1023e3c1c155864110de30bc0a38e151d8e38fc10880b11cca200c0f082948197004c00d848d0936029c230845f0c32054478b400788c21854779845f1e5600ec009801b0936123405481cf014e047c3078c2f02a2051c70a8f171d8e38fc16187f901621d243a68f630e1a1d4c0658f07042241dc14e8e65072a0bcc0f080071d191856009801b091a126c053845f0c2a18660a8848f1e251856009801b0936123405481cf014e047c307846108be30bc0a3848f1bca3bc47608e3b006602c416187f90e921d347b1870d0ea6032c7828f4720ee0a740f0839505e6001c74445498c2a183c3038619162e128649e86d51271126e22f846119e1118e2ef85ac87531afc2f0846287270ea41c94489829a31f2240c17302de28ea236cad7146a05c44f84089824202220d8c63f023e06c4246814d02a2051c7098f131d8238ec2368f051e42433479b446d8162010440182291d121d1c79041b182a23c4c0a68e13028e38ec42b8f35016218fc020811f09ea38ec7608379044e200c782864d00da310c05481b10fed11ae2f185f887f70fec6d781291c510fee099812b1b0d0ebe8b48cd08073189c01c439f8a6a461c29b42959d1a08a471f424f849e21b20ffcaf70cae))))) (q (q (q (ReplayFast.packedGroup 6 0x42e476c403180063a640198ea31cae00dc01882f305f23b6403080ff202636d4094808980063a641588e57006e004c3a7870500663a8c3f787cd1cfa3b343b48ed280c3000c74c80331d46395c01b803105f23b6432682f305621894317906d1c16049405882c30dde12dc74f8476806300c46da812900c203fc83683411c1501861588013058a0632018c0331d460ac402183411c1641b407f8013058a1d343b68345023e43a2001ce570c6e000c018802b1c1636d425387d4800718dc0278cc1000636d4044806d020e1884766864d00c23b6404d848d2182215c3d08e0b0fea15a432180fe81373ef42788b028113000c6da86371d461d4c3aa870b094e026c7de87d501fe12dc70581250162033a001c637009e395c6608cc302520ad404481d31d7a39f476980031d461d4c3ac87051b061234249832509b63b32001c3ad1f3601dc14c90771d9a0bcc31d84930005022615a8cc101123a8c151884d1d990a8e151848d056a37cc37f8ff700aa4302151c2b501123a8c0948cc119863c6c7de82a31d9a1fa426580fe854705b438441a9a00e3b62057c10b1d790246021837a806702446da80331d9a02bc76286250546137404d8ed901fe0bdc162865b035238bc3a987550eae1fac3b686690dc20d0a057c0af1c5e06a6019814789be3b32057c0331d9a02446da806f028e382c01e80af023e4432057c03b012236d40a38e0b007a017c0198ecd054613740a68ed90c8a418c3aa8fbb002606a407f82c1099e03bc05784d2828f017c0198ecd054638743a48f63028d02460488ec50c5601640198ecd092a1fec102c4dd1db1024602c80331d9a0a8c3208091028f418c3a98ed909d238ba048c02d0eaa3d8c7dd81470ff2004c2468e0b20da03fa019c0910c8e0a8c2468493091e36d476280330752010c05387f900d21d247178f6304090ea67058091091a124c2478db51d8a3b4c019803d099a029c52a8a752266173420e852b1e9d051e31290708123189432382a321f100ce32382a3029a051c7058e2f058600cc048820486f701bc24e80a686d33b6c2378ebc86cf01b40208812869b0f0c3584233846a08cc2c98938864b11dc23c831f8992130c14bc5190b590a2e007800b0391093e02090f281a7034c8cc86e10db62c02069c437069a475c15c831f052e0d9c069824f1aaa0ff420a8ae50da64664573424f886e0d348eb82b9063e0a5c1b380d31062082c1fe841501b70a2c57140d3886e0d348eb82b907ce1b0400083250752034c06d8369195a3e2c1bd84f7049d0dee0a68d1886d306f41bd4367886e0f841b3836910620c921cec42707391c3e2e0870e8c3305d430c484d8002455a09cc5d50271001601f8004909715ac4894847880a36ea415c15b14a520a66458b1a904f10944ad482593162a5240bcc991151205600089a28273093409c4813800244f23e8c5e7081e1b32138c26f04e21afc21a83fc875310741d4476b8da624ea070c6170c1209bc13582e701c233ca028c05112091bbe01987d11fe91b1e7c08ea289430314250469f95ba225a288cc1d1835128645a80fd0ded12660f381f30ac50abe1a58431055e2c12201c5030a210e760d18498873706642a143718336370a0d0c6e50dc224ca028c6e11269008e02884351276186c0288435085e18443578371034210c4219841f04da006401180ad078a070c1cd876b0bb60e74451884703363a0c17a82f710290e76136826b073a21340cd8e7f05463a0a1cec26d065a0a3c425819b1d050e6e1cd826d1dfe3a141478889033621321cdc885108e066c742437180a210bc47d41a180a210c421786090c3609ac34d81a1118623a446b88a5065a09cc77341a180a210c421a81a111e60e6c46941a18da60144218842f08660684443888b111a22241b8888483430144218842f086a068447988d311fe0e6e47388b706e309b4135832d051e09cc76e41a180a210c447281a106e201442178019086610c400f811d086a107c308861b0d5e0e6c461882b10a60cc407e82451c490e6e1cd80fd1c720cc4460884b048a341a1cdc6b9040620a44128abb102d06861b8840300a210c400c801f0866047421786090c360684461882b066203f47128e37047e1a7c31688708343186c0288435085e184435782030bb60dc420184310032007c219811d0d72107c221826d104e20a4412835f0dde204c3bd86c7073a45ec1cd86790342251425048278c36014421a842f0c221abc1b884030862006400f8433023a03f471c83311195100e02884310032007c219811d11762354413842f086210d4308861b04d61abc20182731145100e7188ee902563a621b8c051086210bc21a84031176235446b840706be228c13983710ee21de44578a3d11b922be30886090c3609ac35786d91df2237c863869e880722bc35c820300a210bc20f88ef119e100c47e48af91da0144217841f09ee1dec36c88f906be45ec45748b58baa09345c647958db224fa307c6d311690abe136826b055e332c1538cde855f09b43ca429d8c1e232a028c29d00a2104c46586090c361a6c4588b0f11d90146157826f003209c41fe8051029a2c3248dce0f0422396a307c9350cce246a157c45108261824136861b04d61a6c45882a58c1e0abc77e82a51ba52c3e139826d04d63b9c1558ee4961b004400c801f040e) (q (ReplayFast.packedGroup 6 0x44422405d802219fa02cc0110ced015e008878280ab004408b405180220452027c0110d4900ee00889ba806f00444214035802220ea018c0110b55009600887fc8047004430e401f8022009200cc593046d004600c801100a2008c20a8037055e00dc00880e111c20cd441b401980220144056801100a2008c20a803719e619940458271006a09b4135801f003200c466481ed22ba133c0a68c84803300440288037006a09b400c826b0912332201cc51d0b0500de45380110046338430788b6806b0044137826b213a008a009c32705660a9c6e44011802213c401a8012806300c430b86110c12186c58b40138022185c30886090c36054427b801306a200dc14e80c104e200c458b403784da09ac2258a43116100d600886170c1213c4336403381be173c2f6810d127900c601a879480431064562401180a2004449a88370c360084496803110f6158412885e31b6e21847b481b320ca27843b54031926a00cc3b5402184b200dc43d401180a220dc30480110c36007c0108413082e105434d887b01d6232c0618e088043185c30886090c3600e410483ed00760d2c010869f006100ee10386170c120044135801f0cde03ac4658a83184100e649a82710ed500de01980358daa24ea019c207082e09c2018cc45188e3e12015c5050ad6158a009c90b03422402004d027009614e2001c0031d8a004c246848f092a3b346da8ed3005600bc759800905ca1b1a017c03300573af40018ec5002612546da848f1d9a137476c806f1da6123431181f3105e1cec7598e0b20423a6489682c30e9a1db48fc80548027004c015849f1da500ae0018ec5006236d40158ecd00b64322015c02f01fe00ac0188db4805700d47518cc119860ad41598eb31d7a00ac74c40318062004a01ac2ad054e0aac6da8e99118a3aca017c02f1d6600ce15a82b1006500be0178ea3055a0a9c019c0331b6900be009802f1d320acc6da803189563b4a017cebd00063b143118cc1005e3f6476c8813008e382c01c84bf0f2e1fb433582c106d100be0018ec51982330c00a800b00e601ec7178ecd1d7a44e401782db05a2382c4718031007100be89c8283050e0ddc3008603061a0a6c15f8392805718c416e80cd050a0034005837d06ee0a7c186860b057e0e4c14c401380063b140098db51db600ac7ce802f01fe00e47058aeb05663af457c8e98805f3b6c0018ec5002636d4017802b1f3a15b425b8ee10a1603ca015c0131b6a000c762879f0fe600d4759802b055a0acc32a8ebd1d463a6401b8cc11986227c41682f3062e0b641be8ed90ece19ec32d80fe805700d475987e300063b1401590dc806f207476640358fc61c040018ec5002636d401782b5217611fc76c8e2f09d20194766401380063b1401a8ecd0c7e00dc00987e321b9004e0018ec51da6004c751806d215a395c01b86231db63af40f9845313e605e474c4037806e3a641588eb31d7a26e4769403780263a8c0368041015e3b4a01ac0131d4601b401a8eb31da600dc15880af00823a6201bc0131d461c24769855300da428444f80371d320104581824f0216043c0698675050500de76980131d4601b401a8eb3006e382c01e80ae806f1f3c102403580263a8c7698009913e0bcc329852f1c5e1c243cc85531cae39f40aa805d1d7a052c70580b100063b1401a845719820d9c8398e99023e099c0044013802600ce74c8ebd08a63b6a009c0331d9a0a9c01b87e11ec60a3426e84df1c5e017c00940378c82000c86e8ec48067019c0198eb300063b140a890c100760a9c3cf87a71f761d6c3c8878f058243fa018d1051db1004e7518ed905fe4502001c003094a3b4a001c003228e3b6a001cebd00063acc009802b8c7e00c476640139da6000c7598e571982330c0098ea300ae36d401b802b1d32013c31b9139109a204c45e82871d9a01cc03b8e0b05a2124c7178e7d11c604840e981a8806f3b4c0098ea300ae36d415980371c163b4c26688db1db5015e02184a903e643ca01bc0031d66004c7518ed31cae3b6c7b38db5006e016402b90c31cfa38bc62d8314806f395c01b87231f76018a01bc48d09263b347cd90a10e12422c73e40139db6018474c82a7006e004c6da8ed31cae3304661805900ae1ffc73e40598c4a1f9a01bc0611d323b4c0018eb3006e02246da4037891a0a9c146805909263b3401b804909ba382c03187491ec6024c14940639da609e476d809501fd00de76980031d663304661806301fe00dc16082c91c161f54266814f0c0244cc53a84c50a4a15342454037854e395c01b828d0f221d247b1829309ba024e26f82fe811312344dc4061809e1c0c76d40318c8218f47518ed900f63f62001c00300273b4c7b38eda8007000c71781471b6a395c01580131d3200c407f87e9025e382c17e8ed280ab137c7174031809e1c447694013800638bc72b8037056200c400980ff00aa1f8c7dd87f90f22382c160804909a2050a02acdb505620152009cdb5056200dc0098fbb0fc601560a384930e8d00c60198ea30562010c0188fbb0fc60154766863f0202123440140559982330c24e8c230a3e3b6a018c2b10ff21e440098e0b058203fc268905a800700c400184a71b69000e018848d00063a641588e57006e0154094847f0a66022438087051c1603fc7dd87e50c5e13443c882c10126) (ReplayFast.packedGroup 6 0x84c0bc845708ba09bc101814b0f5a1ec43e087bb052e17248ce90f0852f084c22e845910d20e6c6db414b8426115c22d814a84df043c0de821308ae116c13787ad0297130405f8f0d10f9043e0de821302f2115c22c85af0b7213bc43b90f102ca052c3db87c1021d0a4e109817908ae117422c90f102ca143c3db87c10a8109be22e845b0d72175c3c341798526241c15782c302f209bc4418941052e219c10086b70b860b7435a889c85bb029449585d902290a5e14b87a90f5e13dc41f82bf053b13bc490429789e6245c14e84f7107d09be2e280a50bc217e42bc826f052e080c42f884110ca17642e182cf8d6e045214bc5c50bc217e41378fdf0d7e13dc68a84d7052e08f4122881a852f115c22c8ebf19660a5a137cfdf059e226208ac45d08b204520bcc2af124e0b0c43c826f086a08040bc8eef124a1adc052892308ba116434e82dd1126176408a42dd89e60abc49385e108b2096c79e8c0d1e4905e61578927124a1adc161887904de3f7c052892310ba05e444982cf89c61d2a161c2af014a13cc16189272316160c4cf42c38b9245bc2e490f10a5614b4103845708b217d469b8f2f09aa1472158c5f50b9243c410386bf1fbe135c28e42af8da624da135c23d07a906f60528928831b10bc50b41558d72117422c845b0bae1f12052c213014a0e8c0aa40a5842605540c680a50ae60ac40de817102ea2194428826b0da6104c3db8867214e458442487610ef23f7c7f1832b109e19e44138854837b0ac41098155031a0abc2e08201014a15cc2b5845d08b62174449816f047a0b0c47589270d72176c2168787037a1cbc0cd86e711ee23241a88f268563084c0c682af0b82080405285730ad6117422d82b110ba224c11e82c3124e1ae42ed842d0f0e06f4397819b1a66085447b88eb07fe0b1621789fc858702942b5857310ba063411e821308b227847f185550aa223dc0cd8e748563063415785c1014a15cc22b845d0a1e1edc3df873910c622641098155031a0abc2e0820108ba116c11e868f093629141e987870bb623443c5894082ab063415785c102aa02942b9856b08ae117441a82b110310abe0c68155014a15cc2b5845708ba0abc41a88190b7a0ac60b8850f0f7e1ce4158881f047a1a3c41e42b1814a15ac0aa8835031a15cc40c8171041e084c22b84591b6e154c2aa81bb1e62406c73442af842613f415783a311210abe0c680a50ad613f448c85bd08ae11742b9885b02e2143c3df8739047a1a3c48f418d831a21f40aa8213014a15ac22b845d08b6172478690f1017e059427b883504cf16e4260861f0a1d06360aa818d04ce13dc4194267842605548d08838831b055443b84fd1035055610980a50ae615ac22b84ef055e0ac448c885b053a1ea4346818d04ce3e7c43b815521e10ac61578213014a15cc2b5845708b60ac442e829d0f521ebc15f88791e1a02fc26085bf12490afe22b845b018a170426042b18426115c22e85b905621ef4287816522ba099c0c6888085630abc10980a50ae6115c22d87ab0f660a7426080bf018a3c3442042af89de084c05285730ad613cc22b845b121e216448885b9122a06a40c688750f7a0b0c78642678b7a099a0c6c45708ba0632109c293120d081683785550741029614989070bba006c15f82dd059e0abc2ee84f308ae116c08f82050e961bac07b90c70562029406284c10f6a1c7439c8137042e084c1628864814b047c22b845910ea210404180a4840b0ac417b86b905f221f422b845d08b60804062820485ef227444182f712810be62ed889885ef115c22d80c522b224c216ec2af08b2345476342cf8bba17e42e3891c858b0b14041881b02e220d2162c87502e22442157c5dd00360aba161c7b3017e1302157c293120e0afc157887c857f13dc41c42b18b5e17e2157c251047e218c375889884b73e1c274825a8057177401542a389620994282820d04160a7c0da848722f90a7e01a801f08e214d2112c6ed2266089204ac41d0e6e03547a780e3012902966d78ec1014a3b1a08ac115227d0a7622b84590106125a14dc47508e6002c69d42938dc224da052c04300de0292146c17700c50a1e2e4841d0e6e02c47a742798d62000a138c5951a8d09be2e185bd124906a62e1845708ba06a2136cbb3148909ae2e1826788ae117428641a984a206a4347424f8aee17e2102c789098106f6101845d08b616443a2822c82f3080c22e845b0bb21e143e181788353458c39941a18bb205e43e4874514b61a34101845708ba045435b83d9124a24341ea850f047a05948ae8880831b16ec286417988ba11640ce854282ab05940a5414f8826407a0a5c5130b12145a0a3c4550dca11540a1c6df0db22e7209fc13513a1045e4038c5f1ed5045622d845d0f09043e2c485870a81042e0bb8088820f178c03282368203132c64c40eb86da038634e8eba800f17b425885cf00aa03841f783e7046e001c7a740e1840e1c842d640df81be03844ef8175141503860b7817314c5037e5268a0102e22d52069c65d0cbd033e0f583b10795033609f8c7c802300443e840b18022253a057c011059d0266008809881370044207409580220dfa049c0111361022e008842a8113004438640078022001a03dc011114101b6008889a80cf00444b94065802206f2031c01110d90186008886a80bf))) (q (q (ReplayFast.packedGroup 6 0x11c41734485813610dc24284998136044414c86830991004621a8010890b10548b5445b886e026c681811109a1114e22d82dc8683026c670843685bb1b7c5a2409b81360af621b84d30361026e21b809b207e153c2f281b1082a04441bd82211cde1a6414c8f8d101e0a242648307199e07b41a084988137179421b81b1057a1afc21a8fe30d9a19f4351809b05ba136a170c45308950b7620a820706f608841fe91bd05ba0c3422985fd0d3a112c6e2847505b60b8431c4455978a0b4e3698bc6857b10dc19583eb057a0aec16981b10dd6115434484850c920c9c20a837b1b8a113c18681f10ac9115621b81b105a6115426dc43709a71bac195832784c21b7c53c8b45064e2f12267c6df179d115615d837b1b8a2a3c7ca830d03e205dc2ca8454823305042678118836304440d884d189920984267c5d50dbe286c14e8b4489970c1c0a044c98dbe2bf2081c0711f65014e02981030cca31aa01ac03503f9128657e8a3f19462bc224fc041078a1184144849d8c0a3e3a24dc4fb186206f224bcc670dd602aa246c043007e14d2244c06b00de45f223fc5e518521aac56741299c5a3ac40948db283873e9452a81c288f3179411b81bb00a911c61f584508387329c0e144578156098c22b8dae836306c421b446f8c02440222ec5a708a50a667d191bb22ee0a648e48c3488b7175431488b485570aac6ba4459999a087222bc0811ac511566a3848710190bb6173896705da18c417344538b4a1a541fe40bd803e039c05e42dd85760b72225c5750d0d0dce1af816f06e5050e0a186dd0dc62f7a21bc6e50dbe2e62216c4191ef510ae2398633102d103e282855f00f241821ffc337067e2b52189c3131d490f66272854c87a70f4c24784951b590f4e75f84931b55082e1058a7c877b0ef4714409d813a25944a8816f13490ef60908e04873710747a741a5834a0e6a1d6c5051a8d0e6e1b083bc8733165c05e430d836a0c32073c0d501cd0e4e1f58c8b10190dfe1af828f07310df68bb91c90e310d062ca8f4e861b06b400f4111822209d636f89d48223044412682618dbe2af208cc6d90dbe2b02088c111023209d413088ad04ef275c36a89d484eb0464375811104be09844568263943a1b5450d4261829606c208cc1190dca1b7c4db41198232098c12f8a08829704540a541198222058c08c422f80ea007a08cd18507d246c40d9811300c60a348e141118222098430a811904c6096436c8a5e823304441308615130104463758119022225a208cc6eb04b2097c4f1411184aa2552073c0e3003d029613a82770149032e34881610a1100be5ea89cd061a0e6c1be830d065608bc4e6837f082a338488486b10682046401781310266032c538823f1569032e21884151f16032c15c8ce122121ac42f1874b1b6e087c0888d7d00c2039c1c98df482333e2c065862d22ba00c434e81ed075a04ac09981191b150eb66d98129023238b21a0c30d068227321d4c35f16850e6e57a833b163d0d061a08b3c861b0c345ea4327849a1282186c32706190e4e79c8afa861b0df42778393139a0c345de80c5167a2ad407e823f042d0c361bf837d02aa0c321c9c37d06fe0c341498a7086ff1b845c9434387be2faa0b1c41d0b35039606a859500c601840b140d7a35616b2065c34b019502961a180a4800f17b407285cf000e438c06b893c85b30b4416c83fc86fb1b7c5e9437b82fe038c6e243778bc6110463a422f845e2f521b4c0ab14850d9e0628216845f1b841174345839220940ac9066812b172404a40a5814a17fa1a1c0a50de10c5620e826e845f284c18a822f172504ee041813a845f0ac4277822f064f072c186422f939a29c4128841105620c347ef8679177a10d465181550e5e1ccc7ac87610ee62ad459e842901fa08ac0cc819b16f60c9c5b3816f06e60f6c1178341866a2bd2193cf270c0e0cac63c43178b7633fa10bcf51042d0c565c982b105260c363698bd685ff1bdc51942fda2661bb483342f9883609ba17bc5c3100d0b7625a8caa859f1a7476842c38cc622aa158c2a305610afe0b28fa68563057c4e642af882e457a151c6df17a90a7607e842901020cd409d4297a3760a6403b90ee852745742e482070d7e17847ef89e1133e135c15891ad0b5909be2e48e8f1e9e0114083c439020e02cc83a4267991246a4059806081af035c030400985063d7c004423b81121632119c63308e5004633e8010842715bc2e582a2837b17a401b823a8353401428a41a18bd214142e68207046a3d7449e803707de42f2003c113000d05e620e9178814b029449b414b9912015208ac507037605f48754109846604160848105003d0066219801921e1029636f80a5125d043e14782a0814b0454087821302f2029444185c91e1a43c405f8165053a115c22e845b04cd029610981790a160294279814b0342462c2c141a1822a21f20a5c115133e21f208ac1bd021e052c08a85d902f216f410082cf128104562ec81790b7a0804109850b08ae117422c8541022a1f0c35b868d034221942878eef02ea23c20a5c899021e084c0bc84330352052c27783a3237a248441f88f5018a0afc8518d108353084c0aac4ff0e95052e109817910ce25041d181a9107d043e08781bd02f216f41008154821f13bc08781bd0bae052c43b85c90525052e08781bd0bae) (ReplayFast.packedGroup 6 0x6f21e8c3d10dd108c68c886f5046111c63be8c5288972764033430d84123e1c22083a101ea252c225410987820c3205ec0dd020a04240d780bc87e3068c8c88f99021d0f6e2048c10875734445d98618861b0d844f742bf88763f348a1830d0da1085e10b8a1505760eac50d82bf052605544f48954875713dc50a43478b8a14da1a0c36107210c6e2fc84d90a9508ae23d82ee842f285450882bb042e08ac50d42ed8d3a3b52115c2bf13f6199c14989e31ad60d1a10bca111436085c14982be842f286c18d8955082a278c062822b13d610cc3a580f708a20cac10b422b8636255450d89e319461cbc3bc87611eb21be420886b7057e278c10089551fbe45fc33c89ff085203f446c822b14263f8c50182ed07b6314c4fb431b8f160b0e50d82bf8da62872149c9e10bc23f7c35f82070b920a4c00d84d707550aee50d86e114110ac650e8a090dae286a0efc19d0281052e087916d0541006600c834082830c6c40340978b121bf2036c16f02e22d7200cc019086d019639787c11041006604b813900ca006412f82bf00da208c13a4019803205a4036c4170866082407a83a11f0e22b432480b9058500666ad8433041217c441182b10ba600642f780f5074241bc4568c8b0c920ec415d828b1f9e052c03640198b6609dc0a085f301021f6c395801880cb019412a846080cb025c09c806503be174c2d9837308c21b9c39887d90be5077e1d1802e80cb17c409c809710460ac42e985b30be61f6c39587d90e6217c409c809710460ac420a816901ea0e8432484330412019413a82c309420fc415c81df0d4e31b4229804f077e0edc0028a42857f0e8c13b409782d2025c21b839704c204e4151819d0baa072c16e8429130a1c4c15f84ce86171cfc3be810e812f05a42f8830b057a025c09c82a306e609840e582dd08520f5439e87310dce118636f8a78812f17c4230878b012d118609c84610545019639886df00c911b60e582dc88c309840ce85b3121210a48bf82dc863705bc18d4457866e2752012c41d01ba009215dc2bb0042262a229c415009e0a061df9106834b105402783bf21e900968378f870516009410e406596de204453c404f8d7e106445f82bb08760d841048ac7050209fc0278065128e069417d444b8c920b0a0efc19f089100660ef81dd02ca066400c44498102077209cc13907d7072c0b443dd8db22ca21ccca930cce2af2064c957019225c2157c34f055d0a261df82888273116c09c839904be09d21ccc4370746116c09c839784920982150c42505410c2e12482550dbe28b2150c28f184904e616e8341086e0a840b4827500fe0dcc09c82610616343c03f86730662031c078916506ae3832185c13904c20cc421a85e7119a1942176c2ed06150a8621b82a1070f0e8c13043738dbe2c9a150c1691fc6116c2ea86df17063f840cd873f0efa0a841478afc864f031c510430d8c9a2fca176c39707b9026e20e809a817b203405e429d848a0a7211dc00f04750a360bf828c82db2b0c0b642e995fe3ae2008c01123490b862048372829f10bc0a742bd886e313a14cc07f005d033603480cc85130d2c6954053823e014a111c5e515d9084e0e7846c836316dc2d04115847a189a01bc5e9022a06c406c80d1020a00dc11a41b18bd204540d88109006e04140b341b18836061c10e416d966e0cc458a41679eba0fac1cc893c81d33e8c0748d46822346ec088414b882a10d46708815089d01fe03f82748233064472a411189f632e424d40e99f46281a051cfbd0d420ba203fc43722fe01fa04dc6a901d20bb203fc09b09da026c21b807f092e028c20a811109920b7419a8119221246ec341407f813613b421b814b01561bac03f811109920b7413083351afd052e051809b086e105426482dd066a0464375910904c20a6407e8166823312c42f285f108c22fec5fc83870b0a373a051c0a309da026a051c4370656044405186eb023205048e3826105ba02146bf4119886e026c05181110bca1afc10986eb04c23d542d88452814704440518119013602ac0518461041204440a58bf102d905a636c86df17bd052e2f885850222115a051c0ab0bca10dc20a8111086a3f8c367801106fa113c1e58281060e132204dc1690296120c21b80a3015a1054228842f186e026c8da811102821a0c24f8e9282d310dc051841508a210cc04d91b5022204620a5c5f10a01028e21b8415022206c40a5849700d2028c37585751fce047410682e11d71028e21b81b1029601a405185b50222026c24b8169239e46ec8d2814109563a841538e96829706c421b814b0dd6349c2da809b234a0cac20a8111028239bc8dd830719b2000416883c508920a241938605040e336a0a5c32b02960c9c0d884370136469420a81110866473c23c844f23760f2c13f84ca829706c421b809b234a044408c8d5b239e052c1e541b1813617c454384b50b46088c0d88501013e0c342254223857a10dc0d8809b0be22a1c2cb91a5082a0444737822305320b6c26544618dbe2ed40418a1a85c30f0c1e2844903ce0b8204dc4e30135116e36f8a1a86831b7c5e2409b886e105404d845b22120d0422d809b086e153c7c6849909ba1184056445b813610dc20a916b08b6121451280ab0956137404d8437015a0f2c23880410502445c0088c510ac911c604d8437082a)) (q (ReplayFast.packedGroup 6 0x85600c83770061080600a8018806300240af89d480330064370803083631b4c5c841af80122cfa0d4c0090da6274a0c1c5bb097612f40d4831682d316ec3468805146a145425c8316806300c40a1801902d20a4c3698b4682d32cdc018c143003200c40b482930da62afa0b4caa5006305a40a18031052618b400c81830da62f420c1c0fd082e08c4737815a8063006401880d78da62e6a018c16901fa050c00c80311f5e060c45c835909de19cc5fa8e35162a199c5c5403182d203f40a1801906da00c445c83590d3a38dc2e484ef148e138c1a1403181fa2e3c2e4841d1e9e059401880170bc21afc2ec82030a7e081c28185bb04620dbc50284af01ae17ea0b4c143003226d40b3c29302c71b4c4eb40998c5a37140fc81f501aa02620abc009139d04e619b842102ad00665a28abd13aa04e420084570032055e125844711b1050e0048988827700240af4139968a2af44ea8b990c5a105c07e8e6f179e08c45c1411580120b32086c0090c5a0a4c55c8b41179603ee5bf80f981fa08c2052c4e317d5013e1ef82368033108c15f4009886e05a40048261014a104c00c804e8013002421a80a504ea09348de813a809f286402740e58f1a1122052c10d003300640b440a1869a000a00ac0a502ee0a34050801501cd02960b1805707d2107410e80e51e9d02862f6817f02ee0a3402a816680ff266458840198be20af41b68019115a01fc004827504b2118203fc1cb06da00644568461001209d41d080f50c9219e42f78209086a1afc16e81150d4e1f7c052837300fe105414c86b301421a4c81e83fd19c2132410f82d1060d0296212835f081208048e280c3056e0cc4397873519ae1d843af858f0d761af411d8303059603dc07c80fb04d20a4417d80a50332055a08ac36d003222b4230800917da3f8c22d802f0ba618d204dc3c3151d006613081150272116c00482750032175431a846109920a7416e8f8b0696026a09cc00904ea09841268115053217540e582dd116a04e42308a8f07860dfa09ccf590fae00240d88274822b09841b9846d001209d445a80fd08521d043b28c630475019621985268013002421b8065021a04e41a7825f0271002600484c9022a1a9c21b8143015900261b68009079604560b48fe30229002621b83c306da05a426486a7086a0d7c0a18ce11f420dcc2308273022a1bac1308243065e133c2b780091d2d045636f811482870d7c21b816906a20d3c1b9880b05ba101c130820307a604548da8679056a0a8208acbd500cb05a40e5843700ca06bc0a1845b08c20b7408685b7022a0e1a050c45b0d4e118412a85b704c501960b48437086a46f4086843706160b741cb83a304c210a416c837309920f0c21a91bd04e6019477b8e9480cb0b6473783730992050c23083e1078646f42e983b70332019411684cf0e7a1cc410a81650142472c1418cce861710dc1cb83a305ba10d48de837f15362d2c56d81a3061622ca1bfc4c904c20dfc3534397886e0e5c121838687a709cc15b86b7084a0d7c38f439782861182032c06517c50dfe214848284c7067c0a041438286468421b414384c605a40a18437082e18b473782dd1016133c35384c907e209821b7c6b70f950ab6214837e8287072c1578142853f0ab414f436b95de3942197c40906dd08ae899822a817b16ec7bf4025817a0092193c5bd19890c962eb8f7c8623105c8d942d9882a0cba00cc1cf003106be1b681ae82730db409c42c5883a1162142c4a506490a0e3838283050a444c00483d3001618047d442bf88422a5a156c20d0b9616b4259829e813302642bf42a386be0f6a13dc327144e2a4202dc05b0f3a207213bcefd055a374a131c01908b504ee1b683eb0275017621f805d0622198a12fc431216d026e15c809a84930cf45664215881a16dc10a41af809e04ec1cb845a8277116c21b8413058a04e416e804f086e05a400c853f04c2067409d85cb086a1afc00c81c7190617ac25891a50d0219f422586cc827710a44c284ce82730a8c09c8437237a10d40b44139835e04ec2788138827710dc09d82dc84770cc4826413b849208ec03f813908521754131827701fa0f7419884ed0276471a11dc23b049309241268954847701fc21485d504ea0dcc8da8b8d01fa0adc1988716835f013c13041ab94fe315a0d2cf730b32060410383c5082610bc1b0845f05b2441a0bcc60d17b9054e06280c31615013e027810d8dbe2dba027c169009e11048de843680b33da4238404f82d2202c0b48437021a116c13a825f088217bc645906f00fe0b0435f82090be2006425b8059096206ac1df804f08a606940dc82bf1faa00140bc901b04f633646d78e9702a63b020d5c25f003241bc2f784410d7e17c4414836b0b9616046d78081099105e62918da2821b05a421b8441082602261ab845080c704342f683b513ca0f7c0d581af011208ec0b38062817b05e43b7816302ee165c05e44719b7a0c36463830c856b11c43b140358ade00d214fc5cb053d0aae15a82aa892f1f4c15e44859016051a241c35f051e22cc0d186ca85670acc6df82ad1dc90736007800b03990ace15382b31b9511ee77682a71e050ce66f582ad1e1108ae64c822a865f0d4488441db86720cbc569409782de076c04b8140814302842bd81fc812f025c39343db8c3246541ed41bd896a) (ReplayFast.packedGroup 6 0x43c0c0805d12aa00444be808b12d205bc20885c302ae36dc3a580710332178c08b89af05c21b4c3b887750ee6275c3bc86f910123f744f082f704321b1432480bf1ed610944d0831922fe267453f82c70b8e17e42aa81e50ea2246a08bc10f030201744aa801112fa022c4b4816f0866055c6db86d313ae27841d8844f082a2674387824e821f00444be829102c50176008897d086601748de818080bb055c008897d22d226bc37589cd011625a415186b5139500460ab805d022e043c4aa815700ba00441018167139a17644ea81830b8e17144e389cb02ea140c8aa8169133a1dec20a917f1cde263c4d089af0e2a0ab20c1c5c302ce27342ec810f12aa055c00882030da6275c2f085f90af2272c0ba850307560dbc0c1824f89de271a0b3c10f12aa055c2ee85730bf200441b681570b8a017408789550d3a27544e585c7138e45544ce84150ae645fc737898f185626844d7828f1e15045e4b48293049d043e4ea8139022e27340ce85d90022055c08789d7052625a411e8096822f27540ab828d136a045c0b38968822f0a744d7819b084e2754008823d0b86045a14ec9d51fc6058a0c9c5050a0e064a14cc18d0301093e4eb810f8da62752008c9d50022058a02ec28d136900460c0828d136a055c7778955052625a411e829112fa055c4ea829312d210444f08eef12aa17847ee8413214e06344d7898f033600446e1873d0e7e272c398877d218e093c64d810f038e27644178165134209a402e429182ae17847ee8679082636dc3a58a190332429c0c680f713420cac4d787b9131d0a3637089d4802322cc4e6815705263bbc4ea896912aa10440cd8dc3139600442e285050ad61a5c29b8165148105fe27b810b87461212082cdcf09263c5a057c0af0bc61724085817f020a24f2141d0b717c1093e2e2824e824f2c9c3698b2880a308241878c6100a104860938db11c0e0484715427587322aba139ca4922ca299a134cfed18d22fbc0e98c8283ff13b427781fe84cf0fd40008388811710cc1da82670116055a133c08b0275065e7aa819684c713542d641db86a20af2004c00903b5085e004821683ff00240ff4261801227b209ac0090269097e0048c1e84b30024583425580122f62126c00917a5090e0048ab6847700245ca423180122852116c0091641088600489f4843f0024565421d80122bda10ac009177d08060048a72836300245e441a980122f6a0d2c009137d06060048b6909e62d5c32b8ada82bf08dc4f3413f854e3c0209cc6e1136904360e5801882131b8453c40fb94aa30ba07cc4ef0dd9008e36086c30045035e06b8a31018e28e206bc0c3018a2b2204dc06f091502662e4888e80b7002424b4027800e00bc8d8802723090166266913280af00244a4403180122c4c3a189b28043050c00ac5c9000e45cc01740078286001c00a84170862457422781f12325006600c86e101ad005601086d30dc200545cd4021802a00665ef86db173100560e58007800e00548d3802100320a4c59786d31659008600a91a7000e0064149802100ae0a4c316808b234e46fc369803080af1b4c4d54021800e005400c8021237e18b404591a7153a2d3407c8b6280632a7c5b280f9169d008600a91a7000e26a200cc0190dc2005400391a716a5006600a91a7000e2dba00ac1af000e00540188019004210cc8de800907ad00860a38019802a41bc7c38441003222b47c4826706ad006600a84410bde3e1c837853f0032106c13380588033002401880071205005600480070042005400c815f035100560048015157203ec4e84021a37e051c00cc009000e026400c80210c5a10d48de8b60804300240108015801200543168bca802b002400a805713a2002409a824b1571015e00489a716922a6402d83d10271006604d80090032026400380218042106c02b8109026a092c1108ab0821300240c589c880af002456840218012240a00cc099000e042400480190c5a06945b04019804206c402b80188133001c04c8181021a1b847778200821b00240038099027e080408689d0830300244d38b4901f22a6209fc0090429026604c800702121b8404d8009162626cc5a88331056e2252084c007021200245b540998012001c29f813f043e1b84100843506f608b40c083c51f1208748d4895d058a0b6c06a836310fe02640358a43131a2a2c07c87f6845b00245a48a9907e22b6210fc0090a1610ec10f86e101362d4210fc41d03020d841e0838d0d160ee46378bf322850086004841d040e00845a8413f8012001c09f8b6b13a20694086413f8012001c09f8201042b085410e8ab90496274210ec009026a25ec1ce89ac842b00245a48a9900b60e72100c009154626cc07c8b70827f00240038015036204fc004815f134d06c620e820700b600860c091a900420f0416b910680b7002418289a680af002409f401980122da200ac009172d001e10a86e1003208540a18007002a022c35a81b0802b00640a191690a7e001c35882010029011e3d18237004f0f7c523401586da142c34e808b002a22e478f401581160d62003c08b22d20db40e78f8708821f7c00a83591172001c279805704b6009c0bf906720b6011c024821d0d3a016a10ec579079207f202dcdd31dfa3c641528f150c8e124402d4215842a087436d8bde843b0064018808b1731)))) (q (q (q (ReplayFast.packedGroup 6 0x54c4e08f0d22ba01141608a75176a19cc3338aeb014e36c40408a0d234e18b4176415389ee004a0a5c3c71b51051e1ad809506b904e661c8b74823713bc10b4115a18e2eaa06fc16522ba037a089c95f018e293a064c153132d02e613d80c912f101f603e827c80a3014418788bf0515019678d8cd280b72ec40104057848e094c4ab403782760692018c4130501009602b803080270af408a805b0462044c0c0811b00220194009823b04a6091c1008243040e106c01b81390d7e17bc8378f8708820094645828b131621bc05c80f48273051c009c0650302046c008805b0462004c0b4406583020af408d801100ca104c12a805b02261d748b0821d035e0a3c09c8435216e312c08b8e71045a052c0b381c6829746d433c814a80cb016c11881130eba06640cd819f04860194126411b80b606c409a405b857a016c777811a836702ec28e41b18462094412e8a290402060e045823a802708f400991a1040105a61d18242823704e412a411384be08ec14c836d00b5041621c88bf046e06e41c940eb83aa364a061c6050e49027610b84ef046102262e384b108c501fe00d8acd0cce2bf203ec2c1020a266c0618a6080ab015422084330031015602a847900aa17a40de84ea80db031c03f80c314ad0156085809d01ea13cc1da811b02d213bc02a81b3042e022c20984150322037c33980f100da0224082807c811303ac6fd406d81e229fc4cd8dfc80ab473c00589dd00da3ed4104810b013a0f9c2f4823720ea13640c180f509e60ed408d816909de085c0d9808b082610540c880551f7a010c4a680890426364202ac69d00a901b6104810b013a0f9c2f4823720ea13640c180f5076a046c0b481b1042a13cc277860108e6085c2e48019082610540c8805501be395407581da80ab03c40c882170226379402a80c700da080a0d8c209021602741f385e9046e41d426c818301ea473c08d81b10b2a2cc42af41b1821602741f38218823702741f3810b0412044426c907480e306040b78070822706c47324105818e266a04ec0f500950226041809d0926399202ac09d1cd9012e08584f309ee149c0dd81c101120fe40b484ef041202ac02583cd07961d2c04589dd052e015426c8183020a09fc1278cf1085604462e2826481d709440754105929603c41ab86130c06182c357884b08e61a6467889530d0609dc15581311335012e08584f309ee05a4055852701120fe427782090096277483a8357022613640e9844d0236060c45c81048097042c29381bf037602241fc84ef057220340e08111021613cc27b81690156085c104907509b2060c174804d009633c41b48952823711343f8831281d325ac369896c8113042c27785e9011216a4275810b09e6046c27b85990d7e05a410b85e9046e006486385f908a2113c2aa856706ae1afc115867103b6254c0408c188113042c27784f301ea06cc044810b20ea17a411b83b513ba082426c8183042a17a411b91cf04120ff42ca85c50abe03a41158451089e0ecc2b3881519e2093e4a6895281130ed40d989dd0111086683a85e9046e085608585e904120c6a101ca690da629aa0edc9c30da627120e9c5c9050e292a0d9c0f5003106c62478e60835339a40eb8de8830717dc2a54175a19617e2063c0c5018e2922085c13b021600420b4c1750ae605a20bac169236206cc26f8d470b2a45ca0b4cbfd0285059e18683a082c71afc00c414188320d0208bc4f703b503ce73c8db103a6394a072c39106c20f3202ecaef06d636bc0e98e768027089c0e7823d048e0914008805d022e0804126823b04aa062c157818d035e20ac10e828f0336050436981a9086a179c5e180e502c630ec0a880f3070609840094117848a045a0b1c43517861b3474085551e15050605683510ce6098474340eb94f21b4c53d40e5843a06bc1be828f01ca03746e2817d070a0e047408c7305650396130822d0ce60cb477d405d848a004411e80eb00ba0392075c18b09ee0802072c4f7036101761228011048e017427b823a80bb0914008823d082606348b0882b09ee08741f881ae80372f1416981631716006c10b82150526299c07280eb0302017412883a3002103ae0b18b8b042a03943a580f71b6e06642f08fdd0cf210d420990b7031a2864578832b16ee1ee459d405d82c62e2c10a829314ce2f1400d821705ee1ccc3b9805d05c22dda02ec163171608540728db703320a4c533801b042e3f8c02e8bbc81cb085408b8167155e03ac07e801b042e08540b18b8b0526299c11e85e11fba19e4072854516ed03ae19a8af081cb08540b18b8b0526299c214801b042e08f47f18bbd04d606740728af080372f1400d86e11715006e00d81410301006e0b1821502d217742b980eb0036299a075c215171605a43758aaf030608540b4836d01d62ddc1d490c7177505a610a8b8b178a05a4533829305a505a610a8b8b178a1b4c5e385e1224e05a45bb8e6f082a2c745de81750c321efc37d837515e105a65de8203155e022c53382a302d22eea101c215178228f43c087c723222eec3168a67030708fc08b41698d6a0852075c21502c62e2c1e1818101d615e475c416783962cea0b1c6e117890506777845482731b4c0d4411789ee0042087c4430031025e3708abc80e306040b98a6c802300444ea405d812e161c0a040118272) (ReplayFast.packedGroup 6 0x6f6277813a830b00f46004179827605d408f8179007a029c2778a5482f738ec0cf8e3e82f3019c1fd416ba1421374191402b82ce00ac0ed8151842604be279813a8253053405640a19c26067c70a404b98de3ca2015c003005604ec19581df19c21274025877700ce3b42025cce1218e1ac2015c32b015a0cac2188f8900ce0b3c025841505720cac09d84311f12338413c845d029a059c033811f00560ae40fb90fb06022f3410a82e680970534195813b08623e24033804b03ee02842e2918f02521f740bc816b04f21774425815109be13740298222825317140de8346814305340b3832b08623e2434e813b023e36cc0978e0909de03c2025c14d02ce0cac2188f89023e00ac34e8db3025204bc5b68e088057078c0a6832b027610c47c480670b8a05ec0c2918f04f21774015849d0ba2411c65e804b0251019e033857d0275019e0098203065602b408f8573000e0864101832b078602847ef89e1214e178432489d9118e0f942fb84d700cd001e003802e8433076c109c1ad02ee08fc51f41b18362084a10ac049099a40c2109cdab033e36b2101c17701b508060cf8f3683b7076c0f6c9dd03cd012e2e2850522fa012c2d641e7823e0ffc07041db93ba076c0efc1df16120cec56a41df86620cd456641db88660cac62441d383a60cfc19d8b1483a7092457141b1834600dc75f4139836204e412b8a2a81d308f407441c1810a020c11041b98c96350a0d7c613129503d620a8e6e819741bc07a83a11f0e032c273414d802613cc046c1f303ce004c092814d035e05dc04641af9fbe463c26e85950529053600984ef0299069e0bb8af4829b004c27b81f3002604941e281ed03ce45bc2e2869d034e45bc2e2869d0b2a06e48ae80fb1b6e319c0a681bf1c8600440d78123033e384a0d3c1cb069a3d220a6c69d20963d2205cc0f1017104960d28125002607cc2ef84ef222a023a092c125034a053400981f3037e01bc82590d50a920062092c14d0026079c0f991730b2a0a5400c84f7034e137c0e58e051c52045c00881251d5506fe763819f1d8105360a681a589e6004a0a6c14d02a606940ddc1bb02ee06fc4ac824b146d06fe11f8241130d06ee0bb81bb12dd06f62ce85f883772a1412b8a1e8373010c23a85c5073d06c61258138835f38540918e3e835b05dc546414d802600540f6814d20cd038657180e1002106960f3906f003100de24a8036810b021401b41a3892600da0cfc48f006d05de32b803682a315bc0a84025823e0092057c177015d05d608f801482cf047c01040cb8ab6032a0aac3e704cd019e01180668013002412c8333043d045e1aa811706b50546282840f20c206b414f413994ba08fc5524135826a055a089c2b9082a10c41fe4083810600da05cc673017209d470340c98192044a070c33f01c104564c386db1325015e4f3805712ea08f44b040e1866a2cda06fc1fd05d2085a05ece5f1d76075c6ed40bb85163fca043c087006d01f6678803680e711a401b404b817608ba01bc167239a012c1bc83a300960de401b8155176d00de01b8a650096038412891748097004c2778bb5009601cc01b8a650022328c5d0407387460544025803714ca01cc17b88070b8207fc5d1407396ae004c27b807d002601cc08d803714ca012c5da80130d1e26f465184ef173d01f60c6807d02d209e203ec01309ee27847ef864916ea01f403990c70ea200bc0e381a31cf501f600984f70026012c01b8a65155610444bb831d09de2a9a025c04b15521cbc7ac8151017a01f400981cb16721dfc08a407d80fa2eda05ec04b02a2037c399872b017a2d640c6817516e902f609c804b15522e9401b8a650822054439987bb002605c41b880bd16ea13dc7f1802e82eb00dc5328aab174e066c4a141398096054406f803714ca01f45568bb916b62ea4208818d06e22dd203ec04b02a2037c3978f590da62d64555818d0271012e00980df02aa012c03e90c7176e09e40c686d316b101f60098db700e6160c2aa80028097004c27b872f01be05546db81990bc61f042fc85c500962edc13c802f064a06345aa404b8026178c3a5804b09be05d2025c013239e13bc27b8db7086642c403e841522fe3144025407d806e01f40788e0481bf037c399872b033e037c399872b002601cc01b8a650b8628345d58ce903be06646db8aa8833f004c039803714ca283c5d68ce9033206746db8aaa81bf004c1b68073006e05a406f81910d3a39520b4d0c70025054600980e1823601ce0098073218e15cc375837901c205441e28eef1d762cc4001415180e61bac1bc80130ae6431c16740e1885e0f0c73781b7069202b41f081fb076e05446b24073a306004c0b4916906f20f0c039836d1ee203820b4c07300262dd40cf8f71006e05a4532419f80e62dd4009803714ca09e41bc86b502d32eac1518ba480e705a41bc807316ad05a621991bd16ad01ce0c68eef04f100de5da8167006e0a4c3698bb6806f059c03991a1006d01ce8b8807306f2022c5c3407380e6059e8b88b8680e7054c0458013082e172455489c102ce01cc1608a471542457c59c4073963201cc8bf8b3880e7022c55481531382004c07e82f302ce3c3457583351c4a40dc03480730d05059e0a989c101162aa40098293176e3c3405f832b02ce2c641a58b3901fa0bfa0b3c0131742)) (q (ReplayFast.packedGroup 6 0x4a09dc293002504e64cf8012825f0ebc009411fa2ba004a08dd1a7002504568b780128217419c0094107a0ca004a079d051002503be2ee801281cf17d400940e38ad6004a070c579002503762bb801281b315cc00940d58ae2004a068c5df002503362e28012816f15f400940b58bc2004a058c5e3002502be2fc8012813317dc00940938b8e004a03ececf03ae37aa03bc0130b32167c03085f880c709cc1288a7e80c3054c008807d00c6018403b83ef02c6054c227907317e2024c35f82c304a202560bb8a3e8127058c009807d0d820fbc227839503e6306203ec01300c21b0403e857902c60e5434e8d7080fb1afc161806300c201dc04180870d7e054c69f4077802615f4255857709f21a7410b819100ee31fc0eb8cbe80ef1a7460a40618026018c36080610afa15c4255857709f2085c0b1818d20ca306400181d703aa32040798c9e80c3018403b83ef0d7e058c22791bd070a054c16181771a7e020c60a406187ea00041c8879300ee018c1f786bf02c646f40a982c30022004c0b1808317e2018410984df0e9501de1f7807d215a01dc0aa407d80c600041fa801700fa05541c581ef0a5a33b203ec3ef00ef07cc417845102c5018e1f7815302c6114400a801080c3301c0cf8c0280bf156485f405b895a01f2022d1930025007e2098390802b0cac00a811f02763c348ae80bf02ca059c08d8009005e0154122819d03b21cb438d813c801304bc09d81670526022c02d804f023e02ac08d915d1e1a01142e48015040e09145f88d99033600247aa80d5003e168c26a8d47229602ca00fc5dd0416044400f9133090e02ca004c11f015600545f8915d1e1a01142e4820700be03bc05b800902b5017e055805f17e213142a68dae80bf1334059405b823e04bc09d915d0e523c340b3811b002a105c04581ad048a2fc46d785c9040e15ac2a9854b0166131c1124055811604ec149804f957e1b4c55e402b83c200aa00ac013023e013c00a811a809f13cc04140098bba3c348ae80450b92081c2d680090325011e00990c70272004c2b98153036e011c0fd8349002a0652023c0130ae606dc1e1847f003100ce0e98010804f138c26f8054804b066c0ee401d80ae085a004c20708263c9c2178361029e0b7c05a8a4a800b0014019814309de0016002800900b6178c2e48027015e419c7a780d901a201840274009800a04ec0318156800b042c27b80090132061c0be82f908363a3c071801d008e024c073805f012a001404580b100ee3a940128e271d3a0bd44c182a91b51024e023801d01c6002404c818708363a3c04580dd1d49011e00e80e3001202640c382f908363a3c2e4808b040e033406e8047148e03bc4128f0f20ea02dc1f7854a803b002417c81e4801300740458009023e07b404980e1078e3a94071c08b028d038610b8009003a024c08f8005011607b418a80e0812704ec004c1530012024c00e808b020e038c1e7808b1a6a3a92083c157000a17240048093003a022c08383c7022a29d40239033068a08e40d090391e9d04560ab811520a60b6c75240098012004206ec8b9206627c2004c09301ba13dc4ee80090305024e045817f02161cdc049815902161cdc0bf801d01160d740d5415982161cdc0bf8005003a085c04581ed01c30d743398da71d5a020403f401d82fe0334045801d0127277445c401d819a042c023801d01261724523821b000a085c04583cf019a022c89a80e0803b033408580470b92178c045823913e224f41378f4f14960d4c53a801d078e072467d856b1e1d011e2e485e3008d02a6054810a8127042c2e485e30bf2419c0ac8093031224f2049ce8f07ce0f7c2f185c9127a419c1048093036620020c4c5c90bc617e40c484f309c6137c02a8582800b079c035800518fa419a0f3c5e30f4608dc03483df190d03866e681d71cb103360098bb1083a09bc0f3808b1eaa016c10b80e10e6e035407185c91e9e024c22085e3019a025408b83cd1b9a021c78785710d623c420f3c05b1eaa085c08a825d01162b8a08ac73701aa038c20e85c91e9e024c2208bb101160452070cbb10116025422280e083cb022c1e640cd819a001411a41c594aa32dc0e241e384e608fc13a41df8ab2350a0edc1e90d0a44ba01cc4d5229200e20e0c1c1179d04260848a5c83831b845c740e581ca0f3a0dec1771509065e79d81a31bd506166f480371e6105e66f58175806e3cca079ca7703c903ae07980eb03ae07446cf40eb81d639320b8c17102e6288a0b5ca6f02de057e5b1817114a1052e6f081d71d8504e60c68fe3003104d62e4801282673adc0cf8eb48263020c0ee412b833e375a076c5ed1051037e2e3846a816702ac0d8402b8a7a2b82012c12f00560f3401240a380e636aa012c1330056009410b8083027236a40958131048a36140e981e70146178c0598217010636a4128825d023e10f404a815f01da085452b828b0162375406f80730ad62962099c025023e1402012c1390056047c27781c1004a065c09a814a826304cc0988d768273047c01580aa81472a9419f8a8c805704ec015817503b604e4033813b005605e4051832b03ce06fc26f816a81470cac277818503a6079c31782b901460f7c23790cf0641061619584ef1f7a0bac0e9417983b600ac0bc811f027605d40de813909be40c402481850361) (ReplayFast.packedGroup 6 0x6940688087015e002406684dd234a011c0fd804b1a85011e00483c5069a011a043c00903fe016c08a80cd046611cc07c81fd078627647a4403581863ca2004c1530042021c0d280090dd603640a98035002611f401581be806b07fc253808e8013017c375803500120f1406c81690d3a054476840478d3a3d2201ac1ff01b200d4043811b02a61bac0d2838f005605f201ac0d903f607f40ff80350d3a0694376815900b500d606c81fb036a01d407780cd0a0a011c01a408781c2024203cc5c1061101de0a9802e80eb0f9c03b40739d4e067c7544071824605ea02cc15b02a60eb4394805a80ab0824065404988221962016c3bb0099007e0ff88da803b057c1b6817302d5003e76581a31b65002e2c1800580be038406e81530156001400f808317de002c00786bf01c606c412d802d0039007e070809c800b038404e80dd048a097400f8049000a06f2024c25d04a201e200fc00f01c204ec21a89e9014a3d4a007c0e1003e017c039809d048a015400f805f01c202741288245001e03740bb8a1e801f017c07080e3013a037404181530156082400780dd01c2038c04e80830016054c0558061005a01c4024805880e7017c00f80dd00e6094412e807500f305dc51b4075803e017c039825d048a0014552407381c20ac202fc1530021003e05889db046e10e41e6800e80b304ac6ea404987621ac2011c96d047a25fa00fc0030016038406e81530156038c06686b1018606c4858864f0046429424586ad00ea41f4348853b01a2002c06e80e102a602ac0d880e3019a07fc01c821700b2320a00ec0591b31003e3588ddc801b03341039085073616b40248b888017038404e852901ba054c05580e700c2002c18f81491825002e07181530a520074295811f01c2027428c80dd015603347de807300f2021c00583bf003e0fcc1b28111020e042a005c0dd02a6038400e80e30a5214ac039806101ce146406680bd001e1c44317846f0ce60034005866d22fe047424580d2801f02f40558fbd00f2017c04e811f010e003c0318415011102f61048f5309b20582044c0ab001e018c044826902c2135c367804f048a03a2044cfbd07621a140e2847705de18041fb81df0215021e22784150ce6018c0074079813a10bc2198c930796071c240407381ba054c0708529013a02ac6d980871ac5017e04e80ab07960a0c2278481082a342c0e3401d8a56146429480e101ba054c06680e700c201cc10b8fbd00f20f3c1e680e50316324c1b0814107ca017c0b083e501563ddc01984d91b4e2c9400e407380c2039c29480e101ba054c055831f00e6304a03cc15301ba038405585290a5602f410b407381b6021c04e405f810e020c4c386e1132101660d3819d035900a603783d921a9003e01480c102a601cc0cb818501ce026403c81ff042e0364070805908e611d4302800f0a12058426c812100210136030809901ce452c026852b099a130c14281610c0a017c0ae80d90a1101e6044809901ce03040e781d700f2452c29584cd0986017c0b0408983463b2203cc1a31ccd01ce014819703fe00a40c288db1be1019e04e80670021017e026815d1002063a014c02908ce05e401b80c1181e00b46cf8db101ce07fc26a84df21c6362400d822900e62acc28e80e101d6085a016c09900f2052c08881cf027d00a60148de11bd600b42a9805f229603ac0b3405f805a151c60780c1011100b60ff829b0a5237c2014c0c100be00b401481ff0536033428c811181a213540b040298052154c0ff914b01d500b602f80290182353c0ba84d503fe0444376802c82eb353c06080d109aa07fc14d8521005b01f4735402982ea054c0c3870906723c2426f81ff09ba390410b8fbd1e86001c77a87a50eaa1d647dd802d0e0a1e4401482c101e2385a0c3c1751a9e03040778187019a1414131418783fe08cc7a2417583fe059e10b80e101b20a6a02fc0c102ea017c0a5809d02a600847458ec302a6137c26e90e31c7a06ec11491a5009d052e04c80e720aa13540ff8161042e0384232405f813234c406081cf02ce052c02f8e62830b06146f081a31e59061601b819f1bcd059e7458ec303aa37820b2c4a9011d042e0c180708203080479f40ff82a641ca038c16500e206140cf81a31bc501c600180710a5214ac0d481a31be901c60a98071029237a2038c10101fe3c6c02c80030346306460b8d7d1b820b240c3804d1b2e042c0e882111b4229240b3842b00e1059e02680e70132130c2d6854b00e2059c1f1842c830f07fc23a4183839e05fe0a980aa82fb36bc01b8ec082cf169c2d2851b0a6105862d680af00c30f9c030413f82c204fa0b2cdef03463cfa035c06b1e4505260418010827f137c2ac8f6e80bf01e426f805e80af015c0a4409181a20334057406b833e3c82023c20d05e1010653f823f04e500fe0f18a7e807b258c00c402b84260042009c01301b203bc035806f1a8e165405740138122004c0a680d90056027c01e8041007e011c72e8eeb02163c8c8508f211d72384409f8211147601cc0ff8a388057054c0d280a6802703bc06c8153019a1414244848d002600ac053409181b2054c048814d1e45056e282801282b31574794404b8c9e012a009d0fb0025055e8c7801281bf037c00941118222004a044c0890025051e8b9801281f303e4009414385fa))) (q (q (ReplayFast.packedGroup 6 0x85c0338083033a027c3938f5907aa107c00a80e300423664007801880070114008803d00ce000a008c1a5004202740ff81c100ce006c0a1817f0106028a003c013034a07fc02680110066001c10b8083009a006c01380610106013409386e70e6a1ccc38d872b00b201fc012832b1e4e2b7a019c007042e020c107805b0036170403083090302104c8db8e0501fe35ca008c04d00660044211804d0396006c0448661008e01945844011841e016c00880370396012c701403783960222019c03700660134107801100362c5437387350e3601640428ae2806f013421180370db6006c3308b28806f1b6c01c4013834a07fc0098043009a006c2e08061173201ec39787351eb21c6c3d9810d166e019403c80570b1600dc2604013809a004c195834b02ee006c56a8afd00ca026a009c04d0132001c10b8083002602fc00d802702ee2bf403d87350e661c6c3958057004a019456f828915a9004e20a80130362137c03740139f7a004a04cc00702fd010e08781cb0132010c0328047003502663708b44809f029c6d74009811604ec02740038132000c1038009023d005600a8fa0801f071c17190b1001d017e04180a51af1007600e805e814f0ef402f403f82a600fa004c0d10011008e0a98022814b054c05d40a181a202f200ac01500bd011e023805e80c7054c031403382a600ca04fc13100bd026e1b3805e8127054c05c4085810a017a041c08300bd02460a980c8811f0344082408d84f6017a044c16d00bd014e029805e810f054c0e1408182a632da03fc87300bd01ee498805e80f32e3402f4073825a017a038c84700bd01be1d3805e80db054c4fc406b863a017a034c9e900bd019e122805e80cb03f402f4061818a017a02dc15301e1016609e805e80af04dc02f40558102017a028c25100bd013611f805e8097054c1ac4043866e017a01dc03b034a0102016c043005900a62518028808f095c288404381c6016201ac061001900860a98020805f10f4028401182a601b4008401d805e29e41b6802f003a1a74003819104a23952017c36d0d3a001c0c8802f006a05bc00d80c51bfe054c5798a2515ad00d6536802f86da1a740038191005e00d40b9836d000e1b4c7368e5f13d229ec4ed80cf170100d60b9836d0d3a001c08c402f82a605cc205836d0d3a001c0c88251006a006c01780c51bfe2894379808301aa39b2020c0030b0500e60a980390021007e202801e807b001c04e403b8116081400c403996520cf45cd4029816a1afc86880290d9100d613683268047008c1228251145d003e01680030b0614a40b18153005e003402b82bb0056067473d81db001d003607381530a561464103831f001900b6005802d013a016c0a6806a805b060c02d402b812e2a92013c01b00f2060200fc4111731002e001800a802f009c7a940139e9a0baa004c07502a6069401680390165000e00181eb016e001c0b1800901c2005c0a9809901ce006402a801303623c6c82980da802f000c05b80d9000e06e4858803c800702dc004802b003e00d401d80d9013203840888017000500ee5f78037195d00d605b80e101b207fc14d401f8056002405b81b1003e003a015c153016e00ec009400983d2002200bc557002e46aa004c009000e0432004c153000e008401d8009034a06ea004c0090126033404c802b09ba069404781be805700ec0048099000e04940fc81a52382319c0378c7a801300ec0038117001200d405a80af01e60384021802b0d9213d486889d920060102015c0e1000e049426e802b0265010e05a80f30025010605b81cf00ce01ca01dd06f006b001c00c40138042001c0dd400981b2004c0a3847d04e1001e01d8043000e00d405b8133006a010400380b70012412c0014041800e010c01a80b7007606c40568153008234541ab80f5028a000a01dc03501c202dc021803b00961a740238007039e01941f2804c80cb00d407080b7008600ec025869d008e001c0e7844f07da013602681f50296003a025c41300c9011e01a80e1005707fc0b240078082001c02181531b01001e01a8153000e02dc0154043806a054c05b8007078607ac4ed800900862e040234043806a07ac4ed80b7011a0f0c0a9800701c200241a689d903fe34542398042808f00ac13c40078012054c0034041806a00240208007023e07c41884043805606c2020c1ff02a645fc020803501c210c48de869d0ce602dc76a817700fd010601a80b713ba00aa01ac1a5006900ee1f08cba806b07fc0a980090082017c0038071006a010c01d804b008e054c1a58c67086604ba021c04702a6137c034911f020100ee063801a806b011c0a9807109b2137c0348009000e03ec068804100ea05340508043011e00ec23b8fd3006901c603d804702a60024003804b01f6010402f808700e2412c03782e50e12026c2378f530096011c0a681530012029c8e081f9039a10bc86d83b906520f841778356810f017c0238009008611dc0618e190006048c722407b808e054c27184dd0012001c07d805f022a0334047807182f606fc09180a08083017c0258009008e054c003814d234a055c77791b721ce13740668093082a03c4020808f037e028427180708083054c0788673013e0d5c889807b008211ec06b8e10808309d403f8041199d012e0948046807f385c01f8e04808f) (ReplayFast.packedGroup 4 0x17c6ef82d5097e01f2002c00708663d4c00081cf00ea005c0024015800e3d4c10480cd00ea1384008c0cd000e10cc00081cf0b461414076400589b203b2000c0050002001c004811f03fe00740c04001800e00448e789db1ea6082400481cf08260efc018836102aa3c9c0a7802f000206bc4ca401180062acc0038009023e00445158003002a002400780511ca23634041805501aa2a042018a88802b000c0038009023e05c2008c18d000d002e339800f00c601ca004c00b039e00240c88005819a001408a400980060024003400b8006001c0048015034a002c0084015834a00440718013810605dc51f8afd15e6014402440118106003c6ec83851bd90036003869d011619cc006400f839e06940bf400d8f36024470d4007801e004400c800702721afc06e800d04b600b2003c00702110046001802a801f000c0158007001e0422000c419000209fc047400f807602a2003c1a50006020c003805103fe006c03080710e6a1ccc38d872b00ae027c07b819921c6025a003c019000607fc00d8061034a020c0288aa5003e01ac39a871b15d2015a001c1a50006001c04a4003800601140088035001d0046010809c801f0694071800f00ee081c09a8067033a027c3938f5907aa107c00a8019005200b2007c1a503fe038c03b8021044e)) (q (ReplayFast.packedGroup 3 0x3340504005800e00040718009023e004a001c1a5000606b2000c0030002001c004811f001e073c02e800503fe021c005808d0ce600fa005c0050016003c004800100ba073c003811f03fe021c1a5806d00d2013a005c0070012047c00081cf000a003c02e81ff010e014c03a800b19c20034037806d0206044a006c003000e002408f805100461b4c516400b8006001c004811f0002073c002800f00ba07fc043800b0125001606f80070012047c00a801d000a104c20a805b001900160028599002a001c2198c8f1ea60824007800900ba0ba4000811f039e005c0d281c905160e940418451010211d41fe8d910036) (ReplayFast.packedGroup 0 0xc68e8019007a06940038003000201d400280410022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26392 : (runProg 6 (evenMask 217) (s26392,get4 s26392 0) p26392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h52 h56 h60 h64 h80 h84 h103 h104 h120 h124 h126
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u58 := (R u64 (R u60 (R u52 Z3063 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u28 := (R u64 (R u60 (R u52 Z3070 52) 60) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4981,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5990,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R Z6933 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z158,(R Z4183 u126 126),Z158,Z158⟩,⟨Z927,(R Z5195 u84 84),Z927,Z927⟩,⟨Z1789,(R Z6228 u59 59),Z1789,Z1789⟩,⟨(R u103 Z2830 103),(R Z7329 u58 58),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z322 u39 39),Z4534,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1169,(R (R Z5417 u84 84) u126 126),Z1169,Z1169⟩,⟨(R (R u104 Z2082 104) u120 120),Z6460,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3352,(R (R Z7581 u28 28) u44 44),Z3352,Z3352⟩⟩,⟨⟨Z497,(R Z4784 u84 84),Z497,Z497⟩,⟨Z1347,Z5701,Z1347,Z1347⟩,⟨(R Z2291 u124 124),Z6735,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3984,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z720 u80 80),Z5058,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),(R Z6042 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u52 (R u49 Z2523 49) 52),(R Z7068 u80 80),(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩⟩,⟨⟨Z185,(R Z4256 u84 84),Z185,Z185⟩,⟨Z988,(R (R Z5254 u56 56) u120 120),Z988,Z988⟩,⟨(R u104 Z1851 104),(R Z6294 u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7416 u44 44) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z354,Z4619,Z354,Z354⟩,⟨Z1196,(R (R Z5499 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2171,(R Z6520 u28 28),Z2171,Z2171⟩,⟨Z3422,(R (R Z7690 u28 28) u44 44),Z3422,Z3422⟩⟩,⟨⟨Z529,(R (R Z4822 u56 56) u120 120),Z529,Z529⟩,⟨(R (R Z1385 u28 28) u59 59),(R (R Z5757 u56 56) u120 120),(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,⟨(R u109 Z2321 109),(R Z6777 u59 59),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4051,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z780,Z5088,Z780,Z780⟩,⟨(R u93 Z1595 93),Z6102,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u52 (R u49 Z2579 49) 52),(R Z7153 u44 44),(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩⟩,⟨⟨Z249,Z4318,Z249,Z249⟩,⟨Z1095,(R Z5312 u126 126),Z1095,Z1095⟩,⟨(R Z1946 u40 40),(R (R Z6342 u59 59) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7446 u44 44) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z382,(R Z4731 u126 126),Z382,Z382⟩,⟨Z1222,(R Z5579 u126 126),Z1222,Z1222⟩,⟨(R (R Z2210 u44 44) u59 59),Z6584,(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨Z3464,(R Z7789 u59 59),Z3464,Z3464⟩⟩,⟨⟨Z557,(R (R Z4864 u56 56) u120 120),Z557,Z557⟩,⟨Z1442,(R Z5809 u126 126),Z1442,Z1442⟩,⟨(R u45 Z2338 45),(R Z6804 u59 59),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4106 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z796,Z5148,Z796,Z796⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6154,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2714 113),(R Z7250 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z289,(R (R Z4406 u56 56) u120 120),Z289,Z289⟩,⟨Z1137,(R Z5368 u84 84),Z1137,Z1137⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z6406 u28 28),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7494 u44 44),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4757,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),Z5633,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2237,(R Z6680 u58 58),Z2237,Z2237⟩,Z3536⟩,⟨⟨Z593,Z4916,Z593,Z593⟩,⟨(R u93 Z1485 93),Z5915,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),Z6843,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5008 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),(R Z6002 u44 44),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),(R (R Z6943 u58 58) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z162,Z4198,Z162,Z162⟩,⟨(R Z933 u84 84),(R Z5202 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1810 103),Z6246,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2835 u120 120),(R Z7355 u44 44),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z331,(R (R Z4540 u56 56) u120 120),Z331,Z331⟩,⟨Z1173,(R (R Z5427 u56 56) u120 120),Z1173,Z1173⟩,⟨Z2133,Z6478,Z2133,Z2133⟩,⟨Z3372,(R Z7613 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z503,(R Z4789 u84 84),Z503,Z503⟩,⟨Z1354,Z5720,Z1354,Z1354⟩,⟨(R u45 Z2298 45),Z6743,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3998,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z729,Z5068,Z729,Z729⟩,⟨(R u29 Z1567 29),Z6054,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),(R (R Z7075 u44 44) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4274 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z995,(R (R Z5273 u56 56) u120 120),Z995,Z995⟩,⟨Z1859,(R Z6304 u80 80),Z1859,Z1859⟩,⟨Z3043,(R Z7425 u80 80),Z3043,Z3043⟩⟩,⟨⟨Z359,(R (R Z4679 u56 56) u120 120),Z359,Z359⟩,⟨Z1200,(R (R Z5505 u56 56) u120 120),Z1200,Z1200⟩,⟨Z2176,Z6536,Z2176,Z2176⟩,⟨Z3433,(R (R (R Z7730 u28 28) u58 58) u59 59),Z3433,Z3433⟩⟩,⟨⟨Z536,(R Z4836 u126 126),Z536,Z536⟩,⟨Z1391,Z5773,Z1391,Z1391⟩,⟨(R u109 Z2325 109),(R (R Z6782 u28 28) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4059 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z784,(R (R Z5098 u56 56) u120 120),Z784,Z784⟩,⟨Z1637,Z6114,Z1637,Z1637⟩,⟨(R u113 Z2612 113),(R Z7177 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z267,Z4343,Z267,Z267⟩,⟨Z1114,(R Z5318 u84 84),Z1114,Z1114⟩,⟨(R u104 Z1961 104),Z6354,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z3258 u128 128),(R Z7456 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u104 Z389 104),Z4737,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1227 u56 56),Z5593,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2218,(R Z6592 u58 58),Z2218,Z2218⟩,⟨Z3488,(R (R (R Z7830 u44 44) u58 58) u59 59),Z3488,Z3488⟩⟩,⟨⟨Z562,Z4884,Z562,Z562⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5843 u56 56) u120 120),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2359 109),Z6813,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4123,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5163 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R Z6174 u80 80),Z1723,Z1723⟩,⟨(R Z2756 u56 56),(R Z7263 u59 59),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z293,Z4422,Z293,Z293⟩,⟨Z1143,(R Z5376 u84 84),Z1143,Z1143⟩,⟨(R u103 Z2022 103),Z6414,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3318,(R Z7510 u59 59),Z3318,Z3318⟩⟩,⟨⟨Z462,(R (R Z4764 u56 56) u120 120),Z462,Z462⟩,⟨(R u93 Z1293 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,(R Z6684 u59 59),Z2241,Z2241⟩,Z3545⟩,⟨⟨Z600,Z4932,Z600,Z600⟩,⟨(R u93 Z1489 93),Z5958,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),(R Z6854 u59 59),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z682,(R (R Z5025 u56 56) u120 120),Z682,Z682⟩,⟨(R u29 Z1510 29),Z6014,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2514 113),(R (R Z6985 u28 28) u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z166,Z4219,Z166,Z166⟩,⟨Z954,Z5213,Z954,Z954⟩,⟨Z1822,Z6256,Z1822,Z1822⟩,⟨(R u113 Z2933 113),(R Z7398 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z340,Z4563,Z340,Z340⟩,⟨Z1178,Z5455,Z1178,Z1178⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z6494 u28 28),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3378,(R (R Z7641 u28 28) u59 59),Z3378,Z3378⟩⟩,⟨⟨Z508,(R (R Z4797 u84 84) u126 126),Z508,Z508⟩,⟨Z1358,Z5737,Z1358,Z1358⟩,⟨(R u45 Z2312 45),(R Z6757 u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4012,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z750,(R Z5073 u84 84),Z750,Z750⟩,⟨(R u93 Z1581 93),Z6066,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),(R Z7093 u59 59),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4298 u56 56) u84 84) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u52 Z1002 52),Z5293,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6312 u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z3048 u124 124),(R (R Z7431 u58 58) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z367,(R (R Z4696 u56 56) u120 120),Z367,Z367⟩,⟨Z1204,Z5527,Z1204,Z1204⟩,⟨Z2180,Z6552,Z2180,Z2180⟩,⟨Z3452,(R Z7739 u59 59),Z3452,Z3452⟩⟩,⟨⟨Z544,Z4849,Z544,Z544⟩,⟨Z1396,(R Z5781 u126 126),Z1396,Z1396⟩,⟨(R u45 Z2330 45),(R Z6788 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3674⟩⟩,⟨⟨⟨Z87,Z4071,Z87,Z87⟩,⟨Z788,(R Z5125 u126 126),Z788,Z788⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6126 u28 28),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2616 113),(R (R Z7195 u44 44) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z275,(R Z4363 u126 126),Z275,Z275⟩,⟨Z1122,(R Z5330 u84 84),Z1122,Z1122⟩,⟨Z1969,Z6366,Z1969,Z1969⟩,⟨Z3263,(R (R (R Z7471 u44 44) u58 58) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u104 Z398 104),Z4744,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1241,Z5603,Z1241,Z1241⟩,⟨Z2223,(R Z6638 u44 44),Z2223,Z2223⟩,Z3496⟩,⟨⟨Z566,(R Z4896 u126 126),Z566,Z566⟩,⟨(R u29 Z1469 29),(R (R Z5849 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,Z6824,Z2382,Z2382⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4142,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5179 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R Z6192 u28 28),Z1756,Z1756⟩,⟨(R Z2783 u120 120),(R Z7294 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z297,(R Z4463 u126 126),Z297,Z297⟩,⟨Z1147,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1147,Z1147⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6430,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z3325,(R Z7524 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z472,Z4769,Z472,Z472⟩,⟨(R (R Z1329 u28 28) u58 58),Z5658,(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,⟨Z2273,(R (R Z6704 u58 58) u59 59),Z2273,Z2273⟩,Z3563⟩,⟨⟨Z607,(R Z4939 u84 84),Z607,Z607⟩,⟨(R u93 Z1493 93),(R Z5972 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R Z6875 u58 58),Z2435,Z2435⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3975,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z696,Z5050,Z696,Z696⟩,⟨(R u93 Z1531 93),(R Z6024 u59 59),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),(R (R Z7020 u44 44) u59 59),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z176,(R (R Z4239 u56 56) u120 120),Z176,Z176⟩,⟨(R Z983 u84 84),Z5242,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u104 Z1845 104),Z6274,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7409 u59 59) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z345 103),Z4595,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1184,(R (R Z5469 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2164,(R (R Z6506 u28 28) u44 44),Z2164,Z2164⟩,⟨Z3393,(R Z7657 u58 58),Z3393,Z3393⟩⟩,⟨⟨Z512,Z4802,Z512,Z512⟩,⟨(R Z1381 u28 28),(R (R (R Z5748 u56 56) u120 120) u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2316 109),(R Z6764 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4035 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),(R Z5079 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),Z6086,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2574 u116 116),(R Z7116 u59 59),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z4313,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R Z5305 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,(R Z6330 u80 80),Z1930,Z1930⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7437 u28 28) u44 44) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z377 u40 40),(R (R (R Z4716 u56 56) u120 120) u126 126),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1212,(R (R Z5547 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2186,(R Z6564 u59 59),Z2186,Z2186⟩,⟨Z3458,(R Z7761 u59 59),Z3458,Z3458⟩⟩,⟨⟨Z550,Z4858,Z550,Z550⟩,⟨Z1408,(R Z5788 u126 126),Z1408,Z1408⟩,⟨(R u45 Z2334 45),(R Z6795 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z792,Z5141,Z792,Z792⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6136,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u52 Z2651 52) u56 56),(R Z7227 u28 28),(R (R u52 Z2651 52) u56 56),(R (R u52 Z2651 52) u56 56)⟩⟩,⟨⟨Z284,Z4385,Z284,Z284⟩,⟨Z1132,(R Z5347 u84 84),Z1132,Z1132⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6386,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R (R Z7484 u59 59) u80 80),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4752 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1251 u120 120),(R Z5615 u126 126),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2230,(R (R Z6648 u44 44) u59 59),Z2230,Z2230⟩,Z3505⟩,⟨⟨(R Z587 u44 44),Z4904,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u29 Z1476 29),(R (R (R Z5864 u56 56) u120 120) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2395 45),(R (R Z6832 u28 28) u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z906,(R (R (R Z5188 u56 56) u120 120) u126 126),Z906,Z906⟩,⟨Z1762,(R Z6206 u44 44),Z1762,Z1762⟩,⟨Z2787,(R Z7302 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z303,Z4494,Z303,Z303⟩,⟨Z1158,(R (R Z5410 u84 84) u126 126),Z1158,Z1158⟩,⟨(R u104 Z2067 104),(R Z6452 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3337,(R (R Z7564 u58 58) u59 59),Z3337,Z3337⟩⟩,⟨⟨Z488,Z4775,Z488,Z488⟩,⟨Z1336,(R (R Z5689 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2281,(R Z6724 u44 44),Z2281,Z2281⟩,Z3572⟩,⟨⟨(R Z614 u80 80),Z4957,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1497 93),Z5982,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6896,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4998 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5992,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R Z6934 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z159,Z4187,Z159,Z159⟩,⟨(R Z930 u84 84),(R Z5196 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1796 103),(R Z6234 u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2831,(R Z7330 u59 59),Z2831,Z2831⟩⟩,⟨⟨(R Z323 u39 39),Z4536,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1170,Z5418,Z1170,Z1170⟩,⟨(R u45 Z2084 45),(R Z6466 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3353,(R Z7583 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z498,(R Z4785 u84 84),Z498,Z498⟩,⟨Z1348,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1348,Z1348⟩,⟨(R Z2292 u124 124),Z6736,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3986 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z721 u80 80),Z5060,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),Z6046,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u52 (R u49 Z2525 49) 52),(R Z7069 u80 80),(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4258 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z990,Z5263,Z990,Z990⟩,⟨Z1853,(R Z6298 u80 80),Z1853,Z1853⟩,⟨Z3037,(R (R Z7421 u59 59) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z355,Z4651,Z355,Z355⟩,⟨Z1197,(R Z5501 u126 126),Z1197,Z1197⟩,⟨Z2172,(R (R Z6524 u28 28) u58 58),Z2172,Z2172⟩,⟨Z3424,(R (R Z7698 u28 28) u44 44),Z3424,Z3424⟩⟩,⟨⟨Z531,Z4829,Z531,Z531⟩,⟨Z1388,(R Z5759 u126 126),Z1388,Z1388⟩,⟨(R u109 Z2322 109),(R Z6779 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z781,Z5091,Z781,Z781⟩,⟨Z1606,Z6106,Z1606,Z1606⟩,⟨(R u49 Z2587 49),(R (R Z7155 u44 44) u58 58),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z261,Z4322,Z261,Z261⟩,⟨Z1107,(R Z5313 u84 84),Z1107,Z1107⟩,⟨(R u104 Z1951 104),(R (R Z6344 u59 59) u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7448 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u104 Z383 104),Z4733,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1223 u56 56),Z5580,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2211 u44 44),Z6586,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3465,(R Z7823 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z559,(R Z4866 u126 126),Z559,Z559⟩,⟨Z1445,Z5810,Z1445,Z1445⟩,⟨(R u45 Z2339 45),Z6806,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4107 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z797,Z5150,Z797,Z797⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6156,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2720 113),Z7252,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z290,(R (R Z4408 u56 56) u120 120),Z290,Z290⟩,⟨Z1138,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1138,Z1138⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z6408 u28 28),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u64 Z3280 64),Z7496,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z455,Z4758,Z455,Z455⟩,⟨(R u93 Z1286 93),(R Z5636 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,(R Z6681 u59 59),Z2238,Z2238⟩,Z3539⟩,⟨⟨Z594,(R (R Z4917 u56 56) u120 120),Z594,Z594⟩,⟨(R u93 Z1486 93),Z5939,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R Z6846 u59 59),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5014,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),(R Z6004 u44 44),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R (R Z6944 u59 59) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z163,Z4202,Z163,Z163⟩,⟨Z934,(R Z5203 u84 84),Z934,Z934⟩,⟨Z1815,(R Z6250 u28 28),Z1815,Z1815⟩,⟨(R u113 Z2921 113),Z7357,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z332,(R Z4546 u126 126),Z332,Z332⟩,⟨Z1174,Z5434,Z1174,Z1174⟩,⟨Z2136,(R Z6482 u58 58),Z2136,Z2136⟩,⟨Z3373,(R (R Z7615 u44 44) u58 58),Z3373,Z3373⟩⟩,⟨⟨Z504,(R Z4793 u84 84),Z504,Z504⟩,⟨Z1355,(R (R Z5721 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u45 Z2303 45),(R Z6745 u58 58),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4002,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z745,(R (R Z5069 u56 56) u120 120),Z745,Z745⟩,⟨(R u29 Z1568 29),(R Z6058 u28 28),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),(R Z7077 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4276 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u52 Z996 52),(R Z5275 u126 126),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u104 Z1862 104),(R (R Z6306 u28 28) u80 80),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3044,(R (R Z7427 u44 44) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z361,Z4691,Z361,Z361⟩,⟨Z1201,Z5512,Z1201,Z1201⟩,⟨Z2177,(R Z6542 u44 44),Z2177,Z2177⟩,⟨Z3434,(R Z7734 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z539,Z4837,Z539,Z539⟩,⟨Z1393,(R (R Z5775 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u109 Z2326 109),(R Z6783 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4062,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z785,(R (R Z5111 u56 56) u120 120),Z785,Z785⟩,⟨Z1643,Z6118,Z1643,Z1643⟩,⟨(R u113 Z2613 113),(R Z7181 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z268,(R (R Z4354 u56 56) u120 120),Z268,Z268⟩,⟨Z1116,(R Z5322 u84 84),Z1116,Z1116⟩,⟨(R u104 Z1962 104),Z6356,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3259 u128 128),(R (R Z7458 u58 58) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z391,Z4738,Z391,Z391⟩,⟨Z1229,(R (R Z5594 u56 56) u120 120),Z1229,Z1229⟩,⟨Z2219,(R Z6596 u59 59),Z2219,Z2219⟩,⟨Z3489,(R Z7844 u59 59),Z3489,Z3489⟩⟩,⟨⟨Z563,(R (R Z4885 u56 56) u120 120),Z563,Z563⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5845 u126 126),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2360 109),(R Z6815 u58 58),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5164,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z6178,Z1735,Z1735⟩,⟨(R Z2757 u56 56),(R Z7273 u44 44),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z294,Z4443,Z294,Z294⟩,⟨Z1144,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1144,Z1144⟩,⟨(R u103 Z2029 103),Z6416,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3319,(R (R Z7515 u28 28) u44 44),Z3319,Z3319⟩⟩,⟨⟨Z465,(R Z4766 u126 126),Z465,Z465⟩,⟨Z1304,(R Z5645 u126 126),Z1304,Z1304⟩,⟨Z2269,(R Z6690 u58 58),Z2269,Z2269⟩,Z3546⟩,⟨⟨Z601,(R (R Z4933 u56 56) u120 120),Z601,Z601⟩,⟨(R u93 Z1490 93),Z5962,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6864 u44 44),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z693,(R (R Z5043 u56 56) u120 120),Z693,Z693⟩,⟨(R u93 Z1527 93),(R Z6018 u58 58),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),(R Z6994 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z167,Z4227,Z167,Z167⟩,⟨Z959,(R (R Z5218 u56 56) u120 120),Z959,Z959⟩,⟨(R u52 Z1828 52),Z6258,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2934 113),(R Z7399 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4576 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1179,Z5459,Z1179,Z1179⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6496 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3382,(R Z7645 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z509,(R Z4798 u84 84),Z509,Z509⟩,⟨Z1359,(R (R Z5739 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u109 Z2313 109),Z6759,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4015,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),(R Z5074 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),Z6068,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2556 113),Z7095,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4300 u56 56) u84 84) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u52 Z1005 52),(R (R Z5294 u56 56) u120 120),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u109 Z1906 109),(R Z6314 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z3049 u124 124),(R (R Z7432 u59 59) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z370,(R Z4702 u126 126),Z370,Z370⟩,⟨Z1206,(R (R Z5528 u56 56) u120 120),Z1206,Z1206⟩,⟨Z2182,Z6554,Z2182,Z2182⟩,⟨Z3454,(R Z7749 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z545,Z4854,Z545,Z545⟩,⟨Z1402,Z5782,Z1402,Z1402⟩,⟨(R u45 Z2331 45),(R (R Z6790 u58 58) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3675⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,⟨Z789,(R (R Z5134 u56 56) u120 120),Z789,Z789⟩,⟨(R (R Z1657 u80 80) u128 128),Z6130,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2617 113),(R Z7197 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z276,Z4366,Z276,Z276⟩,⟨Z1124,(R Z5335 u84 84),Z1124,Z1124⟩,⟨Z1975,Z6368,Z1975,Z1975⟩,⟨(R u64 (R u60 Z3265 60) 64),(R (R (R Z7472 u44 44) u59 59) u80 80),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R Z400 u80 80),Z4746,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1248 u84 84),(R (R Z5604 u56 56) u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2224,(R Z6640 u44 44),Z2224,Z2224⟩,Z3498⟩,⟨⟨Z567,Z4897,Z567,Z567⟩,⟨(R u29 Z1472 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),(R Z6826 u58 58),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z894,(R (R Z5183 u56 56) u120 120),Z894,Z894⟩,⟨Z1759,Z6194,Z1759,Z1759⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7296 u28 28) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z298,Z4466,Z298,Z298⟩,⟨Z1148,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6434,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z3328,(R Z7532 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z475,Z4770,Z475,Z475⟩,⟨(R (R Z1330 u28 28) u58 58),(R (R Z5659 u56 56) u120 120),(R (R Z1330 u28 28) u58 58),(R (R Z1330 u28 28) u58 58)⟩,⟨Z2275,(R Z6716 u80 80),Z2275,Z2275⟩,Z3566⟩,⟨⟨Z611,(R Z4942 u84 84),Z611,Z611⟩,⟨(R u93 Z1494 93),Z5974,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2457 u40 40) u44 44),(R Z6876 u59 59),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3979,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z714,(R (R (R Z5052 u56 56) u120 120) u126 126),Z714,Z714⟩,⟨(R u93 Z1532 93),Z6030,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2519 113),(R Z7028 u58 58),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,(R (R Z4240 u56 56) u120 120),Z178,Z178⟩,⟨(R Z984 u84 84),(R (R Z5243 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1846,Z6278,Z1846,Z1846⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7411 u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4606 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1190,Z5475,Z1190,Z1190⟩,⟨Z2165,(R (R Z6508 u28 28) u44 44),Z2165,Z2165⟩,⟨Z3395,(R Z7680 u59 59),Z3395,Z3395⟩⟩,⟨⟨Z518,Z4803,Z518,Z518⟩,⟨(R (R Z1382 u28 28) u59 59),(R (R Z5749 u56 56) u120 120),(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨(R u109 Z2317 109),(R Z6768 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4036 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z776,(R Z5081 u84 84),Z776,Z776⟩,⟨(R u93 Z1592 93),(R Z6090 u58 58),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,(R Z7130 u44 44),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z4314,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z5306,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,(R Z6334 u80 80),Z1931,Z1931⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7441 u28 28) u58 58) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4718 u56 56) u120 120),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1213,(R (R Z5555 u56 56) u120 120),Z1213,Z1213⟩,⟨Z2187,(R Z6574 u44 44),Z2187,Z2187⟩,⟨Z3460,(R Z7777 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z551,Z4859,Z551,Z551⟩,⟨Z1409,(R (R Z5798 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u45 Z2335 45),(R Z6799 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4087,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z793,Z5143,Z793,Z793⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6142 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),(R Z7235 u58 58),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z285,Z4387,Z285,Z285⟩,⟨Z1133,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1133,Z1133⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z6390 u58 58),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R (R (R Z7486 u58 58) u59 59) u80 80),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4753,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1252 u84 84) u120 120),Z5616,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2231,Z6674,Z2231,Z2231⟩,Z3506⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4906,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u29 Z1477 29),(R (R Z5865 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2398 45),(R (R Z6836 u28 28) u58 58),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4174 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z907,(R (R Z5189 u56 56) u120 120),Z907,Z907⟩,⟨Z1763,Z6214,Z1763,Z1763⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7304 u58 58) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z306,(R (R Z4498 u56 56) u120 120),Z306,Z306⟩,⟨Z1160,(R Z5411 u84 84),Z1160,Z1160⟩,⟨(R u104 Z2069 104),Z6454,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3339,Z7573,Z3339,Z3339⟩⟩,⟨⟨Z489,Z4779,Z489,Z489⟩,⟨Z1343,(R (R Z5694 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2283,Z6726,Z2283,Z2283⟩,Z3574⟩,⟨⟨(R Z616 u80 80),(R (R Z4962 u56 56) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1498 93),Z5984,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2491 49),(R Z6902 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z5002,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1503 29),Z5994,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),(R (R Z6939 u44 44) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z160,(R Z4190 u84 84),Z160,Z160⟩,⟨(R Z931 u84 84),(R Z5197 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1808 103),Z6238,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2832 103),(R Z7341 u59 59),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z328,(R (R Z4538 u56 56) u120 120),Z328,Z328⟩,⟨Z1171,Z5420,Z1171,Z1171⟩,⟨(R u109 Z2110 109),(R Z6468 u44 44),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3357,(R Z7590 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z500,(R Z4787 u84 84),Z500,Z500⟩,⟨Z1349,(R (R Z5704 u56 56) u120 120),Z1349,Z1349⟩,⟨(R Z2294 u124 124),(R Z6737 u28 28),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3990,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z722,Z5062,Z722,Z722⟩,⟨(R u29 Z1564 29),Z6050,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u52 (R u49 Z2526 49) 52),(R Z7070 u80 80),(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩⟩,⟨⟨Z189,(R Z4266 u84 84),Z189,Z189⟩,⟨Z992,(R (R Z5264 u56 56) u120 120),Z992,Z992⟩,⟨(R u104 Z1855 104),(R Z6300 u80 80),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3038,(R (R Z7423 u28 28) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z356,(R Z4667 u126 126),Z356,Z356⟩,⟨Z1198,Z5502,Z1198,Z1198⟩,⟨Z2173,(R (R Z6528 u28 28) u59 59),Z2173,Z2173⟩,⟨Z3427,(R (R Z7702 u28 28) u58 58),Z3427,Z3427⟩⟩,⟨⟨Z533,Z4831,Z533,Z533⟩,⟨Z1389,(R (R Z5770 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u109 Z2323 109),(R Z6780 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z782,Z5092,Z782,Z782⟩,⟨(R u64 Z1626 64),(R Z6110 u80 80),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2588 49),(R (R Z7156 u44 44) u59 59),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z262,Z4334,Z262,Z262⟩,⟨Z1108,(R Z5316 u84 84),Z1108,Z1108⟩,⟨(R u104 Z1954 104),Z6350,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z3183 u58 58),(R (R Z7451 u59 59) u80 80),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨Z385,Z4734,Z385,Z385⟩,⟨(R Z1224 u56 56),(R (R (R Z5582 u56 56) u120 120) u126 126),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R (R Z2212 u44 44) u59 59),Z6588,(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨Z3467,(R (R Z7824 u44 44) u58 58),Z3467,Z3467⟩⟩,⟨⟨Z560,Z4867,Z560,Z560⟩,⟨Z1451,(R (R (R Z5812 u56 56) u120 120) u126 126),Z1451,Z1451⟩,⟨(R u109 Z2356 109),(R Z6807 u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4115 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z798,(R (R Z5153 u56 56) u120 120),Z798,Z798⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6160 u58 58),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2734,(R Z7258 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z291,(R Z4414 u126 126),Z291,Z291⟩,⟨Z1140,(R (R Z5371 u84 84) u126 126),Z1140,Z1140⟩,⟨(R u103 Z2015 103),Z6410,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7498 u58 58),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z459,Z4761,Z459,Z459⟩,⟨(R u93 Z1287 93),Z5637,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,(R Z6682 u59 59),Z2239,Z2239⟩,Z3540⟩,⟨⟨Z595,(R Z4921 u84 84),Z595,Z595⟩,⟨(R u93 Z1487 93),Z5954,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6849 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5017 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z6010,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),Z6977,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z164,Z4206,Z164,Z164⟩,⟨Z936,(R (R (R Z5204 u56 56) u84 84) u120 120),Z936,Z936⟩,⟨Z1818,(R Z6252 u28 28),Z1818,Z1818⟩,⟨(R u113 Z2927 113),(R Z7363 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4547 u126 126),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1175,(R (R Z5439 u56 56) u120 120),Z1175,Z1175⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z6484 u58 58),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3375,(R Z7625 u59 59),Z3375,Z3375⟩⟩,⟨⟨Z506,(R Z4794 u84 84),Z506,Z506⟩,⟨Z1356,Z5733,Z1356,Z1356⟩,⟨(R u45 Z2304 45),(R Z6749 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4008,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z747,(R Z5071 u126 126),Z747,Z747⟩,⟨(R u29 Z1569 29),(R Z6060 u28 28),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),(R (R Z7079 u58 58) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4278 u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u52 Z999 52),Z5276,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1868 u116 116),(R (R Z6308 u28 28) u80 80),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z3046 u124 124),(R Z7429 u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z364,(R (R Z4694 u56 56) u120 120),Z364,Z364⟩,⟨Z1202,(R Z5519 u126 126),Z1202,Z1202⟩,⟨Z2178,(R Z6544 u44 44),Z2178,Z2178⟩,⟨Z3436,Z7736,Z3436,Z3436⟩⟩,⟨⟨Z542,Z4844,Z542,Z542⟩,⟨Z1394,(R Z5777 u126 126),Z1394,Z1394⟩,⟨(R u109 Z2328 109),(R Z6784 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4066,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z786,Z5117,Z786,Z786⟩,⟨(R Z1653 u80 80),Z6120,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2614 113),Z7183,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z269,(R (R Z4356 u56 56) u120 120),Z269,Z269⟩,⟨Z1117,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1117,Z1117⟩,⟨(R u104 Z1963 104),(R Z6358 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z3260 u128 128),(R (R Z7459 u59 59) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u104 Z392 104),Z4740,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1230,(R Z5596 u126 126),Z1230,Z1230⟩,⟨Z2220,(R Z6634 u44 44),Z2220,Z2220⟩,⟨Z3491,(R (R Z7846 u58 58) u59 59),Z3491,Z3491⟩⟩,⟨⟨Z564,(R (R Z4890 u56 56) u120 120),Z564,Z564⟩,⟨(R (R Z1464 u84 84) u124 124),Z5846,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2362 109),(R Z6818 u28 28),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4126 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5174 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z6182,Z1736,Z1736⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7275 u44 44) u58 58),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z295,(R (R Z4454 u56 56) u120 120),Z295,Z295⟩,⟨Z1145,(R (R Z5380 u84 84) u126 126),Z1145,Z1145⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z6422 u44 44),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z3320,(R Z7517 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z466,Z4767,Z466,Z466⟩,⟨Z1307,Z5646,Z1307,Z1307⟩,⟨Z2270,(R Z6692 u58 58),Z2270,Z2270⟩,Z3547⟩,⟨⟨Z605,(R Z4937 u84 84),Z605,Z605⟩,⟨(R u93 Z1491 93),Z5966,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6866 u44 44) u58 58),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z694,(R (R Z5047 u56 56) u120 120),Z694,Z694⟩,⟨(R u93 Z1528 93),(R Z6020 u58 58),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),(R Z7002 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z172,Z4236,Z172,Z172⟩,⟨Z960,Z5230,Z960,Z960⟩,⟨(R u52 Z1834 52),Z6260,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2939 113),(R (R Z7400 u28 28) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z343,(R Z4583 u126 126),Z343,Z343⟩,⟨Z1180,(R (R Z5460 u56 56) u120 120),Z1180,Z1180⟩,⟨(R Z2161 u58 58),(R Z6498 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3385,(R Z7649 u58 58),Z3385,Z3385⟩⟩,⟨⟨Z510,Z4799,Z510,Z510⟩,⟨Z1360,(R (R Z5743 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2314 109),(R Z6761 u58 58),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4023,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),(R Z5075 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1583 93),(R Z6074 u44 44),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),Z7113,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4306 u84 84) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u52 Z1008 52),(R (R Z5299 u56 56) u120 120),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6316 u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z3050 u124 124),(R (R Z7434 u28 28) u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z374,(R (R (R Z4714 u56 56) u120 120) u126 126),Z374,Z374⟩,⟨Z1207,Z5537,Z1207,Z1207⟩,⟨Z2184,(R Z6558 u58 58),Z2184,Z2184⟩,⟨Z3455,(R Z7750 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z547,(R (R Z4855 u56 56) u120 120),Z547,Z547⟩,⟨Z1406,(R (R (R Z5784 u56 56) u120 120) u126 126),Z1406,Z1406⟩,⟨(R u45 Z2332 45),(R (R Z6791 u59 59) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4075,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z790,Z5138,Z790,Z790⟩,⟨(R (R Z1658 u80 80) u128 128),Z6132,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u60 (R u52 Z2637 52) 60),(R (R Z7199 u58 58) u80 80),(R u60 (R u52 Z2637 52) 60),(R u60 (R u52 Z2637 52) 60)⟩⟩,⟨⟨Z281,Z4370,Z281,Z281⟩,⟨Z1125,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1125,Z1125⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z6374 u44 44),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u64 Z3267 64),(R (R Z7480 u58 58) u80 80),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4747 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5610,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2225,(R (R Z6642 u44 44) u58 58),Z2225,Z2225⟩,Z3500⟩,⟨⟨Z570,(R (R (R Z4899 u56 56) u120 120) u126 126),Z570,Z570⟩,⟨(R u29 Z1473 29),(R (R (R Z5858 u56 56) u120 120) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R Z6829 u28 28),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z900,(R Z5185 u126 126),Z900,Z900⟩,⟨Z1760,Z6198,Z1760,Z1760⟩,⟨(R Z2785 u126 126),(R Z7298 u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z299,Z4467,Z299,Z299⟩,⟨Z1154,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1154,Z1154⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z6440 u58 58),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z3333,(R Z7547 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z478,Z4773,Z478,Z478⟩,⟨(R (R Z1333 u28 28) u58 58),(R (R Z5668 u56 56) u120 120),(R (R Z1333 u28 28) u58 58),(R (R Z1333 u28 28) u58 58)⟩,⟨Z2277,Z6718,Z2277,Z2277⟩,Z3569⟩,⟨⟨(R Z612 u80 80),(R Z4947 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1495 93),Z5978,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u104 Z2466 104),(R (R Z6881 u58 58) u59 59),(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3980,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),(R (R Z5053 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),Z6034,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2521 113),(R Z7029 u59 59),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,Z4251,Z180,Z180⟩,⟨(R Z985 u84 84),(R Z5245 u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1848,(R Z6286 u59 59),Z1848,Z1848⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7412 u28 28) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z347,(R (R Z4607 u56 56) u120 120),Z347,Z347⟩,⟨Z1193,(R (R Z5477 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2166,(R Z6514 u28 28),Z2166,Z2166⟩,⟨Z3399,(R Z7683 u59 59),Z3399,Z3399⟩⟩,⟨⟨Z519,(R (R Z4809 u56 56) u120 120),Z519,Z519⟩,⟨(R (R Z1383 u28 28) u59 59),(R Z5752 u126 126),(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨(R u109 Z2318 109),(R Z6772 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4043 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z778,(R Z5083 u84 84),Z778,Z778⟩,⟨(R u93 Z1593 93),(R Z6092 u58 58),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u52 (R u49 Z2576 49) 52),Z7132,(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩⟩,⟨⟨Z244,Z4315,Z244,Z244⟩,⟨(R u93 Z1077 93),(R (R (R Z5308 u56 56) u120 120) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1934,(R (R Z6338 u58 58) u80 80),Z1934,Z1934⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7442 u28 28) u59 59) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4720 u56 56) u120 120),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1215,(R (R Z5573 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2188,(R Z6576 u44 44),Z2188,Z2188⟩,⟨Z3462,(R (R Z7779 u44 44) u58 58),Z3462,Z3462⟩⟩,⟨⟨Z555,Z4861,Z555,Z555⟩,⟨Z1412,(R (R Z5803 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u45 Z2336 45),Z6801,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4095,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z794,(R (R Z5144 u56 56) u120 120),Z794,Z794⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6144 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2708 113),(R (R Z7241 u28 28) u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z287,Z4398,Z287,Z287⟩,⟨Z1134,(R Z5358 u84 84),Z1134,Z1134⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6402,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u64 Z3274 64),Z7489,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4754,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5618,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2235,Z6676,Z2235,Z2235⟩,Z3527⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4910,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u29 Z1483 29),(R Z5868 u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),(R (R Z6837 u28 28) u59 59),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3763⟩⟩,⟨⟨⟨Z139,(R (R Z4175 u56 56) u120 120),Z139,Z139⟩,⟨Z908,(R Z5193 u84 84),Z908,Z908⟩,⟨Z1765,Z6218,Z1765,Z1765⟩,⟨(R u103 Z2827 103),(R (R Z7305 u59 59) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z308,(R Z4506 u126 126),Z308,Z308⟩,⟨Z1165,(R (R (R (R Z5413 u56 56) u84 84) u120 120) u126 126),Z1165,Z1165⟩,⟨(R u104 Z2071 104),Z6456,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3341,(R Z7575 u58 58),Z3341,Z3341⟩⟩,⟨⟨Z491,(R (R Z4780 u56 56) u120 120),Z491,Z491⟩,⟨Z1344,(R (R Z5698 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2286,(R Z6729 u59 59),Z2286,Z2286⟩,Z3575⟩,⟨⟨(R Z617 u80 80),Z4974,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5986 u28 28),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2493 49),Z6912,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5007,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z5996,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R Z6941 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z161,Z4194,Z161,Z161⟩,⟨(R Z932 u84 84),(R Z5198 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1809 103),Z6242,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2833 103),(R Z7348 u28 28),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4539 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1172,Z5426,Z1172,Z1172⟩,⟨(R u109 Z2122 109),Z6474,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3359,(R Z7598 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z502,(R Z4788 u84 84),Z502,Z502⟩,⟨Z1353,(R (R Z5713 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u45 Z2297 45),(R Z6741 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3593⟩⟩,⟨⟨⟨Z35,Z3994,Z35,Z35⟩,⟨Z724,Z5064,Z724,Z724⟩,⟨(R u29 Z1565 29),Z6052,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),(R (R Z7071 u28 28) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4270 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u52 Z993 52),Z5268,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u104 Z1857 104),(R Z6302 u80 80),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3042,(R Z7424 u80 80),Z3042,Z3042⟩⟩,⟨⟨Z358,Z4671,Z358,Z358⟩,⟨Z1199,(R (R (R Z5504 u56 56) u120 120) u126 126),Z1199,Z1199⟩,⟨Z2175,Z6534,Z2175,Z2175⟩,⟨Z3432,(R (R Z7725 u28 28) u59 59),Z3432,Z3432⟩⟩,⟨⟨Z534,Z4833,Z534,Z534⟩,⟨Z1390,(R Z5772 u126 126),Z1390,Z1390⟩,⟨(R u109 Z2324 109),(R Z6781 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4058 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z783,Z5093,Z783,Z783⟩,⟨(R Z1627 u28 28),(R Z6112 u80 80),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u49 Z2591 49),(R Z7165 u59 59),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z263,Z4336,Z263,Z263⟩,⟨Z1111,(R Z5317 u84 84),Z1111,Z1111⟩,⟨Z1957,Z6352,Z1957,Z1957⟩,⟨(R Z3237 u59 59),(R (R Z7454 u44 44) u80 80),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4735 u84 84),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1226 u56 56),(R (R Z5583 u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2217,(R Z6590 u58 58),Z2217,Z2217⟩,⟨Z3472,(R (R Z7825 u44 44) u59 59),Z3472,Z3472⟩⟩,⟨⟨Z561,(R (R Z4872 u56 56) u120 120),Z561,Z561⟩,⟨(R Z1460 u84 84),(R (R Z5813 u56 56) u120 120),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2357 109),(R Z6811 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4119,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5161 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z6170,Z1712,Z1712⟩,⟨Z2754,Z7260,Z2754,Z2754⟩⟩,⟨⟨Z292,Z4418,Z292,Z292⟩,⟨Z1142,(R Z5372 u84 84),Z1142,Z1142⟩,⟨(R u103 Z2019 103),Z6412,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z3317,(R Z7509 u58 58),Z3317,Z3317⟩⟩,⟨⟨Z460,Z4763,Z460,Z460⟩,⟨(R u93 Z1292 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2240,(R Z6683 u59 59),Z2240,Z2240⟩,Z3542⟩,⟨⟨Z599,Z4926,Z599,Z599⟩,⟨(R u93 Z1488 93),Z5956,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),Z6851,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z671,(R Z5019 u126 126),Z671,Z671⟩,⟨(R u29 Z1509 29),Z6012,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),(R Z6979 u58 58),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z165,Z4212,Z165,Z165⟩,⟨Z941,Z5208,Z941,Z941⟩,⟨(R u52 Z1821 52),Z6254,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2928 113),(R Z7390 u59 59),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4555,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1177,(R (R Z5450 u56 56) u120 120),Z1177,Z1177⟩,⟨(R Z2158 u44 44),(R Z6486 u59 59),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3376,(R (R Z7636 u28 28) u44 44),Z3376,Z3376⟩⟩,⟨⟨Z507,(R (R (R Z4795 u56 56) u84 84) u120 120),Z507,Z507⟩,⟨Z1357,(R (R Z5734 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u45 Z2307 45),(R Z6753 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z748,Z5072,Z748,Z748⟩,⟨(R u93 Z1580 93),Z6062,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),(R (R Z7080 u59 59) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,(R Z4294 u84 84),Z194,Z194⟩,⟨Z1001,(R (R Z5281 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1871,(R Z6310 u80 80),Z1871,Z1871⟩,⟨(R Z3047 u124 124),(R Z7430 u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z365,(R (R Z4695 u56 56) u120 120),Z365,Z365⟩,⟨Z1203,Z5520,Z1203,Z1203⟩,⟨Z2179,Z6550,Z2179,Z2179⟩,⟨Z3451,(R Z7738 u58 58),Z3451,Z3451⟩⟩,⟨⟨Z543,(R (R Z4845 u56 56) u120 120),Z543,Z543⟩,⟨Z1395,(R (R Z5779 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2329,(R (R Z6786 u44 44) u80 80),Z2329,Z2329⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4067,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z787,Z5118,Z787,Z787⟩,⟨(R (R Z1655 u80 80) u128 128),Z6122,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2615 113),(R (R Z7191 u28 28) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z270,(R Z4362 u126 126),Z270,Z270⟩,⟨Z1119,(R Z5329 u84 84),Z1119,Z1119⟩,⟨(R u104 Z1966 104),Z6362,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z3261 u128 128),(R (R Z7469 u44 44) u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u104 Z395 104),Z4741,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1235,Z5597,Z1235,Z1235⟩,⟨Z2222,(R Z6636 u44 44),Z2222,Z2222⟩,Z3495⟩,⟨⟨Z565,(R (R Z4894 u56 56) u120 120),Z565,Z565⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R Z5848 u56 56) u120 120) u126 126),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2364 109),(R Z6822 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4128 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5176 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z6186,Z1737,Z1737⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7285 u59 59),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z296,(R Z4462 u126 126),Z296,Z296⟩,⟨Z1146,(R Z5381 u84 84),Z1146,Z1146⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z6424 u44 44),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z3321,(R (R Z7519 u28 28) u58 58),Z3321,Z3321⟩⟩,⟨⟨Z471,(R Z4768 u84 84),Z471,Z471⟩,⟨(R Z1328 u28 28),(R (R (R Z5648 u56 56) u120 120) u126 126),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2272,(R Z6696 u59 59),Z2272,Z2272⟩,Z3550⟩,⟨⟨Z606,(R Z4938 u84 84),Z606,Z606⟩,⟨(R u93 Z1492 93),(R Z5970 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2424 109),(R (R Z6867 u44 44) u59 59),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z695,(R Z5049 u126 126),Z695,Z695⟩,⟨(R u93 Z1529 93),(R Z6022 u59 59),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2517 113),(R Z7017 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z174,(R (R Z4238 u56 56) u120 120),Z174,Z174⟩,⟨Z979,(R Z5233 u126 126),Z979,Z979⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6268 u44 44),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2992,(R (R Z7404 u44 44) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u103 Z344 103),Z4587,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1181,Z5464,Z1181,Z1181⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6500 u28 28),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨Z3392,(R Z7653 u44 44),Z3392,Z3392⟩⟩,⟨⟨Z511,Z4800,Z511,Z511⟩,⟨Z1374,(R Z5745 u126 126),Z1374,Z1374⟩,⟨(R u109 Z2315 109),(R Z6762 u59 59),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4034 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),(R Z5077 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),Z6082,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),(R Z7115 u58 58),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4310 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R (R Z6322 u44 44) u80 80),Z1924,Z1924⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7435 u28 28) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4715 u56 56) u120 120) u126 126),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1209,(R (R Z5538 u56 56) u120 120),Z1209,Z1209⟩,⟨Z2185,(R Z6560 u58 58),Z2185,Z2185⟩,⟨Z3456,(R (R Z7752 u44 44) u59 59),Z3456,Z3456⟩⟩,⟨⟨Z548,(R Z4857 u126 126),Z548,Z548⟩,⟨Z1407,(R (R Z5785 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u45 Z2333 45),Z6794,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4080,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z791,Z5139,Z791,Z791⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6134,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 (R u52 Z2648 52) 60),(R (R Z7200 u59 59) u80 80),(R u60 (R u52 Z2648 52) 60),(R u60 (R u52 Z2648 52) 60)⟩⟩,⟨⟨Z282,Z4374,Z282,Z282⟩,⟨Z1127,(R Z5345 u84 84),Z1127,Z1127⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6382,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u64 Z3268 64),(R (R Z7481 u59 59) u80 80),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z429,Z4751,Z429,Z429⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5613 u56 56) u120 120),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2229,(R (R Z6644 u44 44) u58 58),Z2229,Z2229⟩,Z3501⟩,⟨⟨Z576,(R (R Z4900 u56 56) u120 120),Z576,Z576⟩,⟨(R u29 Z1474 29),(R (R Z5859 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),(R Z6830 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4155,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z901,Z5186,Z901,Z901⟩,⟨Z1761,Z6200,Z1761,Z1761⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7300 u44 44) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z300,Z4487,Z300,Z300⟩,⟨Z1155,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1155,Z1155⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z6450 u28 28),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z3335,(R Z7559 u59 59),Z3335,Z3335⟩⟩,⟨⟨Z486,Z4774,Z486,Z486⟩,⟨Z1335,(R (R Z5676 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2279,(R Z6720 u28 28),Z2279,Z2279⟩,Z3570⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4948 u56 56) u84 84) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1496 93),Z5980,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u104 Z2472 104),(R Z6886 u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3983,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z719 u80 80),(R Z5057 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,Z6038,Z1553,Z1553⟩,⟨Z2522,(R Z7053 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z182,(R Z4254 u84 84),Z182,Z182⟩,⟨(R Z986 u84 84),Z5246,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u104 Z1849 104),(R Z6288 u59 59),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2996 u124 124),(R Z7414 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z353,(R Z4615 u126 126),Z353,Z353⟩,⟨Z1195,(R (R Z5495 u56 56) u120 120),Z1195,Z1195⟩,⟨Z2170,(R Z6518 u28 28),Z2170,Z2170⟩,⟨Z3401,(R (R Z7685 u58 58) u59 59),Z3401,Z3401⟩⟩,⟨⟨Z522,Z4815,Z522,Z522⟩,⟨(R (R Z1384 u28 28) u59 59),Z5754,(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,⟨(R u109 Z2320 109),Z6774,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4047,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z779,(R (R (R Z5084 u56 56) u84 84) u120 120),Z779,Z779⟩,⟨(R u93 Z1594 93),(R Z6094 u59 59),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u52 (R u49 Z2578 49) 52),(R Z7138 u44 44),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩⟩,⟨⟨Z247,Z4316,Z247,Z247⟩,⟨Z1091,(R (R Z5309 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1943,(R (R Z6340 u58 58) u80 80),Z1943,Z1943⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7444 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z380,(R Z4730 u126 126),Z380,Z380⟩,⟨Z1218,(R (R Z5577 u56 56) u120 120),Z1218,Z1218⟩,⟨Z2189,Z6582,Z2189,Z2189⟩,⟨Z3463,(R (R Z7780 u44 44) u59 59),Z3463,Z3463⟩⟩,⟨⟨Z556,Z4863,Z556,Z556⟩,⟨Z1440,(R (R Z5807 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u45 Z2337 45),(R Z6803 u58 58),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4099,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z795,Z5147,Z795,Z795⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6150,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2713 113),(R (R Z7245 u28 28) u58 58),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z288,Z4402,Z288,Z288⟩,⟨Z1135,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1135,Z1135⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6404,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7490 u28 28),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4755,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2236,(R Z6678 u58 58),Z2236,Z2236⟩,Z3531⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4911,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u93 Z1484 93),(R (R (R Z5871 u56 56) u120 120) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6841 u44 44),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3773⟩⟩,⟨⟨⟨Z141,(R (R Z4176 u56 56) u120 120),Z141,Z141⟩,⟨Z926,(R Z5194 u84 84),Z926,Z926⟩,⟨(R Z1788 u39 39),(R Z6224 u58 58),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2828,(R Z7318 u59 59),Z2828,Z2828⟩⟩,⟨⟨Z321,Z4510,Z321,Z321⟩,⟨Z1167,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1167,Z1167⟩,⟨(R u104 Z2074 104),Z6458,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3351,(R Z7576 u59 59),Z3351,Z3351⟩⟩,⟨⟨Z496,Z4783,Z496,Z496⟩,⟨Z1345,(R Z5700 u126 126),Z1345,Z1345⟩,⟨(R Z2289 u124 124),(R Z6733 u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3577⟩,⟨⟨Z618,(R (R Z4975 u56 56) u120 120),Z618,Z618⟩,⟨Z1500,(R Z5988 u28 28),Z1500,Z1500⟩,⟨(R u49 Z2505 49),(R Z6914 u58 58),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26392 ok26392)
