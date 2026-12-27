import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s26245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 303139) (lf 711652309242986520) (lf 303139) (lf 303139)) (node (lf 119311039013063) (lf 918833285130780718) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925283) (lf 134150351650836) (lf 1925283) (lf 1925283))) (node (node (lf 9740061028098481635332) (lf 819744752580083736) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12282388627) (lf 7379409283991684235292) (lf 12282388627) (lf 12282388627)) (node (lf 1513254010252525640) (lf 7896107283534492270646) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1957999) (lf 114362497499206) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 918841536971112478) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 86864371712030) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441649815) (lf 1044926383417786406) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862825560) (lf 8781587019075087368230) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 7896026205551489900678) (lf 109964249595968) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1663171) (lf 100059182383144) (lf 1663171) (lf 1663171)) (node (lf 6510321741) (lf 1153049057083326472) (lf 6510321741) (lf 6510321741)) (lf 3522847))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 1026919682161262724) (lf 1008889885857513496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302231115) (lf 117653516058670) (lf 5302231115) (lf 5302231115)) (node (lf 15638241445) (lf 7305649325995941199894) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033271307) (lf 1008889885857701912) (lf 5033271307) (lf 5033271307)) (node (lf 103916265447573) (lf 85766202294300) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 112155421147200) (lf 14430150867) (lf 14430150867)) (node (lf 1941713) (lf 17181638744) (lf 1941713) (lf 1941713))) (node (node (lf 117108257235091) (lf 10939383848) (lf 117108257235091) (lf 117108257235091)) (node (lf 516147) (lf 963857187447603230) (lf 516147) (lf 516147)) (node (lf 53332287348761) (lf 7674521149379438624776) (lf 53332287348761) (lf 53332287348761)) (node (lf 135255903944894) (lf 1153051259327840312) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10330573028832560971784) (lf 109962102161480) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 125907840311429) (lf 954875276826345512) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826911) (lf 135249326424076) (lf 1826911) (lf 1826911)) (lf 3506477))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 7896017195049270280216) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939107644646129676) (lf 1008923970718318638) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040927463) (lf 129753378816036) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537246859) (lf 900805692213452828) (lf 10537246859) (lf 10537246859)) (node (lf 31339772698647) (lf 6715425576528734748700) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771155) (lf 8265096218100487585864) (lf 134704738771155) (lf 134704738771155)) (node (lf 958549) (lf 8560036937906308562980) (lf 958549) (lf 958549))) (node (node (lf 1237015) (lf 116559171977260) (lf 1237015) (lf 1237015)) (node (lf 532541) (lf 7822230222052832739358) (lf 532541) (lf 532541)) (node (lf 123709622509721) (lf 8707601867903835865096) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211529) (lf 1153052359779008582) (lf 3211529) (lf 3211529))) (node (node (lf 972878684850651272) (lf 1008918473160097859) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1035945575462789314) (lf 819754091852234796) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 12986944728738600517712) (lf 129751902421006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506491))) (node (node (node (lf 2617368583) (lf 3539325) (lf 2617368583) (lf 2617368583)) (node (lf 11068316684945203691532) (lf 8265042148516679974936) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 52232238784583) (lf 7822338320538517733428) (lf 52232238784583) (lf 52232238784583)) (node (lf 15638241481) (lf 114361557975096) (lf 15638241481) (lf 15638241481))) (node (node (lf 86871016292486) (lf 1008913529384468508) (lf 86871016292486) (lf 86871016292486)) (node (lf 135801968418967) (lf 963856087936139292) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 13153894427) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 9076689887159191650340) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615985504407) (lf 918833285130903604) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292319) (lf 7822320294045380313118) (lf 12819292319) (lf 12819292319)) (node (lf 778323) (lf 7305793433487435923464) (lf 778323) (lf 778323)) (lf 3211543)) (node (node (lf 990878240020267148) (lf 702645107706527768) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852101) (lf 117653516058668) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153045214564942032) (lf 8707610878401625505806) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (node (lf 1351843) (lf 819738698689347608) (lf 1351843) (lf 1351843)) (node (lf 128107132035269) (lf 1008905279020367918) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 9002839851673342902292) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205152083657170950) (lf 900827138058944536) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 29140480991253) (lf 7895918118056491204636) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 7896125297933001785398) (lf 14027432137) (lf 14027432137)) (node (lf 1958119) (lf 134153707094086) (lf 1958119) (lf 1958119))) (node (node (lf 15944596496403) (lf 954849988058832926) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953443865) (lf 918821190502776862) (lf 35737953443865) (lf 35737953443865)) (node (lf 8191327264458147414166) (lf 1098992666072973339) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338057388088) (lf 8707908129171172032550) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 31337759301653) (lf 5235015715) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926681115943860034904130) (lf 954862082686615592) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 761941) (lf 78074720927756) (lf 761941) (lf 761941)) (lf 3260709))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628003282983) (lf 900803493190025240) (lf 56628003282983) (lf 56628003282983)) (node (lf 1053954476615417994) (lf 954873077803057198) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443547845) (lf 7305658333195195957270) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 89620666974236) (lf 13624254603) (lf 13624254603)) (node (lf 103915996881045) (lf 954848888547016732) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 116553870327872) (lf 14430134419) (lf 14430134419)) (node (lf 2105553) (lf 135255500439656) (lf 2105553) (lf 2105553))) (node (node (lf 86321931657349) (lf 123158389325864) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564861) (lf 86865713938462) (lf 1564861) (lf 1564861)) (node (lf 6510288981) (lf 107761266884616) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 8560181070686570725444) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462601) (lf 963880284506996808) (lf 101715094462601) (lf 101715094462601)) (node (lf 8412670170696942895236) (lf 117653516173352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376054863) (lf 1153012773467504652) (lf 6376054863) (lf 6376054863)) (lf 3277107))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 819738700300075032) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510062301381) (lf 819754093462863924) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577847527) (lf 17181212708) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758472325) (lf 918841536836894748) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407855654) (lf 7822230220953321111580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510599237781) (lf 1008918473160114252) (lf 121510599237781) (lf 121510599237781)) (node (lf 134706483601589) (lf 1153012775078117412) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238247673863) (lf 123156241842220) (lf 30238247673863) (lf 30238247673863)) (node (lf 4094009373) (lf 7527091324072197799966) (lf 4094009373) (lf 4094009373)) (node (lf 119311307448473) (lf 7305658325498614562824) (lf 119311307448473) (lf 119311307448473)) (node (lf 3178765) (lf 1153052360450097232) (lf 3178765) (lf 3178765))) (node (node (lf 1286299) (lf 116561319460942) (lf 1286299) (lf 1286299)) (node (lf 1035945575395639430) (lf 954862082686615596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1585320401457315920) (lf 6789140487533087719438) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440961))) (node (node (node (lf 4765048839) (lf 112163272884259) (lf 4765048839) (lf 4765048839)) (node (lf 34637770711055) (lf 8265060162915189489688) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028331806735) (lf 963869282075787316) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 130854232637496) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171593) (lf 86865915248670) (lf 1171593) (lf 1171593)) (node (lf 9076653869361651925142) (lf 7822320292945868685340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 13959913552) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577650871) (lf 8781695104366632828964) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782161559) (lf 954862082686738484) (lf 118209782161559) (lf 118209782161559)) (node (lf 1441187619047702584) (lf 7822338308443889827870) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827037) (lf 9002893888271801679880) (lf 1827037) (lf 1827037)) (lf 3522841)) (node (node (lf 1302559) (lf 702645109048705048) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 1008916274136809516) (lf 48933166948361) (lf 48933166948361)) (node (lf 106994141370981130044981282) (lf 1153022669206519822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 83565971079192) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 100060793061422) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 108861718052886) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370119) (lf 918841536568459288) (lf 110511187370119) (lf 110511187370119)) (node (lf 64325255864341) (lf 85766202261532) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206729) (lf 7896161326730020814902) (lf 15101206729) (lf 15101206729)) (node (lf 16040927441) (lf 127557308317776) (lf 16040927441) (lf 16040927441))) (node (node (lf 46732801155093) (lf 1008913529518686238) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107974297) (lf 86864505962526) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 6124958618387998687240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994659388) (lf 7305793459875714990136) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 48932092846103) (lf 116561319460928) (lf 48932092846103) (lf 48932092846103)) (node (lf 97926681115943859833552900) (lf 112155286831144) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 761885) (lf 90169349013516) (lf 761885) (lf 761885)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3260771) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 963853888912736280) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162629) (lf 954875276826345518) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892455) (lf 9002947939163911618582) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 810737553593761820) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 819740897712652316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 1008922871206674496) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679219) (lf 135255768875116) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235077) (lf 4295327779) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564843) (lf 954849988058660894) (lf 1564843) (lf 1564843)) (node (lf 6510288969) (lf 127552476479496) (lf 6510288969) (lf 6510288969)) (node (lf 3326211) (lf 8707800059272789360708) (lf 3326211) (lf 3326211))) (node (node (lf 119307280490633) (lf 112155421147203) (lf 119307280490633) (lf 119307280490633)) (node (lf 56630687948871) (lf 98959536537644) (lf 56630687948871) (lf 56630687948871)) (node (lf 1843423) (lf 1153052355886694412) (lf 1843423) (lf 1843423)) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 10920724715757726105608) (lf 918817891968090136) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 130305886822541) (lf 98961281515572) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 127554489745446) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 954852741669879836) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 7379517370382741323804) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 963886874261880910) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706416484532) (lf 8781478931584518651940) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 47830836371475) (lf 112155286683683) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685050012) (lf 8264961087021922041886) (lf 12685050012) (lf 12685050012)) (node (lf 1008925627905638552) (lf 8707610875103090622472) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211535)) (node (node (lf 1286173) (lf 123151745400899) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 918834384642424876) (lf 57729259987013) (lf 57729259987013)) (node (lf 141302345490641) (lf 8560027918612425900046) (lf 141302345490641) (lf 141302345490641)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 734173610880778264) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 8265096191712208519192) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644900102929465358) (lf 900819985864589366) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742765) (lf 108864805060676) (lf 7315742765) (lf 7315742765))) (node (node (lf 1712265) (lf 878300893987373086) (lf 1712265) (lf 1712265)) (node (lf 3825655861) (lf 7822338307344378200092) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 16375513115) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913369) (lf 1153051257985663012) (lf 7986913369) (lf 7986913369))) (node (node (lf 100615985488007) (lf 1008913530995081268) (lf 100615985488007) (lf 100615985488007)) (node (lf 175926223011896) (lf 963857187447881758) (lf 175926223011896) (lf 175926223011896)) (node (lf 1827027) (lf 9002902895471056437256) (lf 1827027) (lf 1827027)) (lf 3473693)) (node (node (lf 86441664369572064459407374) (lf 7822122132363240767512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729796874249) (lf 1008918473160097836) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876163) (lf 1153051256509267982) (lf 1876163) (lf 1876163)) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 918817891967926296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560226109437932765320) (lf 109955995140142) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564517) (lf 134150485868566) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490135177) (lf 954846689523949592) (lf 13490135177) (lf 13490135177)) (node (lf 93091568025196665124454420) (lf 1008892084880736284) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 109956397858880) (lf 5839167571) (lf 5839167571)) (node (lf 17248919785) (lf 17181573200) (lf 17248919785) (lf 17248919785))) (node (node (lf 46732801122309) (lf 10939269160) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416614552) (lf 900806791724892190) (lf 12416614552) (lf 12416614552)) (node (lf 5973401685) (lf 81372987424776) (lf 5973401685) (lf 5973401685)) (node (lf 140753999085790) (lf 8560226100085774745656) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 48932092846089) (lf 918844286085726280) (lf 48932092846089) (lf 48932092846089)) (node (lf 125908377215173) (lf 123151745286184) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832804045) (lf 114358605185036) (lf 14832804045) (lf 14832804045)) (lf 3457321))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 7379508360984463310872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947140) (lf 117653516173358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927751) (lf 108862657576996) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143932933) (lf 819740898585133084) (lf 42333143932933) (lf 42333143932933)) (node (lf 9002857885867424645268) (lf 85767141834780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 8265060189303468556360) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 17181884534) (lf 2007157) (lf 2007157))) (node (node (lf 117110136348821) (lf 112161125400620) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548349) (lf 810734798640676894) (lf 1548349) (lf 1548349)) (node (lf 123709622509781) (lf 6125057697579801018376) (lf 123709622509781) (lf 123709622509781)) (node (lf 3482023) (lf 7969930297422576746566) (lf 3482023) (lf 3482023))) (node (node (lf 972861642219094152) (lf 954875284275494988) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 98531217821732469624815622) (lf 5234868268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1826975) (lf 91268994875406) (lf 1826975) (lf 1826975)) (lf 3359035))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 1008889885857677336) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 900818886755680308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047274537) (lf 135251071254566) (lf 7047274537) (lf 7047274537))) (node (node (lf 9961593097067773902854) (lf 963856087936163868) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 135802505339063) (lf 900805692213428252) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 738675560167014408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 8560172045895129923620) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421443301523) (lf 117658683621422) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362592287) (lf 954849988058808350) (lf 4362592287) (lf 4362592287)) (node (lf 778333) (lf 7674674271766769500168) (lf 778333) (lf 778333)) (lf 3195157)) (node (node (lf 10478164998020038606868) (lf 1008922877850550356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 44535120453641) (lf 109955995140140) (lf 44535120453641) (lf 44535120453641)) (node (lf 141302345441489) (lf 1153011674090078222) (lf 141302345441489) (lf 141302345441489)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 89620398587928) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 711654506118758428) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412365) (lf 1008906378532094006) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429720636300764741676) (lf 129755526299716) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3422724115) (lf 86865915412510) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 963856087936253980) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511432038389123694614) (lf 2097307) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852597337) (lf 8560118003799113007142) (lf 7852597337) (lf 7852597337))) (node (node (lf 6715326495144419672198) (lf 954863182198366262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 614467) (lf 4295327784) (lf 614467) (lf 614467)) (node (lf 1663131) (lf 9002947931467330224136) (lf 1663131) (lf 1663131)) (lf 3408159)) (node (node (lf 999903581552459926) (lf 6641539518842936737816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912455614661) (lf 1008922871206674476) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 90169885884436) (lf 1892547) (lf 1892547)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 319523) (lf 7822131139562495524888) (lf 319523) (lf 319523)) (node (lf 119310502125705) (lf 98961281417262) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990851) (lf 135249863294996) (lf 1990851) (lf 1990851))) (node (node (lf 9740205143286557491204) (lf 819738699561877528) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308953267) (lf 7526983236581629083676) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256791076936) (lf 8265042165009354391606) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 61029808201775) (lf 118760544075846) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 14161207443) (lf 86866653634590) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 86864505929758) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 1098979474550980664) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862825528) (lf 9002947947960004640806) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7896026205551422750854) (lf 112155286831139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1728707) (lf 4295344168) (lf 1728707) (lf 1728707)) (node (lf 794717) (lf 8781713103371979554824) (lf 794717) (lf 794717)) (lf 3178789))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 1026919682161262724) (lf 810731499300438040) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772262603) (lf 123151745286190) (lf 15772262603) (lf 15772262603)) (node (lf 16443613413) (lf 8560027923010472411158) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033287691) (lf 1008913529116033048) (lf 5033287691) (lf 5033287691)) (node (lf 101716973625493) (lf 900805692213264412) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 954875276826345536) (lf 16309199059) (lf 16309199059)) (node (lf 17248886993) (lf 129757942218856) (lf 17248886993) (lf 17248886993))) (node (node (lf 99516339626131) (lf 116559171977256) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 1008893184392396830) (lf 516123) (lf 516123)) (node (lf 5973401673) (lf 90169080578056) (lf 5973401673) (lf 5973401673)) (node (lf 2105569) (lf 1153056756886061112) (lf 2105569) (lf 2105569))) (node (node (lf 84122774184073) (lf 109964249645128) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412670172896167502018) (lf 963882476215304232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338135) (lf 6789140486433576091660) (lf 6510338135) (lf 6510338135)) (lf 3359023))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 819738699360550936) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114897932) (lf 819754092523339828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577798375) (lf 130852890460196) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758472331) (lf 900827138327379996) (lf 13758472331) (lf 13758472331)) (node (lf 65424767508503) (lf 810733699129049116) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530389) (lf 8265105225299742343240) (lf 119311307530389) (lf 119311307530389)) (node (lf 958517) (lf 8707610890496253411364) (lf 958517) (lf 958517))) (node (node (lf 30238247673875) (lf 116553870237740) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094074925) (lf 8264952079822667284510) (lf 4094074925) (lf 4094074925)) (node (lf 119311441666201) (lf 9002749773083725561864) (lf 119311441666201) (lf 119311441666201)) (node (lf 3227913) (lf 8560262142076933308496) (lf 3227913) (lf 3227913))) (node (node (lf 237595) (lf 1008918479804039244) (lf 237595) (lf 237595)) (node (lf 963880284776317062) (lf 98960341893164) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 12986944728738600517712) (lf 135249460641806) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059428) (lf 918817892102406168) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 61028331806791) (lf 7896125296833490157620) (lf 61028331806791) (lf 61028331806791)) (node (lf 128108541542600) (lf 118759604551736) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9597722761) (lf 89620801191966) (lf 9597722761) (lf 9597722761)) (node (lf 135801968320663) (lf 1008892084880932892) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 13154607172) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805995245751) (lf 1153030367264423972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171548823) (lf 918841538447507508) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564855) (lf 7896107270340352737310) (lf 1564855) (lf 1564855)) (node (lf 778315) (lf 7674728314962298044424) (lf 778315) (lf 778315)) (lf 3277079)) (node (node (lf 990895282651873428) (lf 702645107840745496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729796874309) (lf 123151745286188) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153045214564909264) (lf 8781397854696597929998) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 83567179005976) (lf 1368227) (lf 1368227)) (node (lf 114912455598217) (lf 100059853537326) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 90170020102166) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205152083657170948) (lf 918817891967852568) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 64324987412501) (lf 8264852999531353325596) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101206733) (lf 8265060179407863906358) (lf 15101206733) (lf 15101206733)) (node (lf 16040960233) (lf 135253218738246) (lf 16040960233) (lf 16040960233))) (node (node (lf 15944596496389) (lf 954870333990141982) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362543145) (lf 86866653413406) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061571222) (lf 6789032397843495747592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693417238545760312) (lf 1153049059096592422) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48929945346069) (lf 5235040320) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926090784102505085681668) (lf 1008905279020367912) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241820701) (lf 6051171644292049518604) (lf 6241820701) (lf 6241820701)) (lf 3309861))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 918817891967942680) (lf 30239724199943) (lf 30239724199943)) (node (lf 1679437) (lf 963880277192015918) (lf 1679437) (lf 1679437)) (node (lf 16443547813) (lf 7231952421693516349462) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 107212853051420) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460773) (lf 963856087935975452) (lf 134702859460773) (lf 134702859460773)) (node (lf 8929188018558074372242) (lf 117653516173376) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153052362330144976) (lf 17181769832) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 99516339658901) (lf 3087368227) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548467) (lf 900806791724908574) (lf 1548467) (lf 1548467)) (node (lf 53332287332377) (lf 108860778528776) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 9002902928456405270596) (lf 3219847) (lf 3219847))) (node (node (lf 119307280507017) (lf 1008916274136809539) (lf 119307280507017) (lf 119307280507017)) (node (lf 8412670172895966150788) (lf 123151745400872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376054815) (lf 8560117989505461846028) (lf 6376054815) (lf 6376054815)) (lf 3309875))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 7822239225953552613400) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323589) (lf 8264961099116549947444) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911047) (lf 101166210285606) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758603405) (lf 89620667285532) (lf 13758603405) (lf 13758603405)) (node (lf 93696104730989123407855638) (lf 7896017197248293535772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 7896161338824648720460) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 7305739405685070168100) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47830433718279) (lf 123151745310764) (lf 47830433718279) (lf 47830433718279)) (node (lf 499757) (lf 819741998834958366) (lf 499757) (lf 499757)) (node (lf 123709622395033) (lf 7674593206973476683784) (lf 123709622395033) (lf 123709622395033)) (node (lf 3195149) (lf 1153052362329145452) (lf 3195149) (lf 3195149))) (node (node (lf 1302683) (lf 117658683621454) (lf 1302683) (lf 1302683)) (node (lf 1646665) (lf 963869282075574316) (lf 1646665) (lf 1646665)) (node (lf 1585320401323098192) (lf 7231862345302922264590) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3473729))) (node (node (node (lf 9597689991) (lf 734172511369134104) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 954846689524039704) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 1008905279020580916) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 134152767569976) (lf 16040943787) (lf 16040943787))) (node (node (lf 1712271) (lf 89620801241118) (lf 1712271) (lf 1712271)) (node (lf 9076653868811560468630) (lf 7896107269240841109532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 14496235547) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805189939383) (lf 9003056033251550101540) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615985488019) (lf 963869287243235380) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047702584) (lf 7896125284738862252062) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810643) (lf 7674737322161552801800) (lf 1810643) (lf 1810643)) (lf 3375389)) (node (node (lf 10551816850382935736334) (lf 7379400274593406222360) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729259970569) (lf 112155421147180) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 1153030365788028942) (lf 1892581) (lf 1892581)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 810731499300421656) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013001) (lf 954863182198259758) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693637) (lf 114359276273686) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268778629) (lf 83568118751256) (lf 10268778629) (lf 10268778629)) (node (lf 64324987297813) (lf 918820090991149084) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206729) (lf 8265096208204882935862) (lf 15101206729) (lf 15101206729)) (node (lf 1958121) (lf 129756331606096) (lf 1958121) (lf 1958121))) (node (node (lf 29139004465157) (lf 10939105320) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416630964) (lf 810734797835304990) (lf 12416630964) (lf 12416630964)) (node (lf 1777753) (lf 6789041405042750504968) (lf 1777753) (lf 1777753)) (node (lf 208914457788476) (lf 8560172056890246201400) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 31337759285257) (lf 117653516083264) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111747322053) (lf 5235015720) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305045) (lf 91268860657676) (lf 15101305045) (lf 15101305045)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 100066766635142) (lf 1008889885857529880) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388872717) (lf 963882476215304238) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944167) (lf 91270471270436) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888523) (lf 810733699330375708) (lf 24740957888523) (lf 24740957888523)) (node (lf 9002857885867424759956) (lf 85766202310684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 1008923970718318656) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 135255903092846) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136316053) (lf 4496818220) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564827) (lf 963857187447619614) (lf 1564827) (lf 1564827)) (node (lf 53332287234073) (lf 134149546344456) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 9002947964452679057476) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007061) (lf 112163272900684) (lf 119309428007061) (lf 119309428007061)) (node (lf 47834057990151) (lf 100059182383148) (lf 47834057990151) (lf 47834057990151)) (node (lf 15101321375) (lf 82472901722126) (lf 15101321375) (lf 15101321375)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786378440740) (lf 83568118726680) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8707854109071898132676) (lf 954862082686713908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15503777959) (lf 129753513033766) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863536647) (lf 954848888547205148) (lf 43433863536647) (lf 43433863536647)) (node (lf 101717107957911) (lf 7527091322972686172188) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 1008922871206674510) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 1153022670682914852) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47830836371463) (lf 112163272884270) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564735) (lf 900806791725056030) (lf 1564735) (lf 1564735)) (node (lf 977398781112287384) (lf 1153012773199069192) (lf 977398781112287384) (lf 977398781112287384)) (lf 3244303)) (node (node (lf 33537050976269) (lf 963886874261880899) (lf 33537050976269) (lf 33537050976269)) (node (lf 40136939708425) (lf 100060793061420) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709890961617) (lf 8707601871202370748430) (lf 123709890961617) (lf 123709890961617)) (lf 3178821))) (node (node (node (lf 10134610055) (lf 711652308504789016) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 8265105198911463276568) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 918834384642506806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693645) (lf 114362363281476) (lf 7315693645) (lf 7315693645))) (node (node (lf 114358739894408) (lf 819741998096760862) (lf 114358739894408) (lf 114358739894408)) (node (lf 35737953558569) (lf 7896125283639350624284) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038939215151126) (lf 16375832692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913337) (lf 9076870031144286797860) (lf 7986913337) (lf 7986913337))) (node (node (lf 118208171532423) (lf 100060793167926) (lf 118208171532423) (lf 118208171532423)) (node (lf 1597507) (lf 7896161313535881281566) (lf 1597507) (lf 1597507)) (node (lf 1827019) (lf 7969930263337716285448) (lf 1827019) (lf 1827019)) (lf 3490077)) (node (node (lf 122606218043535) (lf 7895909108658213191704) (lf 122606218043535) (lf 122606218043535)) (node (lf 57730333745161) (lf 117653516173356) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876131) (lf 1153052356020912142) (lf 1876131) (lf 1876131)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 98967120789636) (lf 83568118562840) (lf 98967120789636) (lf 98967120789636)) (node (lf 8560262142083443769480) (lf 112155286831150) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6778560549) (lf 135249997512726) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803497552822404) (lf 954870333587488792) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716973740197) (lf 85764994334748) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718232147) (lf 954873077803057216) (lf 7718232147) (lf 7718232147)) (node (lf 1941737) (lf 127557845188696) (lf 1941737) (lf 1941737))) (node (node (lf 83418980840614172431630340) (lf 109962102112296) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516157) (lf 918821190502809630) (lf 516157) (lf 516157)) (node (lf 48934106603545) (lf 7674512142180183867400) (lf 48934106603545) (lf 48934106603545)) (node (lf 140753999085758) (lf 1153035866164822072) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10330428896601853558792) (lf 918844280247222339) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 117111478853765) (lf 954873077803057192) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832803997) (lf 127552744914956) (lf 14832803997) (lf 14832803997)) (lf 3375405))) (node (node (node (lf 2483200005) (lf 3342697) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 7527082313574408159256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344237589254090412032012) (lf 123151745400878) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927719) (lf 114360215797796) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 878301993364799516) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 954848888547033116) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 954873077803106376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958579) (lf 6789149506826970382372) (lf 958579) (lf 958579))) (node (node (lf 117110136283269) (lf 112163272884268) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575925) (lf 7379508364282998194206) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764553) (lf 6789140484234552836104) (lf 119311441764553) (lf 119311441764553)) (node (lf 3514795) (lf 8560226107782356140102) (lf 3514795) (lf 3514795))) (node (node (lf 972878684850667668) (lf 963882476215304259) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 127008023060679) (lf 116553870065708) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843297) (lf 101164599672846) (lf 1843297) (lf 1843297)) (lf 3391803))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 128654337392778) (lf 7527172385566955733016) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707854107422429315212) (lf 7822320306140008218676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047028777) (lf 17181229094) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961593105863866925062) (lf 963877533110681628) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101717107859607) (lf 918820090991345692) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 747682759421771784) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798647) (lf 9076680879959936892964) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615582834835) (lf 123151745310766) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309039) (lf 963857187447767070) (lf 4228309039) (lf 4228309039)) (node (lf 761939) (lf 8560117987306438590472) (lf 761939) (lf 761939)) (lf 3277077)) (node (node (lf 10478164998020038606860) (lf 1008923970718318659) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57730333745223) (lf 112155286831148) (lf 57730333745223) (lf 57730333745223)) (node (lf 9445746397716005191888) (lf 6789149494732342476814) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 810731499300347928) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 6641539521041959993372) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 7527172402059630149686) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726093) (lf 134153572876356) (lf 15906726093) (lf 15906726093))) (node (node (lf 5570207763) (lf 900827138461597726) (lf 5570207763) (lf 5570207763)) (node (lf 3825655849) (lf 1008892084881047580) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748167) (lf 747687708499165220) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852597305) (lf 8707691956389057855526) (lf 7852597305) (lf 7852597305))) (node (node (lf 7895918115861830975622) (lf 1008906378532118582) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 680003) (lf 117653515894824) (lf 680003) (lf 680003)) (node (lf 999920077649821850) (lf 8560262102494514708488) (lf 999920077649821850) (lf 999920077649821850)) (lf 3440927)) (node (node (lf 999903581552459918) (lf 711652308303462424) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 119310502125765) (lf 1008923970718318636) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892515) (lf 101165002326036) (lf 1892515) (lf 1892515)) (lf 3277139))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (node (lf 352291) (lf 7895918115857467949080) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 954862082686615598) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990819) (lf 7305649324896429572116) (lf 1990819) (lf 1990819))) (node (node (lf 9740205152082650513412) (lf 83567380529176) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8929043885775664726162) (lf 711654508266242076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513262256791060552) (lf 918834384776822838) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1648378493627318350) (lf 127556637229126) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 7748434236364146507923) (lf 107212987547678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 810734797835272222) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 1098987168514752539) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862694456) (lf 1153035864956862502) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1253401) (lf 112155286855744) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 123151745138728) (lf 1613893) (lf 1613893)) (node (lf 6510321693) (lf 1153051256106614792) (lf 6510321693) (lf 6510321693)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 819738698689396760) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 918844280247222318) (lf 13758980235) (lf 13758980235)) (node (lf 15906676933) (lf 8707601875600417259542) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 734173611149213724) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 918820090991181852) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 963882476215304256) (lf 14295916691) (lf 14295916691)) (node (lf 2105577) (lf 130857453863016) (lf 2105577) (lf 2105577))) (node (node (lf 117108525670547) (lf 123156241842216) (lf 117108525670547) (lf 117108525670547)) (node (lf 417835) (lf 810734797835321374) (lf 417835) (lf 417835)) (node (lf 5973401625) (lf 91268592222216) (lf 5973401625) (lf 5973401625)) (node (lf 3162371) (lf 7674737355146901635140) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 954873085252239432) (lf 101715094462613) (lf 101715094462613)) (node (lf 7822338331541218279556) (lf 1008918473160097832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338127) (lf 7305649320498383061004) (lf 6510338127) (lf 6510338127)) (lf 3457327))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999399) (lf 7379517368183718068248) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724082885) (lf 7379517383576880857140) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 134151425392676) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093899) (lf 918823944650850332) (lf 112710479093899) (lf 112710479093899)) (node (lf 34638307581975) (lf 7527082315773431414812) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 954875276826361932) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852433461) (lf 9002758795676143108132) (lf 7852433461) (lf 7852433461))) (node (node (lf 30238650343447) (lf 116561319460908) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 819741997895434270) (lf 4094074909) (lf 4094074909)) (node (lf 123709622493385) (lf 1153011673687425032) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 9002983999846767853648) (lf 3293449) (lf 3293449))) (node (node (lf 253979) (lf 116553870327843) (lf 253979) (lf 253979)) (node (lf 1035937878814244998) (lf 900818886352863276) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1585320401457348696) (lf 17181032462) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375425))) (node (node (node (lf 2617434119) (lf 89620398759960) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 7822338305145354944536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535523106831) (lf 8265060178308352278580) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449976939) (lf 127555697705016) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171597) (lf 107212987236382) (lf 1171597) (lf 1171597)) (node (lf 7010591510958326464662) (lf 7527172387765978988572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 13288128539) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781975) (lf 8560262117887677497380) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615582834823) (lf 107214463942708) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564831) (lf 8265042151815214858270) (lf 1564831) (lf 1564831)) (node (lf 778267) (lf 7969876220142187741192) (lf 778267) (lf 778267)) (lf 3408153)) (node (node (lf 990895282651873420) (lf 6641530511643681980440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535120437257) (lf 109956397858860) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153045214430691536) (lf 8560117990604973473806) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 900803493189976088) (lf 1400995) (lf 1400995)) (node (lf 128107668906181) (lf 900819985864507438) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 91269531746326) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268778631) (lf 918823944382414872) (lf 10268778631) (lf 10268778631)) (node (lf 31339638464533) (lf 85764860084252) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 954863182198456374) (lf 15101206733) (lf 15101206733)) (node (lf 17248936173) (lf 17181491270) (lf 17248936173) (lf 17248936173))) (node (node (lf 29139004497941) (lf 963857187447791646) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543129) (lf 954849988058611742) (lf 4362543129) (lf 4362543129)) (node (lf 9076770979996205891734) (lf 78074452492296) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208914994790492) (lf 1153051258119880742) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 31337759301641) (lf 13086867520) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681079912863791333380) (lf 100059853537320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 761933) (lf 1152999579327774732) (lf 761933) (lf 761933)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 83568118579224) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 1008916274136809518) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369543845) (lf 7674674279463350894614) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 89620667023388) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 1008892084880769052) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 123151745400896) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 130857722298476) (lf 1990771) (lf 1990771))) (node (node (lf 117108525703317) (lf 10939121708) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548459) (lf 918821190502826014) (lf 1548459) (lf 1548459)) (node (lf 5973385289) (lf 114358336749576) (lf 5973385289) (lf 5973385289)) (node (lf 3260675) (lf 1153030369411907652) (lf 3260675) (lf 3260675))) (node (node (lf 119309428007063) (lf 1008916280780783688) (lf 119309428007063) (lf 119309428007063)) (node (lf 1630279) (lf 1008922871206674472) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 1153022669072302092) (lf 6375989279) (lf 6375989279)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 8264961083723387158552) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724033677) (lf 900818886352961588) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911015) (lf 114360350015526) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 85767142006812) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104703966975552176150) (lf 8264952078723155656732) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311307415701) (lf 8265096220299510841420) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706416615636) (lf 8560118002699601379364) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 47832447000599) (lf 123158389325868) (lf 47832447000599) (lf 47832447000599)) (node (lf 499741) (lf 7822239229252087496734) (lf 499741) (lf 499741)) (node (lf 1008925627905638600) (lf 7969741112153366380552) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3244301)) (node (node (lf 1269907) (lf 117653516173379) (lf 1269907) (lf 1269907)) (node (lf 44535120453701) (lf 1008905279020367916) (lf 44535120453701) (lf 44535120453701)) (node (lf 123710025179345) (lf 7305649321597894688782) (lf 123710025179345) (lf 123710025179345)) (lf 3506497))) (node (node (node (lf 10134560903) (lf 702645109250031640) (lf 10134560903) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 963853888912998424) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100949364644900102929465414) (lf 7896161325630509187124) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 135252279214136) (lf 1941613) (lf 1941613))) (node (node (lf 1155209) (lf 810737553727979550) (lf 1155209) (lf 1155209)) (node (lf 1515577) (lf 8265042150715703230492) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 14496784472) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 1153049058962374692) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171532435) (lf 963869282075697204) (lf 118208171532435) (lf 118208171532435)) (node (lf 175926223028284) (lf 8265060166213724373022) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810635) (lf 7969885227341442498568) (lf 1810635) (lf 1810635)) (lf 3391773)) (node (node (lf 10551960982613777399830) (lf 7526974227183351070744) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57730333810761) (lf 954875276826345516) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925349) (lf 1153035863346249742) (lf 1925349) (lf 1925349)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 819738698689380376) (lf 55528357437477) (lf 55528357437477)) (node (lf 8560262142083443769540) (lf 963870381587218478) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693605) (lf 118757322850326) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490004101) (lf 107212584894488) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593337380) (lf 954848888546983964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712329) (lf 8265105215404137693238) (lf 1712329) (lf 1712329)) (node (lf 2105583) (lf 134154378182736) (lf 2105583) (lf 2105583))) (node (node (lf 46731190509573) (lf 10939121704) (lf 46731190509573) (lf 46731190509573)) (node (lf 101717040857240) (lf 819741997224263710) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287348821) (lf 8559928836122088685576) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711431637323710524) (lf 7674737348549831868472) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 48929945329673) (lf 123151745310784) (lf 48929945329673) (lf 48929945329673)) (node (lf 125907840344261) (lf 116553870213160) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305037) (lf 101164465455116) (lf 15101305037) (lf 15101305037)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 126456052375714) (lf 6715425574329711493144) (lf 126456052375714) (lf 126456052375714)) (node (lf 59928820162573) (lf 1008918473160097838) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274567) (lf 101166076067876) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143932939) (lf 878300893853155356) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002839869819446395028) (lf 900805692213280796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 918844280381472840) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 135256305746036) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 13086752812) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466539) (lf 1008893184392413214) (lf 1466539) (lf 1466539)) (node (lf 6510288921) (lf 135249057988616) (lf 6510288921) (lf 6510288921)) (node (lf 3416479) (lf 8560262135479863541828) (lf 3416479) (lf 3416479))) (node (node (lf 119309428007049) (lf 954875282128011340) (lf 119309428007049) (lf 119309428007049)) (node (lf 98530627489893313900199942) (lf 4295344172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1827031) (lf 6051207674188580175886) (lf 1827031) (lf 1827031)) (lf 3506487))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440712) (lf 954846689523925016) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8117504253868195217548) (lf 963869282075672628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870068535266164902) (lf 130853024677926) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863667727) (lf 954870333855924252) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669491) (lf 819740899323330588) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 1008923970718318670) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705476960436) (lf 7305793448880598712356) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 47832447049751) (lf 10939383854) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 918821190502973470) (lf 4362592311) (lf 4362592311)) (node (lf 1008925627905540248) (lf 7231952413996934955016) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3490067)) (node (node (lf 51129237020685) (lf 1008922871206674467) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933703852103) (lf 954863182198259756) (lf 48933703852103) (lf 48933703852103)) (node (lf 141302345474265) (lf 8781388847497343172622) (lf 141302345474265) (lf 141302345474265)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 89620398571544) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 711654505716105244) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 100060793143350) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 118760409858116) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 878301993499017246) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 8265060165114212745244) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511405016791359471638) (lf 16509747227) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986815065) (lf 1153052357497307172) (lf 7986815065) (lf 7986815065))) (node (node (lf 118209782210711) (lf 107214598160438) (lf 118209782210711) (lf 118209782210711)) (node (lf 565315) (lf 8265096195010743402526) (lf 565315) (lf 565315)) (node (lf 1826971) (lf 8560226073697495678984) (lf 1826971) (lf 1826971)) (lf 3522845)) (node (node (lf 855771350710796430) (lf 711652306961285144) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 99135754527527676485877828) (lf 123151745400876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925351) (lf 82473304375316) (lf 1925351) (lf 1925351)) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 125356406513826) (lf 954846689523761176) (lf 125356406513826) (lf 125356406513826)) (node (lf 8560262142083443753096) (lf 5235015726) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443580645) (lf 6125057705276382412822) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 963859940656201752) (lf 1138699) (lf 1138699)) (node (lf 134702322573477) (lf 810733698323677212) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839151123) (lf 963880277192015936) (lf 5839151123) (lf 5839151123)) (node (lf 17248919761) (lf 134154915053656) (lf 17248919761) (lf 17248919761))) (node (node (lf 86321931657363) (lf 109955995164712) (lf 86321931657363) (lf 86321931657363)) (node (lf 499763) (lf 86866653446174) (lf 499763) (lf 499763)) (node (lf 53332287348809) (lf 6124994647185017716744) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753998954686) (lf 8707908139066776682552) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 10330573028832560988180) (lf 918844288233209928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 125908377247941) (lf 963880277192015912) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832738461) (lf 129751768203276) (lf 14832738461) (lf 14832738461)) (lf 3391789))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 810731501045317656) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827885064449117683724) (lf 963886874261880878) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986798663) (lf 118758262374436) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887797112474035109892) (lf 85766403784732) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339772796967) (lf 963856087935991836) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726246480931749908) (lf 963880277192065096) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679253) (lf 7305658340891777351716) (lf 7852679253) (lf 7852679253))) (node (node (lf 7822122132367603810436) (lf 10939383852) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575917) (lf 7527082316872943042590) (lf 4362575917) (lf 4362575917)) (node (lf 119311441764505) (lf 7969732104954111623176) (lf 119311441764505) (lf 119311441764505)) (node (lf 3547567) (lf 9002947965552190685254) (lf 3547567) (lf 3547567))) (node (node (lf 7969822186296669536392) (lf 963882483530252364) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 118210990497927) (lf 117653515911212) (lf 118210990497927) (lf 118210990497927)) (node (lf 53332690018385) (lf 114358739402766) (lf 53332690018385) (lf 53332690018385)) (lf 3440955))) (node (node (node (lf 4764803079) (lf 3473789) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 900803493592891416) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 8265042163909842763828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282128667113555558440) (lf 107764488110136) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671480971) (lf 1008895937198424092) (lf 10671480971) (lf 10671480971)) (node (lf 135802102669479) (lf 85767141982236) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 1044920334828765192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 7969885242734605287460) (lf 7986667575) (lf 7986667575))) (node (node (lf 118207768879251) (lf 98960543318068) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228309023) (lf 1008893184392560670) (lf 4228309023) (lf 4228309023)) (node (lf 761931) (lf 8707691939896383438856) (lf 761931) (lf 761931)) (lf 3326229)) (node (node (lf 85837127663780156267462668) (lf 1008923977362178134) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166964745) (lf 5235015724) (lf 48933166964745) (lf 48933166964745)) (node (lf 1013431976714764496) (lf 7305658328797149446158) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 810737553325326360) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 6715326497336932417564) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 900819986267308086) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676941) (lf 135253084520516) (lf 15906676941) (lf 15906676941))) (node (node (lf 82814444134824463330082835) (lf 918821190502735902) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825655833) (lf 7896161312436369653788) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881991) (lf 891802890870751259) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852466233) (lf 1153022670817132582) (lf 7852466233) (lf 7852466233))) (node (node (lf 7896026205551489900690) (lf 1008913531129298998) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1614019) (lf 123151745122344) (lf 1614019) (lf 1614019)) (node (lf 1810525) (lf 8707908112678497615880) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 8191210140077751713934) (lf 7379409281792660979736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147973) (lf 819754091852234798) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990891) (lf 114359142055956) (lf 1990891) (lf 1990891)) (lf 3342675))))) (node (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 417827) (lf 8264852997332330070040) (lf 417827) (lf 417827)) (node (lf 119311039013061) (lf 963869282075574318) (lf 119311039013061) (lf 119311039013061)) (node (lf 8929278100447367282850) (lf 7674674278363839266836) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869319544422404) (lf 900803493190197272) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1482805) (lf 7822131141761518780444) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 7822338321638029361206) (lf 14027432137) (lf 14027432137)) (node (lf 1958123) (lf 129755660517446) (lf 1958123) (lf 1958123))) (node (node (lf 1220629) (lf 954852741804097566) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 86865713889310) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 140750776483867) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872483031964266987576) (lf 8560262118987189125158) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 13745439023113) (lf 112163272884288) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 918833285130780712) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 1153052355618258952) (lf 6241820749) (lf 6241820749)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 83567179055128) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772246155) (lf 109956397858862) (lf 15772246155) (lf 15772246155)) (node (lf 15906676901) (lf 8781388851895389683734) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 711654507528044572) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 85767141818396) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 1008918473160097856) (lf 16309215443) (lf 16309215443)) (node (lf 1908945) (lf 134155988795496) (lf 1908945) (lf 1908945))) (node (node (lf 117110136283283) (lf 123151745310760) (lf 117110136283283) (lf 117110136283283)) (node (lf 11584834534455200006170) (lf 819741997224280094) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332287332425) (lf 101164197019656) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 7969885260326791331908) (lf 3187075) (lf 3187075))) (node (node (lf 119307280507029) (lf 963880277192015939) (lf 119307280507029) (lf 119307280507029)) (node (lf 8412634141899923931268) (lf 116553870327848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338079) (lf 9076536751577721241612) (lf 6510338079) (lf 6510338079)) (lf 3506479))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 7527091320773662916632) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 7527091336166825705524) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257831) (lf 135250937036836) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246853) (lf 918820090991370268) (lf 10537246853) (lf 10537246853)) (node (lf 93694038668630720082395158) (lf 810733700068573212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007239381) (lf 963882476215320652) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852433461) (lf 9076545771971115532324) (lf 7852433461) (lf 7852433461))) (node (node (lf 47830836387863) (lf 117653516083244) (lf 47830836387863) (lf 47830836387863)) (node (lf 499765) (lf 7379517371482252951582) (lf 499765) (lf 499765)) (node (lf 123709622493337) (lf 6789149491433807593480) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326217) (lf 1153051260938453072) (lf 3326217) (lf 3326217))) (node (node (lf 221203) (lf 116553870327875) (lf 221203) (lf 221203)) (node (lf 8486466154191170060422) (lf 98961281417260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1585320401457348688) (lf 6125057700878335901710) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408193))) (node (node (node (lf 4764917767) (lf 89620801413150) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 7896125281440327368728) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232238784527) (lf 954862082686828596) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906726091) (lf 129754720993336) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026924173) (lf 89620801224734) (lf 14026924173) (lf 14026924173)) (node (lf 9076653869361651925158) (lf 900805692616146972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 13288824902) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 8707908128071660404772) (lf 16577781943) (lf 16577781943))) (node (node (lf 118207768879239) (lf 954862087988478004) (lf 118207768879239) (lf 118207768879239)) (node (lf 1441187619047702584) (lf 918821190637289502) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12765570287955020955674) (lf 8560172030501967134728) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3424537)) (node (node (lf 8117414155484147122316) (lf 6715317487938654404632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333745221) (lf 954873077803057196) (lf 57730333745221) (lf 57730333745221)) (node (lf 843877) (lf 9002839848374808018958) (lf 843877) (lf 843877)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 1008889885857480728) (lf 1466531) (lf 1466531)) (node (lf 119310502109321) (lf 918834384642424878) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258149) (lf 101165136543766) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490004103) (lf 918817891968114712) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864357) (lf 85764994301980) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712333) (lf 1008906378532208694) (lf 1712333) (lf 1712333)) (node (lf 1958125) (lf 118761215164496) (lf 1958125) (lf 1958125))) (node (node (lf 46731190542357) (lf 1008893184392585246) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 1008893184392364062) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061472918) (lf 6051171642093026263048) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 208914994790460) (lf 1153052357631524902) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 48929945346057) (lf 116553870237760) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681115941660810297348) (lf 1008906378532012072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241755165) (lf 6051207673089068548108) (lf 6241755165) (lf 6241755165)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 954846689523777560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710733) (lf 112155421147182) (lf 59928551710733) (lf 59928551710733)) (node (lf 9003074085041038983332) (lf 9076626829067826954262) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7453250302387237781643) (lf 107212853067804) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 810733698323693596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 963886874261880896) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 134156257230956) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190661) (lf 98960543219756) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564851) (lf 86866653462558) (lf 1564851) (lf 1564851)) (node (lf 5973385241) (lf 118756383326216) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 8560226106682844512324) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 112155421147171) (lf 101715094446217) (lf 101715094446217)) (node (lf 47834058006599) (lf 1008923970718318632) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101321431) (lf 1153035863212032012) (lf 15101321431) (lf 15101321431)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 900803493190172696) (lf 57728185999369) (lf 57728185999369)) (node (lf 121509793800333) (lf 918833285130879028) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781959) (lf 118758396592166) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095354028164) (lf 107212853329948) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407757334) (lf 819740898383806492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 8265105227498765598796) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706416615604) (lf 8707691955289546227748) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 30238650327059) (lf 98959536537635) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685058205) (lf 7896026205547059920926) (lf 12685058205) (lf 12685058205)) (node (lf 8265118743802991411352) (lf 8560036922513145774088) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3162383)) (node (node (lf 1269899) (lf 117660831105102) (lf 1269899) (lf 1269899)) (node (lf 48933166964805) (lf 100059853537324) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345490649) (lf 7969732108252646506510) (lf 141302345490649) (lf 141302345490649)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 878287699444989976) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 7896161310237346398232) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100948774286038799349235726) (lf 8265096207105371308084) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742797) (lf 17181376568) (lf 7315742797) (lf 7315742797))) (node (node (lf 1712269) (lf 810734798842003486) (lf 1712269) (lf 1712269)) (node (lf 35737953558581) (lf 918820091125661724) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151174) (lf 15570526312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913385) (lf 8781713118765142343716) (lf 7986913385) (lf 7986913385))) (node (node (lf 118209782145171) (lf 1008905279020490804) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028280) (lf 954849988058923038) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810587) (lf 8560181037701221892104) (lf 1810587) (lf 1810587)) (lf 3440925)) (node (node (lf 10551960982613777399822) (lf 702645109988229144) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933703852041) (lf 963882476215304236) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990885) (lf 8707908115977032499214) (lf 1990885) (lf 1990885)) (lf 3490125)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 83567179038744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7969930299079227113608) (lf 1008906378532012078) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564549) (lf 127553416003606) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370117) (lf 954852741401444376) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593337364) (lf 963856087935942684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843409) (lf 918844280247222336) (lf 1843409) (lf 1843409)) (node (lf 1958097) (lf 135253889826896) (lf 1958097) (lf 1958097))) (node (node (lf 46732801187861) (lf 107214597963816) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416630936) (lf 86865713922078) (lf 12416630936) (lf 12416630936)) (node (lf 48934106603593) (lf 8707502788712033533960) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249001695) (lf 8560181064089500958776) (lf 17249001695) (lf 17249001695))) (node (node (lf 48932092846101) (lf 123158389325888) (lf 48932092846101) (lf 48932092846101)) (node (lf 112713432342661) (lf 117653516058664) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101304989) (lf 107761535320076) (lf 15101304989) (lf 15101304989)) (lf 3375401))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 126455045701766) (lf 810731500105793560) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928551661581) (lf 116553870327854) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274535) (lf 107763145932836) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957888517) (lf 819744752848519196) (lf 24740957888517) (lf 24740957888517)) (node (lf 9002857884217955877012) (lf 918820090991198236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 7822338331533634011208) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1108019665060905138) (lf 17181868148) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 117108525670533) (lf 109964249595948) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295240175770) (lf 6715425577628246376478) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 5973286937) (lf 17180983304) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 9002983993249698086980) (lf 3449251) (lf 3449251))) (node (node (lf 828746454143238280) (lf 954875276826345539) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 98531217785703672605851654) (lf 112155286683692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967038111) (lf 90169483231246) (lf 14967038111) (lf 14967038111)) (lf 3522871))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 963853888912883736) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1008905279020466228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 134151559610406) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879698046982) (lf 963859940924637212) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015777091751) (lf 8264961085922410414108) (lf 105015777091751) (lf 105015777091751)) (node (lf 8117540287063797563540) (lf 8265105231896812109908) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 7969876235535350530084) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 116553870065699) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592303) (lf 86866653610014) (lf 4362592303) (lf 4362592303)) (node (lf 1008925627771322520) (lf 7305739390291907379208) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3178773)) (node (node (lf 10478020865789331144716) (lf 1008922871206674499) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729796874311) (lf 1008906378532012076) (lf 57729796874311) (lf 57729796874311)) (node (lf 141302345474257) (lf 9076536752677232869390) (lf 141302345474257) (lf 141302345474257)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 83567380365336) (lf 13355835527) (lf 13355835527)) (node (lf 3691405331) (lf 711654505984540700) (lf 3691405331) (lf 3691405331)) (node (lf 44535523156041) (lf 954863182198341686) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315497005) (lf 127556503011396) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 86865713848350) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 954848888547295260) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215052822) (lf 16510050422) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986815033) (lf 7674674288259443916838) (lf 7986815033) (lf 7986815033))) (node (node (lf 118209782145159) (lf 954863187500105782) (lf 118209782145159) (lf 118209782145159)) (node (lf 581699) (lf 8265105202209998159902) (lf 581699) (lf 581699)) (node (lf 1728715) (lf 8707800026287440527368) (lf 1728715) (lf 1728715)) (lf 3359007)) (node (node (lf 999886538786652302) (lf 711652307095502872) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 99135164195684672269221896) (lf 963886874261880876) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990887) (lf 7674521155976508391444) (lf 1990887) (lf 1990887)) (lf 3211601)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 963853888912719896) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 116553870213166) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 7231862349700968775702) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 963853888912908312) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 819740897712635932) (lf 103916265447589) (lf 103916265447589)) (node (lf 102158438002440724053245970) (lf 1008916274136809536) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105581) (lf 135254426697816) (lf 2105581) (lf 2105581))) (node (node (lf 99516071190675) (lf 112161125400616) (lf 99516071190675) (lf 99516071190675)) (node (lf 499739) (lf 954849988058644510) (lf 499739) (lf 499739)) (node (lf 6510288983) (lf 7305586267904576503816) (lf 6510288983) (lf 6510288983)) (node (lf 140753462083774) (lf 1153049060304551992) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 10330573028832560988168) (lf 109956397858851) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111747289221) (lf 1008916274136809512) (lf 117111747289221) (lf 117111747289221)) (node (lf 1008927826794610844) (lf 130851279847436) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3457325))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 7822230218754297856024) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 1008922871206674478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 6912794663) (lf 127554355527716) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797121270128132100) (lf 107212853215260) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638441930791) (lf 1008892084880785436) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530437) (lf 1008916274136858696) (lf 119311307530437) (lf 119311307530437)) (node (lf 958565) (lf 7969741127546529169444) (lf 958565) (lf 958565))) (node (node (lf 7822230218758660702340) (lf 5235040300) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575901) (lf 810734799580200990) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509769) (lf 8560027915313891016712) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178761) (lf 8560262136579375169606) (lf 3178761) (lf 3178761))) (node (node (lf 972878684850667656) (lf 1008918477656555596) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 127008023044231) (lf 123151745138732) (lf 127008023044231) (lf 127008023044231)) (node (lf 53332555800657) (lf 127552879132686) (lf 53332555800657) (lf 53332555800657)) (lf 3473723))) (node (node (node (lf 1543626759) (lf 3506557) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 7896107267041817853976) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139599) (lf 918833285265195060) (lf 44535523139599) (lf 44535523139599)) (node (lf 15638257865) (lf 108863999754296) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480967) (lf 1008892084880957468) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669463) (lf 954848888547180572) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834291348) (lf 9932333076) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880279) (lf 8560181053094384680996) (lf 16577880279) (lf 16577880279))) (node (node (lf 87421443301511) (lf 107214463828020) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228243487) (lf 900806792127774750) (lf 4228243487) (lf 4228243487)) (node (lf 761883) (lf 1153022668803866632) (lf 761883) (lf 761883)) (lf 3162391)) (node (node (lf 846763051944411276) (lf 5829873772398985314328) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729259986953) (lf 116553870213164) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153045214564942040) (lf 7674593210272011567118) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211591))) (node (node (node (lf 1122313) (lf 810731500307120152) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 711654507326717980) (lf 16308936883) (lf 16308936883)) (node (lf 12396644407632502292552) (lf 7822320307239519846454) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 130307833233612) (lf 17181474884) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10134659219) (lf 918821190502998046) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 8265096193911231774748) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415303) (lf 1044925283906158628) (lf 135804250415303) (lf 135804250415303)) (node (lf 7047159865) (lf 8707800042780114944038) (lf 7047159865) (lf 7047159865))) (node (node (lf 7896026202252887867526) (lf 109955995164736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630403) (lf 98959536537640) (lf 1630403) (lf 1630403)) (node (lf 6510321749) (lf 8781695088973470040072) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 1335331) (lf 7526983234382605828120) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 98960341893166) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925315) (lf 118757188632596) (lf 1925315) (lf 1925315)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p26245 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xee2834c5671017202c42688169f1b0b6c7c65067815215ea359c0771f31022e359862901154136328904ca027404c3a3415781ee062c0ab5061835e4182261c4c30af514161bf807b0a0a0f1a832c59909b10f16322837f00e20f123a7c8510e9d418e00f80e0a0c3010c04d4fff8c3e3ffa82fc59320bb1c8c2d885e09fff13347ff47b990c61ee4193505788d6415c82d505989ce416282dc63908d60eda82cc377048618fc82c82c18582412a202c37f0c8a10141e244df84163e3226dc4db0ad6137a1d4c37d075141663f283b8a0af036c3a987e0a0ab166c0f0504f8822413a3afc8510ebd113e1be804d089d19e63328678a0a71a943498fdaa07703dc0ab47e5a0761f92227c451074d111e22784470af520be429882f0bd108e61058238a0a319141fe904f8c3e198a045c4d3054e1b4a044c0890002022a826c2dd0471411e1ba8033071d3ffe1be90468fab3ffc3ea450f8066143a823c051208d412e101863f04613f0e3238fc2a0930d942dc871ca08f10341d450458fca40ec117504386ca41062dc81f8a07f003400e862909960ea241dc7470f8620ec32e503d9f1e1f7a81dc81d0f2540e62b98452a06f3fac41a450f86ea185c257838e8a1b14342b8850ea06b01f47d350338a7a40c6250850aa05f1acc31486069fe718a42658ff28f9f0df43e7502d8c7a13b41dc4745903a1d12815c1ab00da026a814c64f00e20f1a813c61d0cc53f961008fe48f231e443a9c8470ea540961018243045e400c04343c186fe0f023b1c8430ec50ae603b83c4856b0ae419582b4a047164c2d785dc9f1b01f47c65021825a166c26c4e6389fe0f026ffc34106962f0a6fdc3630e3906060c08dfb032a398a0c0c193033237fa0bec181003205f270ace15204238fc1248e64a04309341278e349c2b34c4693824b1a45383e104804b043537d61ac85a70ab906460c88dff1cc6062470a41919c1e37ec0c88df49c1f065c0c58e0e8dab164c2a285dc8da31b542f786d0a03f21743cfc8450f3d407612c8270844718b411144c5898a15ea80dc6b30d9d0b6635986290d9d0b5616c82d5066d40662d885dca02f03fc0bd50158e46178a809c7c31075085e100803704be085a808c1390565040e0e581030af517961be85930b2a0eaa2f1c5e50ad2178a3d9c84d0f6507960e481e4a01f16cc2ee500d89461ada7fcc05d1ff1402e00d8606a01318fc1dbc377076d401e1bb806907714016028813ca0071e3439f5001810a1e163c28fff90a61d027fec78d10693fee7f587f49ff30ddc1db80850fbb1f74428873e97131b0c3608b889fef12dc7fac85b100721344014ff386fa103c02383a89fe30bf41868c7090af002c3c188510e491cd642b8735104217127f7c35706d53fb619f836a9097216c38287378e6e212a1c6c37507193fae42887dc9fd3080410b4fe786ea18341f1838c9fcb0a34307803b04313f8e07f813c9fc30d940fc4fdf8842160421d4fdd82c616dc0fe4fdb8b720d9438f482d86c220b22aec55d0b893f662cc839308a93f5e2da86e90e393f560e2835d028a07b27e9c1c506be03540f74fb786ae3eda7e8c34b0cee1c4a7e7c5c70abb0db4221c82710521f320fcc1cb03f110f621e855d0885149e2bf85270b813f36279877b9f0a1dea003c1c30b8a12cc0ec4003800e000c21980bc9f970824022862b054a08827e4c05107491cae3a0872980161cac3944fc78cd210a21e4c07b07911d9e426876687930dfc282864f07913f1630f83a29f87082c16d82389f83183c10b4fbf86c61c6a7dec20b0c8e08da7ddc59908b13ee613d82e6827f014409f4fb786820db27dac3f91f553ece250857a9f630ff43ae475990a61d6241fc851107d3ebe3168053074d1f6e40e87da9f5b214c3c2475d8c8a3eaa399c7330eb93e1e01480af839e02ba3bbcf870eed0f0e1bf83c29f570dfc1e24fa786fe3e9a7d4c01f03053e8e7d18776847708ec32686510e413e9e32983c49f4b194411c417981fe05e23f8c5a50b0a11bc2e387f11f47218c40f4fa1826e04940144f9f824204c401441e38b36078a7cec59909ad3e6e3278f9986fe0f227cbc37f0ca60f227cac4a109b91d36423874c9f27218c3f8475b90861d6a41ec84710793e4635986cc9f1f214c3ea4f8d8ca608e2403c863100d1fce3b688208e731ce43f9479d90b21e727c5cf5510413e264038f8790c62152407c829101d3e1639b880a8f6b203c41487b49f071f5442988369f031b0c1a387109eff084c71a4f7d8e76217a7bdcf551eef0d147bb4f79841a083c19b4f778b221b0c3884f758f8e1db642c876c9ee73d941b44103820607e27b8c381070615ea7b7c519093212ea7b6c49909e53dae17d8e629ed3041c35c84d89ecf070c2c881d88e1f0c0c36183690e1e3d967aa87c69ec70d3c09583709ec307940f0834f027d3d7e1ab835518193d762c887109eb704cc0e0482d839605840fc47cf8c520ea23c6c8510f191cf639e87ce8e4f1c9c41685e88f4b21143d247a390c61e8a7acc0ff005107ee0e581fa9eaf128426c4f5590b2215a7a9c7c50eff218c3bb477390521dfa39dc73b0ee5078e0e4812d03c53d462fe85f5039607e40b181610dd90dc60e481e286df0dc418d836e9e9f070c2c2833f03b13d360e285a706b207b22e5c42308a517262e585590b91) (q (ReplayFast.packedGroup 6 0x11c30f83a684cf03b4133473184fa0412233c281020907562f381d484cf36dc6c88e3b0006099c23381b11062179c71b8e0b013e00e4219908d06ea017c65e899f1342268c049808d08be2d7c0a88e390e4a1cc43e987e7005520c62f387cf9c720f3471b446784ce000c71d88470f9e362c6e58db51b9e20c46e6806709ce388c6e88e3b108e119a711c0390c6a40b442cd03d077120c6038883110b2374270fc4d71c0b15dc22a4dd78b7207da6d2c5730bb933f6037884c996b363c7118e211c3e18d42328063007241f481647cf8bce38ec13388470f9d218e3fc87d6908f211c0388831208a3b5c1f18ee484cf099c6db44679b9e000c6da84671b9a139c71d869310a232f242ccfe50dea375a133c2671c76179c42c81b1036a3fcc15a8e3908ca31644318e3488bf07dc2b8845e90c737e41488e4490b3179c71d82670f9f000c71c84650f9e32f2422c061040637e46c88e0b01ee00d404f87288f9f38e471e84e71c151d3e26987ce8bcf01c41e1446780e220c2133c08d04cd117e0fa81f7065e0cc42b981051f0d09a61b081f484cf074c13381b51fe6413c3218e351c8e1bcc722426783a620c40eac8591c75074e71d8fdf00e2218a06bc425015d010e219838c80570e342f383b68007000c847806d108a00440bf817b06c200ac02080471c7636dc2328cb48007000c03688311c7100ae03680031062211402380111c76211c0d5817b02fe0d8483d81fa80072114008806d1c764164847817b02fe3f0400182e305b600ac6e6884d10a100ae2328edf1dc21bdc765400383d2010c0208047005638ec6db846508be119c76f8cfd1b4a3b547028ebd013e0dd4816820300c21f4c3eb87250e9e1d3407d80f90006035c0ea81d304ce09a483c4fc1a11e01b4422801102fe05ec1b08e3b008e01047e08cb59c7607ec2b4857308aa32d471b84331b21423e0498844a11b119471c4fc180da3f02843c83720e1416603683c29f073e0c8384fc187863f0476f83e31da941161f683e11db121160368845208a026a7eec63508ca3f72822c1a91c693f7e7ef8e3a94bf147c29a8a5ea05f18d41db502b8c960f1a812c6351fbb0edc241cffb0905211681588449bab3f743f2c7e52011211671d884500da0f0c71e8db710b238e40318465197a139472382e31c663f743f0875301da364404f80db04d61a4c721484580da0f0c8128dd503562112816c4331fcd21166db8e3908ca2112812c06d1fbf0f0c4314fc187ae0f3476c4f618c4a0e9a422cdb71c7e38e4031863510893b7601a87289bab38f437f8e3e90c738fc1eb8e3890b338f41ea8e3890a70304014485188ca118c6ea479181b61e44117484d8c9a08da423c8471dba0f3476b484787c20f5476a4845876e1f843fc84830b761552421c75b001520ce32983c6906319141e340078b0a001a414c05b2049209e0e48f60903b18e4822481b80d2416211dc20b047520661be9086902f0df4817481586ee40b2160c0690581204e1008fc08fa311e47ef41d9838607620f5c1c503d507be0e281ee8433080410c41db8386076a0eec1c303b9075e0e181d687130dd41c4438b86ea0e2a1c8c375072107c60e281f083db07140f643b986ee0ee2117c203045d0ed61bb83b48f6f1f443db47818fa21e023bac7d10ee91da63e887688f7f20a43df40fd905203f23f7c829104d1f0e41487ee8e631f0c39847478f861d1a397c81d0e5d1fb642287ec8fd321143f44799908a1e623d6c84d0f591ef642c87bc8eab21643aa47c190c61f023d7c8630f5d1eee42187ba8e5b210c39647f9908e1fe23a5c8530e951c9642887248bd320cc2f447fd906217a22b3c81b0acd1fee40b85668f83204c2b347bf9032159a3dec8150acd127e3fe849e8f771fec24f43278f820c9a3d5c7bd064d1ea63df83268eab1eec19342798f5609e2396c7a904f103f63aa80fc80171cb400547258e4a002a397c72f00151cc6398800aa11718fc0348465076d41560e49054a0b7192c1e0504b80c6416a814c597201d408e29c9022a01301a48254fe586fe40a215cc37f0571088e1048222842f185410b4fdd80d240227e9c1cb1fb93f1e1c08fc69f9316b47e94fc584963f9212dc37d1f9107361be8fc4820b0734082420d841a096a11ac20b046910a61c0842883bf07240ef41e1839207820f3c1c903cd08861048220843b082410e421f8412087a119c20b04650e961be83a487570df41d543c786fe0f1a142c20f050912ae1c184aa8437082410d41f7839607da0fec1cb03f907d60e581f49ebb0d347ae43a786fa0e9a1d1c37d07450b8e03c82e28a0b193c2824fc380f23f0a844c0751f793f5e1b18fd69f5f0df47d74dc780c601a46e35087889a0e9a842c4a10a0d420e0ac8028a1030ffc7d550798ace0c9c83c8818a0ff192c7d54fa7880601c47d3507da07a0eda227c625089d41ee2d98554a0f320a43e0507780de41323cac7c30f2941d6212845885a30b4419b4ffd9ffa19727d2c047081e40aa405c567101613ca171c20b05c63e9281bd0370cb941ce10582dd0ca208d211bc20b046d4136105904c9cc7193c731480190b22002835cf7506cd13461bb906a898b1344262438f86ea0e3a118c203046141c6306865ca0df0b6c18b50458406416c13590449f1b082c7c6506d805e0654043506b89ce) (ReplayFast.packedGroup 6 0x3b0a89dc479193144e609690549fa316047e8511b869e446a89bc581218a3f4289ac25904c944ce24c87c0a23f1ba488f5131825a135a897c5971ec544b606581e0a25716bc2a085dca2531e8c13651278b063e02892c4a90209448e03a8232a243141441982e6a1fb43f442d511f82d20ba288ec5b10bbd0a563d68294a23704ac0ef51198c4e087a88bc84b1eb944563dc879b04c544468888270a227189c10e51118ee61e9a887c22704d94176245859520b9428e2c990a2887f10fc2b185c0a21b1e8439d81dca21715fc29485c0a21319dc2c68714a20f16347e85105884210fa881c4990a3213ca880c59721f143fe2c990f8a1fb200c25d50fb8e5e17a287cc49720b943de35c8f5ca1eb218485650df8d86437a879c27b056543c62b98458a1df1efc42f50ed9ee61c42875c2750d8e0a5a869c6c121a543a61b490e79eca1c4a872c4d921c715dc22c50e1a13a10e286fc275052f0d1c14b50dd8c520e9a86dc64d046943662528104900b1dd440250d78a8e435624b9014a1a73d5438841f18b5a03540f84297852e1eb442d8710a1a30d342c8866d0e25433e2508508a19b089c16450cb892e178a864c42108e1431e09982b298b71b043618c5aa18b217c3f785c0a18716247c050c18b6620b285fd01f04c542f628f85c8a177193c1e050b9821a076285bcf551f0142d62b084b6a16702c40ee50b18b1242be3608710a15b1b047ae50ab82720dc2854c803096d1306260857aa14f09d43dc50a38b5e428a852c5470b26177a851c5390bbd42863238234a13f1cdc42d509d8f86217a84dc62b0439426642d87370e1538a6214857a9bcf013c10d4d498d86379a68fc6210439347603d83c280cb38a4032806900ce3472032ce291a92019468f4e2980b2016c02e8e28a12f016c1ee863f010e1f741dc50178346405a84ac621008a087a849c78501113d660398f58a0c718fc11747b180e6418c0c147a98c1e00c43a0873f1f5a1e3440982190f620d0c12c863700b61ec4118827506b609c43d287a8a123183c32e508f8b621c72846c07720fd20c625a8830a0fb01d4426507b850e08627cbc62d1f2d41de3c282189de7013c77942ad809e18ac1568220a0db20242775059809a0e92822c62d00a60eaa7e3c0a91f8d40f631a83df006240de30784fca05b083419b50258cd608327f3c033010d3f7e0168fc180ae02127cdc2a504413e5e02983a89f0f00b431984fd9076021227dc445089213f427d857a8f131e2410c4f83899a096a133c63308c6099a40cc61f081220623a7c0510e9d206602688189c7b187c71e4ef38c423ba615182209dc301f47d84edf8c360e32021c61b00853b7631c802d08c63fe276dc27b05d11e263c4811a9db301f411b4ed78c76016c1358085200608ba76ac0791f793b1e11b85eb043d3af614f821a9c7b0ff41d34e39805a015c8258e378fba020a713c06f01351d263a480be9c4b18ac1104e2382ba0412710c06d0352026a70ec621043d382e2b885dc9bf312c41c74dcf8c5a087a6e5c045043536d67d688370cb9369e7d682f10431101603884048f131d6c3c4484782560d3c2ce83708f6318dc123822e8deb1d0439f8fad0f1a08647f4822f04620d0c144825906b61d543d882ca88bb016c123906c88af115c2b6845c89933e0c42344c38992130a268c06709a1000e0018db6805700e4219802a8ddf17143de8820805712043fb87f51f1e3fac015463d8a6a147c53644cf84f60aba045c4d305610106141900c8007010403780031c761bd46d38fbd08ca018c1e590771c8e18f41db87df1f1e38fc04586ef1c7a391420781b51c6e183481285bb0aa212b4267838f007a37e26d3c04100de3ef471a806f1c7e1bdc7238cb58ca208da422c4d30755029e053820c8117022c71f46f5808238e40378f968117373c37a90771c8d01066db80410d4a3922020c041011638cc71e8e3f0006103c1e58e3b21161f7c7c78e37108e03b46c840f588623f9a045c0030116100c71c408b9c7a01060458dcb1c7e38ec0018513070a105403880ed00820f2c37a8cb51f36369a020c46900823e6437a864f0c963bca045c0f51c66000c28983ad082a0f2c0768e3f0df21bd44228dcf1c8e022c72248459c76422c3ef8377108903d670580f51d821bfc37a8ebb1b6a3b1a07ace3b00da03b4232837700060f2c84587df0fc21d4c07a4e0b8352373e71f86ff1c69372e28980031b96105476c80710dea3e6c76d4dcb80060ffc71c4db585be0c5a6c7c363066d03d603082031b22027c06c81e902f6405c07a8edd1bf1362e19681e485a70b4c0bf4cb5908e10cc3eb87f9090126863e0876a84d3192c7cc4267a06e0eda0e9c36501b716e40fd404188d23e643258ee8800736dc06d806f1f7a38ec001826703a6036c020806f106609a471c499f824e0412423c0392059010603788330136011c0208cb484d338ec232826914b920c630b838e84d332f40a6814718fa09a45af47cf829a0ee206dcdb70bce38ec8468e331c76099c0e985e701b603b471c8a5d00be422c3f087530f9e074c0a38cbc8f9f036404f8d9081b703b42f381d3000638ec7108e1d1b1e018c845809f0fc21d4c3fc80db04d6389c24084350d1e38920eac06f1f79074e13381d30bce07542aa85530b2638ec07686a50d3617842b984590f9e))) (q (q (ReplayFast.packedGroup 6 0x48f6058923ca493218438a524783f201cc0fd52458d9a0ac291bd2371aa5344e6878d130496345287ac34d1ece1dd487a5243a48609241218e32a487349411e8d22a3f747ec12282431a6147ee728824f1a4919460b0919f05d219448fd52419dfa354c1248ec8a47f092c719523d8e76466a6d9c07500f236ca7b6c51b1ed948ee0ba82e883cf166c0f352398b1a10d438952379a8a09046c050e586aa0bd41b543258b324392163c26d064a0b1a11dc5b906ca08ea91ac3410e2148ce3748720a4631a1c8e7522f8d021b5c8e5484190821a12916c1ad03f148ae10882b4a453083c8f852278e263df48cd50f18ad243c2841c15f210547961a091e506d9036e1b280d101b548960ac90d8a4473d4c0f652198f5e1e8c11382f32431408629e84a1204148860588fbaa43f09cc3dc521d86be07ba90dc591069a486c0ec51fba33e05848fd8236a4373df47ae47718f3e1dc290cd0cd064a09b290bc6b90e2148561c99156a42701e411b52118b7220b2894c3571f6e096489487c4a41f1b34159520d824604d4014520b8d9a0ad2904c30b05ee2e3a903cf7506d948162cc91d0a4070d64186917f234548061c98456a0230d3c80851ff86160c3450751fd86ae0d6459a51fb80ea375a11dc23b00ea036a8fcc14d0339281e5398155140d325608f8028820707e4081817e949b293464a814716a147de3608eb684ff09fc35b51f585620acc8f9c04f043d25264a4894d0c0d2bd62c6859115e947c613e8028a37316641c991b909a944467e4835f222147be7aa8714a3931b9c8e451ed8846109410651eb9d2238ec1208e4ca3d336e46db82411b7d479e1ac835516a138760258e1ca3bf0d5c8ef51e58f8e478e7aa919ca3c33dd41b751df86aa305a8eec27f066d07ae0aa81ea8bdf17bc2f586eca3b745fc7ea51d9809a0eaa00fc01f02fd475e3668eb6a3ab01bc11951d3864a09ba8e8c39308a5473e055820ca39b0e4c2a484da85370a6c19b51cb8b720d9439041e78272079a8e4c6e10c0d46c62cd91b0a38f0d547b951c58e7a0daa8e1cf5d020e1ae426d51318a9244c28e0c141037546fe025821ea1570d3c85551bd82aa46ee2d581eca37315dc22951b78266136a8dac68104dd18be1ca862e8d7b1af441747a18f861e828d0c34f06e100ae1e6802a859f0f44167479180c21e428afc1c922bd45861a09160a2e70f748b9505780c6415a133c3d704cd46562d191a0a32318648ca514180ba464288fc363223d44162509140a17311e4882503d868a42e222ec3f308b937e6126903c808700dc0214a5f807a37e2169c10105a5071e2988a5e81fb071c07e47bb86f61eea24fc37b093d09e610382788e5b081c39651678692459a8cdc34d23353b7e01f8edea0c701a483151698c5645a2287c3e90a1d20c601e8830a02f01b480b510986964422855c59b2155398e1bf8e628e1f0d0438744118c5210428d9c0531b9d20ce03e88328447014c11151678b1e459a2efc5b30a8e177a8d8c37103ca02947d051af8b12043c1a681d8a35b114c22b85770162137408381d69bf716c46fd51ab8b2a122c2ed51a9819644e28d3c5a30b0a17127e6cfcd03d946961a781e29087027c01a8842a34716ac0a381eca34314547b6519f82c20d84172519d868242c28cdc59103b546662ce81e4a32f0d5412c8367064e0af41364845808a4462167c0330c1a18d416780870e821cfc7c78feb071e14641dc42cf8c6a00cc306852f0a4a21641c742cd859e0c84166441180a221121e2c411078946561498218a2f318948bc4ffd9ffa08ba8c9cce319da0f3c673481d80d220727f4c03f0c363fa2805c01d201538de2048e368c73118c31c4ff988ca3fe27e2c60d07193406374851099ff0fe471b4cdd8096446266dc0e101e5336666d8cd919b933ee37482ea99b7336c680823f19fd336e123824d19f5336666d824119b13e6e3158f9a8f13186414987888f0b1e147e251778c5245da8c8c3d3076d463e26586d2a00340047f4518d849e0634044463b847e0212264c63b07c60904264518b85b608ca3c8c26b0c7611a43c8486390c60e328c4c1cf0396461e03a80e0a30b16441a68712a3073f248bfcf5306d53e1e1f8860f049a3e1a199d17f0d3e0ccc2ba871ea303043c61b4fdd87ae3f728bfc68d19f13b761ec8edc9087210c08d481b87ba206a8bec18f09ce425a677ccef19c545de2039176a2f7190c39046398c723fe28bcc407089645de26583a2a07b017481e43b980ba0ee271bc62522ed205671b8814a2ef112c1d3517587c613228b9c05d0492066404351718bea19fa849d093042d1006200907e99df339c1e88ceea2df18d427e516d8b4e4512809d013010940ee27082bb00b2061c81d5003a00602128b5c35906d53b663298ed8a2d30a9410e51678176076a8b2c67b0cfa181a8b1c38306fe14228b0c58321d11ece3d987c8a2bf166c056857aa2bb121c1cb841ca2b705b40b98028a2b3143428884a10aad455e250853b09ad45561be838108a544162c09104a2a70d842db817503f145462fb85eb0da5453e20e84170c8a3e628a6c5b702c607da8a5c5b702c607e28a4c36102e207d21ddc65f077610528a3c5770ae6142a8a2c1ef22873e8c2e251418a7a44c289fcf2f1aea0f4c79d513d9f8e15ea773c33d226935066a08ee7048e) (ReplayFast.packedGroup 6 0xc431d44f9a0d213e2803c63f200d392e71a8e4b047e349a97fd2071e9d4bf6194832b0a0a20cc17252fb8b26135297cc5770ada135297bc59909a94bd60a2835d1a993d5e2c985391ead4bce2c885c11f163d72978c8210eda3d548cd9185251702c494550c784f60c4486352ef909648d2976c36b08861722975c2131c75191632283c0a51f0cec94750fd8b46147c2e24d13a1861b1c87e46b59a261ad292dc5ab24b544c62cd9130859f01741674fdd80c63f728b9c03122e507ae1ae81eaa44b04849124af58b062bd22efc5930bbd464601d9190a5d300c471d46f580761bd28cbc7a7232d1ea612387a8a24301ec8904fed867e3fb26b2cf271ae635941f18d7aa41f14d490752e786961c42972c34903b54b8e00b800d019d4b862948a869fdb41ac0ed4e23823e388a7bec6c111a93c5e7be91069d7f0d648d14d5786b23fb2228c4511d7d35566aa83d11aad3c4e78983d31e2d4b7e19f8fcea59715dc2b692cb09b94b762bb856d09b10ac6197832905614b6e2e492d988860dba6ccc4371b3109f62a4841a824f004413e812724d9079e1a781e6a5af10dc4ce499f894a267a79ac33f03b53c9e7938f3507a63cfa793c3df07d63c9a96ac5810afe328a711c4a91c453ebe7d783a304b618a415a51f5a3ea17dc36652d38c3a188415852d19ea649aa967c51f0a522dca966c34122d534b66968e911d0237e471d52cb9f5e0ad2964c53119394b1e5aa92c5962e459c53f5253964219dc5b551d9819200a28b8c36305c9267e13e899ea2870d7c5c14e2384fa388a7a1c5eb22e13ce609981b69e0f494c71a44c79ca63a8c1208e408983131c2604ef9a3960d9428281f8992b012464a4ee5a33a30c26b9cf391e860f7c6b94ec19c6a097c73346258c4a0e8a75fc62523b1363e176836a94df14d45374791813e09043c84d4d8b4e450c0f64a6f8a3e14a4537429b853e0a6a69fc27b1b1d282650482f7141534e669f8ebf1a9a09041268d389d7f34fc12782451a71353669d82471d7534fe69f8d4d047a092469c4d4d9df208fc6ad4d3f9d9a3b041218d3e9a7b3b9469e8241049a353269ecd3d048e3afa772cee51af608fc78352c38a3e14a465752c184fa4b027a2c6c11e894b0608f81048a13058c2a18508a3e302ec3608d469ef30d3c0e48f7923e20cda95fc5a70f814af62fb85eb0d994916104820f24894aee1138ef6a57314d42948a02a56f0d049329234a333032c8cc52458c0a17cc92252b58cee407a959d19d06823dca7d1c5c71f4607ba2fec34f039217f48e791dca55f14d495752b185ee2c52957c52914a9483e28f8a1ea28b169c1ac914485670acc90752ad8fde1722955c5350e114aa633b9160a54f147c2988b9c89df168c277528786962ed200fc017003d474e7c49194a20b459c7ba926a9bcb0d7c8d14ddb8176407a6e4d1b322262936707845685c30b845264c6f8d8631ba5bbc59b2209281e080833685c32ddc503410185c20402689cd13049e4a1a35acdc91bca093468942859bb637241208de48203040435a8284a19b089c17d91d321994a9611991d500f206da066c59d02520332951cf651fdd4a8624c90eea53f16dc8184c6f8d8231ba066c0cd03c14a461a087128f6709641a18754859309d41aa927f0f660b227b3c34525210a4e1498f669ef73dec3e3929d86060dba94dc6dd0a321c12853c35b214d47e629291f8a0671ba48194c4ba536312c62b529b86060bc463c52998cda1ae438a5297a5023df48615295860241ac81e527b90aa1dac1a28f6705163d7292ec59124f520a612e87b88f570f7431f8828852b0a543d5523386c648ca625c2f718950a261b0925c84c30a2413052939f922fd20cec19d0edd4a467bd87c7251f0c0c1b5528d84ea31e2148c34d05214a2e3368456a5131ddc7c05201890e4802943c2491ba14a167ce85771fb149ee93d8f7685231db47aa8f6705223d72941c7b306cd0a4e1498f5ca5030d142c5811703b149fe1aa836aa37b0d748de527d849a3c7a93dc85f0e7640f26a3c591069a351c8cd527980963892929d2531cc949de1c1837d09a9116e2cc845b0aee137284ed26d008a0aba21ec43d213a441a6a9c2451aa549d6310861d056949ce8d9845696ef05340a28b76a4e317f42fa86eca4df14ec2508f9d87263e723dbc7b7109d49b615782b3043d3ece250853b0b320e4c26a417182e205ac0144d258b323eca691cd311a4a09046914cd78a5e335a935c33d06d946d611291b4833b1d9c0ce49bf937e270c014526983923dc42ce89c28c57215485842b3855e18ac159524f86c20b9a80fc34b04ca407c38a501184f640428f6c5ab0a36493a87dc34b21611dc68f68336845b1dc4132422b845a08ac87d522ba4560982933c25904c1487e1ad921ea457041c91552659eca0db2931cf651eb948ee13d923aa4c31664229525f821e43d292ec5b702ea07f292dc6dd093214640aa84f2a49309ec88f472b8e56021a6a7c77104c1351e3ba92489a73351c69c824b1a9d39a69258cb505d136ee6dd8e4b04d639a28fdd1fb1a4e392c1238e64a2f716e47b846418c8245ea92cc6dd09323f362d58fcca4ab162c92a52578b160cfc92ac10f03b1494e1208e4aa3ff47fc5cc830f14b149461a68f66a49f12647e6524d87a235aa925c27b05c9489e1a68591244d)) (q (ReplayFast.packedGroup 6 0x8c00e80a1137e17fc2fc85f10c0621220a5c099082d02860cd83910b22052c1b980a107220df4410876d1eaa466c8c280b10cda121c22b437389660dcc410876d1eaa466c21b918486e7066c1c88591029717242e385a10b4e168c2d2837f070624144e785350a1102860cd83910b22167c43484b303360e441b9837d103e20847c988070eda3d54978925123363d748c289b9007a00e430b84610fa61f5c28985490a7620f43a686bb112226f408485a31366052c05f809f014219e423845098a1222522cfc5c70b420dfc1c185c90b8e42f429a85a7137a22442848900834306846a3837d0ba2175c6718f7089670e4424a819b03430df4739419b8722167c0cd84b303421d92259c4b3033611d42de870a833712cc0cd837d0b7a1dbc4ec8e7f19c6213e2ea85cf1ee11dbe0cd84b30bfe17e42f886030a8a1dbc42f873b1093459c4a4476f8bfe17e42f886030ed3441c4a445bd8be2180c25686cd0b791c063b78803097116f61be86c11cf512ce0cd85130b2216f423c856f104212cc2a1853b1392497c44a45bd833616443808821109216f43b44701833616447aa90ad0ed220ac39e847506fa1db48cd80b11eaa46143368457033642b44dc854911220d344a98987061a3fba2cfc3910336144c44484750e021d9438585910ed2207c4108f55230a3d7430b837d0eda466c058866d08ae00e43eb89b90a76167c4de86bb24a21524448810910d21fe43e9803d100e0dcc240884f029702cc33887250e4e052c1d986d909ed213e23a837d0eda466c0588f55230a19b422b893a8ed3144c2e284b30b4a14ec4e44765833611d42a2876913711c2e4ec89c30b324552380c88907224bc441088490b7b06840cd85130b22497c2de8543114617142d288948b7b1b0494b819b0a2611d42c8837f003a0df425988e512e2277420c86570e161c0417686d70dba25f47de83631f7112ce2cf85c48343066c23a854b0ed2497c448419b833611d42f18723033711d41be837f082a12cc2de88490eca195c20b807f125223944ec884f061e23d40839251033606843ba81410a4a21844ee8f5d22c61ae42b4927691eb0dfc1be838309b6135c35c85690e061c2c36b85250a0e2772472d25f109f026445147698b2a45522e9c4351cf116f623a837d0ba512ce23a837d0b7a12cc41085d38eda3d54230856f23363d748c280b10cda115c36089b88b7b11d41be837f082a195c20b83830b42169c2d285bd0b3e458c28381410dae1ba42e98509035223947b588f48ba701fc44a85d3061e0bf448b45d3833e1da442787088b3f16942d189ce896716442e2847506fa0dfc20b84b30a5214d404c889a8adf0d343b68f552472466a259c475096611d41bf837d082e15bc29a8099112915be23c853501322242230c76d1eaa470c928439199f226b42b785910b3e269423083911042174c2e384750966267423c89a2911310cc218922688c315bc1bf837d1cea3a0c23088210eda3d54444919b230a166496b446199f226b42c885c90b8a11844d1459f99f226b42b7859103a20df425691f71cea33b497888210b92171423a85a12632167c7b852f18eda3d5492884b51eb947de67c8529135933e62b78937134a1b042b78937134a17c4301837d1eba217c39d92510d9a4c5c74e493786fa0e0c2c9893709ae26a635c8107243524de1be838325f515be49b89a50ade17c430187230d9a47da49bd0ff0add23ee2d88f7091130df41c1876d1eaa49447ae81070d7213722b7c5130ade26744448591135a1714410876d22ce24da444c8fb1352222497848fb8b52268a444c5410a72222492f89a48b9b176467c85cc8adf15bc98c931b11f6072c2e692f0a63716b44d15319a2aa1654978c9ad0ba716944d1456f8b224bc423a93190ade17344d685c525e64c6c41085990eda269425a92508b9b17342e98f708adf11d42b7931b135a176467c531b8b220df41c185c525e6208435c876d24a2041c25a84dd13494c6698c92f18b220df48aa8595135a4bc42e25319a63226b42ec8d46a63311d41be85c925e6208435c876d1eaa49448cd9185020e02c4336845b0d8226928aac38106fa455422a866d262b02c491344af895e12c490d4d4786fa39fa259c38106fa0e0c2cc84d524c2115435c866d0162351a1c8cf550eda0df47ae92510d72041c25984db13490b5e25a839085a30b5c168505780de4182042c05707e202123e7c78d1fd61f3c118500180ba00c48004e11813e415a40ac059102900e6309803889d34c5474d8e8f07ae3a0a272c4e51c2213a474544e589ce139470d5317896612c473d485781ee215a98ad3151d220f6c740531587da0f5474253138b2617721c7c03f071d4c461a68f7323094c3e0da809a8057018c232802a871b018c232902e807300e41c6480b893216a4210858710153ba602e802f0326021a027c04f1dd14c3602c818d10c54c2e01980f4a6131f741da50478c1a0fac823414382861ca2803cff1148a0bdc52747e58fca401a7f3c02d01090e3621b838c90c70fac7f343b78862184c431848480030f342188613076e00041c64e058b32381426e4ffd8c6e3ff2983cd23049a091c719419d821e067492a530586b2169c7e75303800e3d7293cc2f724fd0a961529278a603097c135892ca4834904121823d1a8941a606584568c77) (ReplayFast.packedGroup 6 0x43f4901882111223d547b18f8112c5052e2c1837d0142066c0e4814b22f6166c4e48341233a217c43087ef0e7a43f493c89cf22a625d20a5c0a1120a169c1ac846b0b8e171423e85130a6a268c0a5889488d70d04410882b1eaa1cf48ce92351f0249e41b589c90d7225944ba82ed20210e0e18186c30dae4bba1bec19b08d607248bd80a10b4a11e42e388211eaa0df41c18341233a48d47c086b9260a242c478813909b911ae0cd859b08f2169405085c710423d548ce910712890dfe221836a8337066c26080a106fe236c35188211eaa160c8ce8f81246a235445a86b90266142423588c886ff1304050837f11760df41a0858324f21f1c7aa870a86ff16d41bf83830be11c2e8ce8f81246a235445a86b90a7a46da351c58321f9180e23c85c68be305a468044c183360284467886f061a14d42c183410b4a1714415873d06d60d5c45741198b8a16944d940a18142125408c898d130214c430140a18b0604641be83830be21c2c05084c109ae04e4351470b931a046428986038b4a1a8c1c08987226e24d22f8c98d0232257c2d285f10da617022f8c5f10c06144c05084c10d9e49da369d0b710411a8e0cd88be8a130df41c1859909b904660cd8119070222fa0cec14d033904662848986804f115c011c69f0d1e3f6a00ed281100a12ea00ac9970232009c00e80150046066c4708381137e163434c89710d4642ac4ec46a3802a009c011801d132e066c4708381137e1634494830b0682046436090b110b62184401873d1ede49e48b589dd12fa454c488423984723c4c6ad469986061b0c1a08f810bff0a5c43083212389115612c80d522210e061c0837d0b3a123c06584548baf032c0f341198d3217c430181190ad2166c2ce926913b21b3436085d68bf33d948b545d78bfe17c42eb867f1d5d0466083811911461a8c4ec81110bf11a8e083838306fa166c26e85f10c0642ac36745f9a34225c225ac36522950f3e2ce912c847335541ef83eb1e2104664cb83cf020e046411c81b7028217e44d685430a9227744ec84b505ee25f40b0891106b216ac0f691e30ef112d61e789970232041c11c81b70bf226b42a489d90be2180c1be8e5d096a1b3473545f984720dfc1be83cb0d460c0c17b897112fa05a42a691a50d3108e62fc85f1013226b449486630cb60c2c7324119879e06d42fc85f106fe0df449481190e1626b208cc5f9023225c400e8311047225f449483cf036a0054301837d0a8615244ee86ed13b21b7472c8d351cfa08fc25a8e471f363ad208cc3cf036a06b40c285f106fe007400a8603050e1d341e5854913b21b4c36281191a663a2470c8929044220547228eb5047e413472b474d836a17e42f8837f06fa26b4494870b8cc6196c73b8e8507a634c237bc6c10c2d1a8e6938e5d07a6397a34cc19b11c1185e1a090ec8c270d1c7b990c2879f0f3c0a589ac8bbb0d0487245d78cee25322e8c479226d173669b823f1cb516f634b8fda8b43490c725459f90423d5486140a1a1aa265c1e78981014222fc2cd859d130e1254260850988f22632260c99121aa265c2f886030d9a14a47a240a1a1aa265c1e780a082970dfc1be8495029512ce248901488d7441c45543e787ce11ac2318dde87cf3c042328de2879f12cc1e783e70a1213021f3c4b307ce0f6c1e7859f06fa1a8c73b43e786fa0f3c1bf8e70879f12cc1e783e706fe1424742459f89660dfc1be8e8d079e39fa260c37f06fa130479483ed1e4913061ed83d51e5d12ce1bf8e83079617e42f8866306fa3a6c1e88e7487d33c9c1ee83f307d23ca2257c5b50af511861e783db1acd06860cd85f10c061c8c0d085930b2e3df48eb41a18336068447d81c9118612440e485750be2180c36a8f7d0d9a33ca0d0c37f06fa0684257919319ce0f3423044af895e0e041c184b30982173c2ea857a89830dfc28484e889670e041c185d10bae15ea257c1a106fe3a3425783cf08c23a820d0c1a106fe0df473f8e7119c60f544278e74833713041be837f1ce2066c25985091cee0f7c69480f11ce513060cd84b30a1213041e883d31a6203c474844c1833614241e5837f003a005474283eb07ce34ac74184c1261e397a260c19b06fe14247428e8d07ce3a0c1be8cef0be20e04301859f0d9a130437b87171d15167e0cd837f0a123a1437d8e888a130f2c2fc85f10cc512ce0cd83cb0bf217c4331837f06fa12cc73883d71ced12ce1e683e31d0912be1bf837d1cfe0f34746443787d649321f0c3e1079e35aa1c8cf1722cd0dce10282070ea9066e1b980a1086e2764259819b072243d44ec85f10c0612d43668e94872312541c84437833610dc230c5cd19d2213c74c443783360e442498e8f086e0dcc0e88027002a0e441bf837d0926105c04c813d0966066c00e84af113617748078dfd0b5e062c0bd8e12886f0dcc0e88027002a0e441bf837d0926105c04c813d082a12cc0cd8437095e226c2f1837f1bfa3a040cb818b1cc2384c34c8fc31d26393430980690c7e149442c8a5e886f3a3c2eb8ea086e70e441b98545126d0dce05083910bfe17e42f88027003a0054301802306e6217c39d919b016210dc42489be886f0e041be8599091211521b9c39107020df48c2866d06e612249304373802a009c011801d014226fc2ff85f90be2180c1b9877510c21da21b9c015004e)))) (q (q (ReplayFast.packedGroup 6 0x21ac1868341114a0d644b38539094206948b587c50efe0d644ec8fd5028222dc374850a855f05844358341055e480c45242af852e16c40b0886b061a0d94391871d0dae225487f88d0852f0584435830d11ba160c14b88d725b243f214bc16111ba21ac18683410416083c14b88b719f60d8c37488a505d60d640a085ae852f058443588dd0a6a160c2ee87cd0fde17142d288ca834b16b4465416182c222dc1aa82f712ce22b425a88ad094214f42da81a502c222dc17b85f30c0a229415786cf11621b0c13a85f91a0623742c98f5709aa15ec08382970b1a23142229018855f2294456853d034a058445b820902660ad435c82af11ba12842da82f706aa0d042fd801b109215642c689d9118a05044e748ad834a058445b82f70bf6006c012860511ae1bb436e88ad0306346c45248ad82c222dc17b81a50bf6181437688d70dba3c8c454c695239506960b088b7068217ec30281a511ae1bb436e92790f8a1dfc3d187af237a22948e5868102c222dc1aa88a9219a22b244ac5890d82146497743838e46177a0d2c161116e0bdc1aa8341070605040b188a5034a15644ec41a58682058445b835505ee0e0c0a08163114a16bc46e81a510930bdc1aa834124f2259c3e38f571eaa485a2d7c5a713b10e0e0b0838311ba16bc45885f9096a22922d7c8b7055e1ae436088d1026614f42fd884909b622fc0dc42af86820abc6a243838bf617cc00d86050b5e15041c185890b1a225446888c50d9e04cc25089cfa19e3e747d5438382c222dc17b83550706273c35c8616939f273c37b88d08707058445b834111623e04157c8610e7a49e20b0c5f30c0a058446b8169070622941ac82af0d9e22c418186c30bf2237430b88958a8216bc2be858911a2433c44a8cef22550abe105820f04120c449258329055e04cc92245f98b060d0418185f91f010e0e0b0915311ad0586105820f1a8e22948cf90c102c20d8418888dd05d622c42c1851f0705351e6a3831111621b0c6ad88dd05da0d641a0896722d6151c3e385b11eaa1c442c688c51ac31c8c8d54d5b8b0635146aacf8b21f9351e2d5834114be05041ac89d9061622a26a2c583246934fe931836a8e0b149436e870493bb05544ee4963867e258a67dc3610416083c0ba8cfa9a6316942e24d2b8a5224da694cf55224d348e2d785390bb534062d3853519d3160c2e24967a5662342295c52b126d225e2c192b6822f259c08b889692cf33a468089669a3705547174d138d8623b243ec48723a111863618460822f21f408b886a9a0304344684cf98416006c012820f02f6493c0bf4ceda60e348c728823f1c7d0a367248e6f051a33b2679c76d1eaa0a441498e3499df17ec00d8fb4833b146c0ce4ced851e486a674c10f022222c24aac26b12a9110e221836e99cf1b0c43e4ce386ae1c3a64acdb704be370252fc20b041e45c2230c6c112cd0fa64708fbe831b06346908e2d032637da0c6c3e91a36063470343e98312061c6ac43e187d235941f084611ac1277628c925893b345fc0f649cf82663d5a4e4c5890f79270e2d9848c937f0d5c88249bd828e14846a649b98b020d644d9c677130d26b67a98fc8934b14842e249a381ba00524cec5a3126d265e254816d0a15264637286df0c0d263629091a68887110c2e249878682439c1b649818efe3d324bec30d06820e024bac76d1eaa49447b4871092e31dfc7e44965867e0c344b1d06b24a9257e2cb911c803b162c08b801c88ff051c8f6409785b64752048c097012200a2052c3d708fe3fec8174049814a012400a495383f6253619481e4929346cc42284568fab061c455438f8c3622ac3ea838e928b01dc1e1493b88ae088c71d49378afe171249ac1ef10874944421919a92530d048588f650bb9245e24c85a309e116562d79084891b165424685e09223056c0b280c2921734fc37640a9815210a2482cfbf0625005600a8f589203005491448fb802a3de247ac015192923c600a920c82e300540b848e5802a420a470c0152391236e00a91b091ab00548ad48cf802a3e7a464c01522c91e4e00a8fa088bf005422f4607802a181a014c01500511e3e31b805b049200c43c782310f260bf404347938c1e369c3a0478f80b6183c12480310f1e1e4c7d6874504320c1c04348c380b61ea431d448387ae120c1c648bf80e2420209fc4cd027d22ee5d88bc701aa2c4a45ac5891a2522be02383a485d332d41748232915700c402c80868f5706643d5463b80b618ea451c26b00c23ff244dc7b30f8d0c061808380912b128429c84d4866b0cd419682ae8187005406191d890a70054063885291230bfc1b7486f867e49e2260c583098121a619d830106d521661a08df48e3316c438c484f86c61c7a424c5b5219d205672c8eb304d6370a402c34924a91f5e36092e68edf48dc11f824d1e1517362e68e488ed3093c1258d448ecb367c721825f1d591d367c0851f21891c2e36192f28d4714d42e241a187ae0fc46b040a181d2000a00ac0a1034200522f8c43308623672284ce731b323a4a260c3410ab90e0675f8f5322d50df62c2833f2609066e2c183412609052e1ef8d628233207c2e040a183360e04050819b0392160c0a5837d120245ec2cd89b90a52467442f87ef02310df605085a706fa166c4dc852908d71cd48ce437d868207247b885b5137a) (q (ReplayFast.packedGroup 6 0xbc023840f1fe603a40da8fa5013603b448e8eb51b86386c02a8da12322027c42b4217a366391c017868b1d52062c0abcd35008e055a0c5c3cb0d163aa41208225005e016c1ef83f11d163a5c0c5800d009a10046d081950f061e3411780eb102906560178e032322085c75a91791d61062e67f8eb10316097c0778da0831733fc758868b1d520904701803b044a204c3c187870f1a20f411786971d66205433c83f9085617ac1d34157879606d404d80f100e23a5c1eb8e8a805f1a2c7548e9f059239b40ca868b1d52062c74582c91cda0b6c74f81571a6a380c0178cf50c1e09342738e5900b6117437a87410e7e05047d6878d03720864118828705760c52273c68b1d52055c69a824d0c1e062c74582c91cda0b6c7018e9f07e600bc7c68e1b00b213f216dc6370c663964759807d10990b2634588b71d51062e74f868b1d5222943458ea91c063a7c0ab8d350316065672380531f36235a0c5c2ed00ba18d41d6819507e600bc67a860f049a021c3a0873f1f5a3fac10c83b909a20a1c27286f51cb20b6c18941579d3e1a2c7548e0311ba391c475864b1d161bfc73689070fc61f9c3b187950316055c70d81a920de0c5c72c82bb048240220abc06709ce055c15d8099062d062e74f88dd1c8e23ac3258e8b0d163aa437f8e6d120e1f8c3b187df0eb21be475a86291c0600ec0238e210752386c272850d095a03dc033818b02ae32745ce811b04820b22483c68b1d5218d402384d11c36388420580e911db3a5c1c68dc28c9723743258e468f2340d472c464b8d163aa41ff80f11d2e22fc07480ed206a192c6e18da11cb21e4475948eb8d163aa41f680f11d2d23763458ea91d3e22947e588d78df23ad21fcc3f90571234681a8e8a91970f647fc41d59b860f1474586931d663a5c1ea80ed1b4238440ea88148d7b1a9c6e18e9707de1af4041c05701061cfc7f5908b1f7a3962348c8190d22368471c8eb29187370c02b807d0d4e3a2c2728e9707ba119498480828f1301fc70e86a701e51a2e3528eb88c731a9c74b440d81d234d411f83d901ca18ec31c8da10e823acc7d6868b042e3ac20c3c0e91a6a08fc018861f001a01cc03b8e1b1d1645f474f840d1ffe40fc1d48e031d6a12b40c380f70f111af67d88e8a8d0b1a4c7594389a3223ad2156c2ad01ca3682156c0d119ea03a469a805b07e23e1c461429d9fe6002637d8eb4800b001470180091d6a45a484d82ab053a39b484e803d849e34d2004c03d0c6618341ba86c10d761be436186fb0bd23a7c73682030012396408d8f8d1c36061c7d38d34800b0ab46f38eb505461bec73640018862199431983e30c1a0dd42318685000203d476f83890fbe001401e8e470d7a380c41fc2ad1d691a1623186650fa620fc34248c59cda092c72380450df63ad41568e2505560a7484e48b78dfe3a7a458c06f008a3b1a20ace9f0dfe1be475c8e6d1d6a3f2c72382411cb23b6432b86a9082922b63548eb8914b1bfc736489d8092380a446c58d0842159a440c00d078510f633b843c888f07242da84a1088e2dda425c5830d86212c7c0487d83ee07d42b4894c82ff0044006817e90f301147134875a1862a1a438c5a50b462ea2435c33f0ab9219e18182ae8c3b16d430e4865891e41a2164c33b059121261ad92188f53166443e46ed8a2a245a366c35d13b90c0619d830085af00f416b46b7849e4c3233cc6090cf110de1f184368c3b05a481946058b26348a2cac5390b2917962db8996871b0f5c1c645af8c3a406a115c2030455040e923810289ab1f348cb44ab8b3246b2245c05b0f510b2617782c885270d14149446185fa47e2222c5b91df10a0e14186b6856f41044d181d2855f0dfc2e2429786b2450a13cc971103d09762d28fce841f082c1048d911b2636246cd8d9f04d6090448a41ff867e4bfa0b0c5b10e3d054e2558e28822f06b418b410d8416082472a8e4304823a92012c33f0b1e0762009c013004a04340a990d50a7204f40b081170a7211842f986050d9a38020b0c1610b22054c08690d50a72097417685f3002614fc1d4851303fe4acc360835925de1b5c10741ff8b2207fc245827926224a2c7f6427986b20d5414b915312ed09762f98013004a1814104813d2415083e0a98161034a0a5a0ffc9b5072225020bdc33f1a7d054e08681518a824352086c10d02c21c8c2fd85f30026006c24b90d521f2417474c854b0bca0f1c73f8e8d079a22244cc410d82c204340a888750e4621e44df89c3111905460b0810d061a0d942fd86050e464124376904105be39ba086c5b10e46054418681510b220cfc0e185fb041607fc00d8605041e0824010925d021a054c43388eb06ae34fc1b58fed26221ae435d87c50f8e1db49288107006a042415b832911ce1c7412e825f01663e6407086ed0f723b8c6e3872f057609e20a9c33f070245ac4ac87c50efe3f244e54151804a006c0bd833f03fe219444e887106b216ac157810d22d64acc4ec82870f8a1f1c0a881530efe1db449a42af85da0bdc52f8880821b164419f810d10c21c446898ce706b20e0494a896a821b0cfc39e877522d64944438810d11d90a5e483925f10e10696391904882c30abc46b81a519f622dc1aa81cb052e16c40b0886b061a180401089670a72164c250857b085216c46b041a5855e235c14b85b102c2) (ReplayFast.packedGroup 6 0x33d41bb83dd009e370c0398049002a368404e80ad005a022439587ab212e1d0439f84e109c61d2c3c6900905760afc15e818301fa07cc2629045085602f405f834904b20c9a027c03b1c8e00dc7548009008e386c76a8e590c7e3bcc73682431c3a1a9c6d08e97005a232a023c009006e3aa47ff8e9f0076391c7798e6d008e3a2c40d8e591f7a01d43c44047801200dc7548fff0076391c7798e9f1cda0ff43a786fd1d6900ee01b8ea900763a2c1fe8ee11cb2011c0c3875c808f370c01b8ea90c72002401b8ea900763a2c7708e59047e00c47ff8e9f07de3b5c342403b8062002401b8ea91ffe3a7c1ee803b047e092472c8e6d21123f0c6e186a71c363a5c0c788c3010500ee00480371d523ffc74f83dd00ba0eb4018804f1cb200ec70d84e5031e021c39f8feb076a42246e184650d223a5a01dc04f1cb2002401b8ea91ffe3a7c1ee804708563f0c736917300761d0c75a87f90e9e102474b90891b861194240404f801200dc7548fff1d3e0f74028804f1d2e206471b8da11d62185412f9000809f00c401b804f1d51011e0188009006e3aa430f80511c7a0e9c74584091d2e011c72c823f009f18fc465840d1b85011e00480371d523ffc74f80511c7a3a2c2088eb5007639b40188fc31c36063c84488c30d7900ee30c803122e60a3c1249076806f0024017803b08223ad401b840700d500de01d8037005e195c03f8009083604f426690451c8d00ee01d8e59006e3a2c01783cb00120e540238e97027a391c02a804f00ea01e47368dc31c360e343ee918c827b00dc6fc8e8a808f00bc1e58009080e11342258e9f1b423ac40238e47049a424c0c2818f0286386a023c449089a00bc2038395072600ec72c807f0012014402a804f003201e40df8827027900ee0178047072a04fc004803b009e391a01dc03b0e8a20e41238637005e0f2c8484047848e00bc00484111d6a1be474f84cd07f6101c8228e8b1d2e011c723403b805e0f2c01d863b1c8d050e07f80510726113422488271fc500ee09f803b001104fe01783cb001239b43c78e470df620fa02ac00900a201541268ec71c8d015602a884d1d65015601b8e8b0c6a00bc1e5800900a2015474f86ff1cda3b1c723918b1c36063c26887dd1155015602e802f001213342038e9704ce3b743048da108a23ac201bc02f07f63a7c00486ff0df239b475a82a709a61b42017c0090e9e3ad437d80090e9e3ad40178e471f2e1334035402f9cda00dc69a80551cb200bc1ef88d0805f00bc004874f1d6a04fc26686c1173504fe004874f00d63ad202ac0090e9e3ad402a81b300d50156004874f1d6a0154035c6f91d3d015602a80371a6a00240288cf7099a096c1d485eb00d60f7c1f88e8b1d2e13ec1e3406b806e34d402d8637006200bc004874f1d6a182c27e4055806e34d4017800900a2006402a8e8b00f6386c0358e9f099a04fc12d813d05424662035c3f3031e283202ac01900b618dc018802f00121d3c75a860b07be28340238e9700aa370c0398e1b031e1f3c74f878320f604fa02ac81d0d2e3aca023c637006208ba01bc201005e002402890571c4241840d78e591c36015403580711b863a2c1bb80f101da3a5c6d083d7071a119404f8037141a1f7c0a18dd4805f00240178e6d0076391c12682411a6a415c72c403b8c5a013a017c00900a2093c12582451a6a391c72c88790c5a3e5c099822080131a2c754803b1cda0024127824b1a6a391c0238dce801300ec736868b1d5200240ca81571d1600ec736802f0d163aa47018ff3099634d47cb83df1dd21e14723419582ae3a2c01d8e6d005e1a2c7548e030796103c2038d351d2e093c02e8ee90e7e3fac81784631d72062e34a8eb282af00ec736802f0d163aa41fd81571c8e3e5c265800882af00bc01d8e6d0d163aa40ab829d1a69055e03e803b1cda1a2c75481571cb2062c3c74157805e0fec81a407d8d1601f4754403b8d163aa401d807d8c6a0b6c745403b807646cc723403b805e085c72c81951a6a1a2c754860f049a055c6d0807d109a3acc112803b07f6101c7458e9700ba099a112c68b1d5200bc0ca8d35049a380c15683f10ec23a5c7d6844d232245dc75a403b842e396401781951a6a01f44268eb30d163aa412681571b42113c75886650c1e380c01d8201123a424441b8fad105e464410c86ad1d6a0a1c314918e80fb1a2c754824d1c0600ec017807500fa01e46e18e8b1c360f7c46587d51d2e1d042038fad207e0e220cac047081e06d47134157842e39640178e0302ae3ad47f98d35032a0b243ea8fdf1c3636cc8c541958d163aa470182ad07e21d8474b8fad0329055e10b8e59005e1a2c7548e0323221e0c3af822502ae0ab61e583df1d163e3426f88332076386a112ce0323221e2c3a28201042e39641128d350faa022470d818520dd085e156804d1b42080c8d98e470d163aa41208217044a34d402d8fe705931a2c754860f10750ab610191b31c8e1a2c7548241042e089469a805b1c0600ec0178cf5055a36841648eb50c52132c1d483fb080e3a2c74b8edd1196122c7f342c98d163aa4120860f0592380a156c2032366391c3458ea90482085c1128d350c1e380c1568eb5059336d48c842ad8d163aa41208e03007600bc31484cb07560ea422683fb1d2e3a2c117c2ad1196370a112ce030076))) (q (q (ReplayFast.packedGroup 6 0x36bc9808f04809703c407480fd01da19b4104804b1b1a027c21a893d1272118c22b80851bd5012e1058469017a012c49e40fd8416082471d8ec9017a376207ac20b04121732071c34f233102fe1058f471e9637c478680bd88d2255204fcdf104be376204ec9ad1f6d026e69c809785be0c4a044c5f11b2d021e6d68f1b086a3c82042c5fb117d020e28485f10ba501f69208efd1da608fc6af406b841608247248eab0482396a033c20b04123c34778823f1b09018e11e8f0a80b33c7c77e82411da5015610582091e1e3bd411f8d86809f0d2c8838677217d012e12f8da880931dbc91b8ec9048e3bb2023c0e90013082c1048008808719dc48f403d8b2612442a285da80771b0c95b40398b064314861403786161bda017c7231d6d00ae10582091c82394c6e0824104d63a8c3498eac802b160c4c3400999da1a942e6400581ee017c3924001801239f43458ea900020f8c1f58e9701e234d2000c0091cfa1a2c75480051a6a00ac74b80010e823e3c985804680031a2c0048005005e00ac20e84191d2e39f469a803300023aa40428dc300ee00dc02d8e590ca6005201bc68b005e0024002802b0832107469a80371cda39f475486b71c36140401980011d2e02146e180871fce06140c98da119f2227201bc68b005e0024002802b083239f469a803300020154809868b001201f473e800120e23aa2015c495005d005602c8f990a02386a002c001001239f43458ea9115a3a5c0029175007500163458ea90c6e18cc00a8e5880030004758802b000a34d2015c02b1cb21a2c7548cf7049e093473680371c8d00160008eb10056396401780051d661a2c75480091cfa00e4723824b1cda105420184131d163a5c07684631b42010c3e98feb205e025c0338e1a80730004024402b8d1600ac75440058d163aa40028e590057091c1208d35108a391a002c68b1d5233dc01e803719fa391c1268d34800300bc0048e7d0d163aa430680011cb2091c12082451a6a391c73684151f96100c20980e91d6a3a2c74b8dc308620e3401587df1b423e3c70782d70546380a000c02f001239f43458ea9000a391c1268d35082a33f420184131d663a2c0008e96800b002473e868b1d52013c4268eb30c6619944588ec71a6a012c6d080390fa61f643ed8feb0eb600147458063228100f63458ea91cda231401e404f8d163aa467b8017001a01bc69a824f1cda3af410f85eb0bda08d410682d0806f189c88c821d001e003414f82370bea08341688232805f002473e80371a6a022475a804f1f1e00bc75880391b4201ac3458ea9049e093473682a51c8d01ae0358e8b0106002473e868b1d52183432e88390e8a013c7c780891d6a00dc69a8033208e12b47e08dc3257a0ae2017c02f0d3a3ae2044c02f0d163aa401b8d35001239f40278f8f208e12b428786fb10623a7c7368eb91c0617640d9855681071a2c0418ea8805f00bc75c40838c6e1e42017c0371a6a002473e868b1d5200cc0278f8f1f8a3a5c2198da101ea3ac4044860d01063acc319865d10721d14042802e81131a2c0448ea88107002473e80371a6a00cc0278f8f0d163aa474b80f50d1a3ac2035c68b1d52002473e80371a6a013c7c79047095a18d40358e59048e0b3c74f90710c6a017441a88391fd61d141dc886309c206142a9406b806e34d402e868b1d52002473e8033009e3e3c7e2860d00d63acc4568e9704ce10cc07a809a80d700dc69a805d0d163aa40048e7d0066013c7c78fc520fa370c041902f0fce1d1c03580091cfa00cc3458ea9086603d4042809b9b423ac4044c24d19ba391a041c46500d71a5c74b404f806e34d43458ea9001239f467b87df009e093c123824d0cb239b472c8e47206a3a2c8a080631d66213400b800d21b63af481282d080c7412c2318dc301d63a5a02ac05b00b239647c68e1a809f3ae441b80091cfa1a2c754860d0cba18cc0c540479d621a7c75c4037806e3a2c0048e7d01da03a40788da11b8600ac74b4037806e1e42022c281224900de3458ea9006e391c0228047048a39b47e58eb5009e3a2c038809b036a01aa027c0091cfa00dc723868b1d52211475880ed1b4200e43e98feb01d203c44764047806e391c0238049908a3ac2023c0091cfa1a2c75486370c1a197441b8f8f007200ee0768da0806f1a2c7548637001239f412090870d163aa412080091cfa00fc7d688131f1e3f1401b86771d6100de3458ea90482002473e860d0d1e1a847598e970992228c6d080e31b8500be0728dc2805b12642d4842120f1005667e8eb2801300240168ea91ffe3a7c00a8d3501d203c40ea402d805a3a2c00a8d35001200bc1e5840b1d2e00dc723803b0fc21d4c0238dc300c61194027806d034603b46d0809f01b207a480b817909c20aec0248e5904821f92024c02d1d1600bc0238dc3002a34d4027840b1d2e00dc72380630c1e33f404b8048809f005469a802f08163a5c0168e8b008e370c232840f1d3e1434272809914da14d424140499d6623141334047802a03a469a403b802a34d4017840b1d2e00b4745838d01d2370a01bc009107e00bc00a8d35081e01aa016c0151a6a0f141ff802f1d51005601b8ea9008e386c00a8e8b00f63ec200ac009006e3aa401d8e471de639b467b8051008e386c76a8e590486016c10180ff1ffe3a7c0cc8209020e) (ReplayFast.packedGroup 6 0xea444740bf817e00a41cf84d6875326dc1d488c687d305548de877b09e10f9e8cc838d069e25b21d3c00d074d08d611a90d4871b0dd41bd90c30d8e3fda11ac38d0a8e08d21c6c03d071a43fc2a94371841241b20b1c37b06ee1b742ee816309e902a63918597039216c401e80a90d120f041b884cd097e44f482a437186ea0ddc79640a98b2e07242d887190e3e0ca41b1837103ca49c405484c2878b1b0c181858d0c2d0e3629c8235846a144c14e4235846a0e444a14235a202234a117c5ab045e1dec75f4163901e1f3201ec03d20861c8c0d283c906ee3a3201ec5b102c608d4391803d12120f141c6890c878b14fc86a43b98736455a1dac1750dd24a7a00ec6c500390ea61ba837b0b16043c3809256872b09ec188911e871f0e344db41f3872607cc35c91b925f219b498a8fd8871b146414e43898412202427843539fee1c5216dd1070cee0b5e42e87ed0881058e11a837506f623e424985b30daa263c0b188bd2052144c499858906961b047fb90b082c7124c11a88f90b661b544c7858b06ea0dec16b88850a96026436090ad10b6200c25e8107096e06e428c816285af124c11a88f90b661b544c7810f0b160dd41bd852f215a3fd425c42cf8d721c4c33691b8859316441ba837b215a0b163608ff682c7058c4c942bf8b96019a15bc5ab038a0dec1bc851b13920ada15ec1c506f60de42b3878103d90ae618692cc856f202411742ad861a4aca153c6c1256d08d611a84b2854b1f0431542a3813206e2150c341038a0dec1bc87c10f8a21548b586fd24690a7e04c81bc853b0dd41bd86c10b123fdc8ce428f868248d4379916a846b0714289853f0a8a152c11a889f113208ce2d585890465099e1a991a2846b14fc2a282351002099c28985ab045e20443c08ebf131e07141bd83791391099e289837506f6274c126c6c10b1212da11ac5450a7e144c40482350ab208bc2c489d2846b151429f82350b5a16ac4e642359012144c0e2822f13a608ce1ba837b06f21b04118d0a90ff508be1bd8377028e13c2112c5b7219d088629a8a52842f14d496d420f9e3e36041218f0a841721d453d420986f20dec3de4091872615242cc812d2262012c70f84a5094602f406280910403197c20e41f38b32486c7ae810710be48f470f41d585ee0bf41788a3683330d048e392348113055c6c580ae8107020c044402d8c7e186c019838f11561d0439f8f8f1f5a1e347f58edf1fd208648049063077245042c3834304b209d4162802c832b0a1c36186d11cd5064e90381da831f188c33380668013002415b418b80120fa2048c0090121061e004891082e300244c841578012214a061c0090185050e00488f4827f0024478413d801205c2086c00911c903f600488e081eb002446d40e18012235205fc009119d02f600488c8813f00243c940858012117a035c009102d019e004860680530024014405b86c608d202ac1330a92012e3d485771f39010e0ef81e1065215a40fc40318922178a015d0f921aa00862c9855280373f5c18b401381d2074a004c01301d2074c004801301da03a448a89211226082447180d500aa1a7c6e2401380122454490820b0036082401080130d421a6c021892500960384471802b01aa36dc6868dbd1b7e36e4341803100b611ec81b404b8046004a021c0130d4219b40048919122a244c490801b0042027c07088e301e602c477389710f3500ae00489151242244c22a88e28027002448c891506ae244c19e89210416006c10480210056038447181c50b5a0354009892500aa11546db8db91a1a07bc07786830062016c3b98dbd09aa11ec80182308027002448a89210056238c06a801b004203844898919092e1c8c07980130196010c6f8402b8012246401584970b661c8c2f08597002500ae0048919122a0d5c489833d124224942d2802b0f8e3d540e980e50b06441c858891f1246480448d804788f63f3a015c009123224541ab926b12250026004802b01d201ac033402b810a24b449e800900561254025402b810a24b4004802b00360214496893d03a6239c06a820b001217ec7d580bf017a03c402340bf9bc23774350868f07cd02f605e820901fa091c11f869b1ba102f6004820b0412345c6878d110d421a6c34780f4810b01ac042409f8d3e18042f989c30cfd0216042800903a603a4829809e80cf019c04f40858012006c104802101c201ac08680f1027a02146e982411bde1a9434980be810b04f408680ed01e201ac0048209010a3a4c34980bd0ec904f603580090416394a086c06b0036008407080090416394c07ec009013e1a4c35380fd021a08fc68b80bd1b05043610582091d86374c05e8eee813f082c104809e80cf1a9403340fd8416082477f8e3b047e35da07ac24101e901ae34d869f00d503d611f8d7f1aea02f468a40858012021204fcd41013e3c2411f8d7c813f09341208d50810b082c10484c6809700ac023c69b0d1e082c104810d23d611a48f44009810a0024074804b0d4a1aa434a820b041247ac08691e9008e11a449e404780961a94354869504160824023820f23d604348f4825f017a38ca042c0ed0011015664a8d888097012c02a869300d5015633682091dea015407880e901da3d246f98db104be10d449e893908ca115c0428f408097082c07a80f101d203b407e804b1bda)) (q (ReplayFast.packedGroup 6 0x226215bc59b09420ada0b1c6d30b89010e161804302c50e3601e82ed05ee0c0c186897b12de492445043238b6a12841b280e1239607f494f82d78a2214ec84642b78a7613620b1c163007a276c2c182d707ce27344a381958b4a17420b1c16305ae058c15b84b5208605d40b9816d03a6055c06e844b081a160c19181df069e0c541c6889912d20c1c0ca438d853a0e344ae432386ea0ddc0838051026a1b4419186c11e6e14047954323913225e44b4830721bd0ade2c188f906820a7448482b711fe240c2d28479226e23a215bd1a9120621cc2d2830d0645079e1b286e92475058e01e82b713ae10cc20a8163045e243a0b1c03d056e275c219841513a226541ac80cb02c6079c450896f10d21f143bf8fc912b510ce01e82b713ae10cc487803d132a0d6401e90ab007625ba219c03d056e275c25085b5208605cc0b681d302ae457c206443190aa1f042d689d082c700f48d4884702c50f9e4dd890d045e0f9c4e943ff8b4a27321f4d2a3220d048e254816d02461cc2164c5a705910b0e01e88df0586229c16bc5a708650b0e466803d11be1694674804311b20d9401e88df229621b42d288bd06ee0de440f882b1f261cf416b868108e6034414482c285af16d491982c38bba22e20c4c34124f1010e02188bd008600f446f85a305860fa445c82d706c60d641bd83771a9a17140c48141103e0bb440384ef0dae0ffa161c043114e010c16b803d11be0d942d1837b06ee06242e282ed103e201c27784f10dae050416188b907ff3b6c18188b285af010c01e858311bd07961ba837905ae4a420b1c43113ad010e0f281630086078c89c832b0652031c06081f507fe105601e85830b1a27021ffc0b1007a0dd41bd837907fe2704487894b038a16ac33b87c10fd611021ffc5a305921052118c15b02ca055a0fad225089604340fa404382c607941ff80430afa15642af85831ec608c2021c043023a04a4083837506f6111425c87ff100e1054095803d089210c6218896e889304ac08e8129020e0ddc37681410892113e225887c888b242422581d2808700f41bd8377088a275c48489b70b4610540218141128613c47c49106888b00f422289c108a2113c4ca4451807a0dd41bd911b12de1b1c4a584b71fea4422227c03d089b0dd41bc80b1129619dc4ad84410f423b9a222c5a306f60ddc20a911b088a20242788141008610c4477444586ea0dec4008f55096e1b1c4b09107125d105605880c70182104c16dc37506f223a416d88fe87ff07940b185ab038a00f41ba837b06f20ffc7b1911b0afa02c43e087eb0592252c20789c087ff16ac0e28433046300f44eb823112dd07960b1803d0b3a46a40658f63079e033408e815f03ca243c20a89d712de071411841e5820e1114224415f83ca0ca422581f512a6057c1ff810c8897037c06e802888930dec48488b511dd10ce0e2843287d30dec1bb83e8888b07142d1843386f20dec2c186ee886316241c64415807a16a44e8423186ea0dec1bc85890d8e08c2209c10d2085058e0b1803d1142160c01e88a10b460dec1bb84130dae13bc7c28823007a1714450441389c210cc4418415028205f41b28412882b00f445085a306f60ddc21884f102aa1052219c03d1142168c1b1841304660b24439443186f60de440487bd038a10568218872882700f445085a306f60ddc1bc84f1046a20340e2873910e616e48e581fb0d020344239889281130c7c1b0859b03ea07ec0b5857302ae0224206431f81be4522164c37b06f20714377424d863e1f020c4c3410645058e126814702c6168c270841306ea0dec1bc858306821bbc19182c919c233ac0c484cd19bd104e0a0904311f110462c18d551f010c8e1bd8379055e0c8c377440f8cee11021fec479138d09360b1837706f6168c2788f85104633a2117c3fd03a5058e126803d11be275c0b1890f045e26520b1c03d132a074c82180730282058c4bd816b02ae0374206c09f20a90ffe2b9808887fb037c1ff42c9807a0dd41bb8ceb19ca0b2467043fb820e0f3a164c3fb0a9d093615b85a3049a24da15bc03d053a2652126c24d104108ce0a090428153089c166403d81520adc44283fd007a12b41bb82330386071445e88f9225e101c4ae86c70da23412119c3fd0b1202a41648993007a25fc28b823311f2410c0a0840f046908ce1fe82c90152264c01e897f0a2e08ca15bc0a90592264c15b88bd03860ff42c5810f06ea00f44bf851706f612e43ff8379081e1f0215bc40d07fa0b240548993007a25fc28b837506f60ddc15b88f9208605042c484b90ffe201c278840f8b52262a206c59707fa02a408381112342257215bc3fd059202a415b899287fb02a487f898e86e30dec1bb8370849b20041ba837b04990b2605490d50a72263c2c4851306f60dd436084b71006216c1648985221224ca164c0a921aa14e44c785890a260dec1ba86c1096e200c42d83fd059222f21fed199067242c21d4d0d52086140c0d2438f8846019a1c4d2510b22268211ac37b06ee0e22054c38f20ba0ff411a83a9136e1c8c4af90a301510ea6296829c871f417411a90d521f20ea42c9838f13750ea628982350a8214e41d4440b8f8e49e2204c86f1105101e0e9908d0889100e42390ab11311006223913887ff037404f83ce87fb00f411a905d13350fe6917846c8753) (ReplayFast.packedGroup 6 0x4ab442f4217861a085a163c30d055d0a762c1829c858742c47c58d2a857b3f24150c77f053f1f1440f885506d633a437e8d44853b441c7c5860284ff0bdc157423386b24b447e442258f5e1e8c1aa8227058d08261cd914e80871664061839f1c3d00f61bc8377008600f4104829d0a26147c2988225057a09fc4d389cd046603443f8847508f2037c04c914f072626ea119c1d30411089614e8513041208941da803d0a6a0d94021858506ee0de414f85a504661fc42e380d110563f4c39e8409110908ce01e829f0b4a08241b284792296089414e803d0a6a08cc447429f807a0a7429a820906ca452c4494225807a0a741048365044908d63278234853b010c01e858503860dec1bc86ef0412010c01e85850b4a0a7c4c5834d053a271c150897324f20bdc1aa87c70f9a45840cc8fed0eda3d543f7866d0d7202c492885c9020e11d491c89b108b63eec1ce839f0846109415bc17106450a868a982088467010c01e858503860dec1bc86ef0a2608ca14fc3ff00790a3e3b5881f10aa466c91c85c68467010c1a6803d0b0a070c1bd83790f8208cc3b5881f10aa041c8cd85c71eba1c4c05884750d7219b41924209841200f4147829f0a3e243214fc28f041223e401e8043053e0b6c29a886f10e61874479429f8412010c01e858503860dec1bc873d120616942b3428f8086082401e858503860dec1bc84010ddd0826021803d0b0a0b2401e85a7008616140e1837b06f20a7c1a685670f7e08243ba885f10423d74003828f131d0a7e02181c306f20dec01e85850b4e1efc42f82a121ee0a7a150c03d0b4e041c119429f80860d3402181c306f20dec01e85850b4e1efc42f90d1008600f42c285a706f20dec0e185670eea076c058851325ba082441085c708ea1efc42f8fbb230a010c01e85850b4e0de41bd81c30ace1dd40ed82091042171c21a8985051f010c01e85850b4e0a8213fc03d0a6a147c44f424d8a920a7a112d14b044908d67cc83c900ee375a119c04303860dec1bc838882f30cfc0aa85ab13b105161b186e10e410316253827e807b031401e813991524122048d1cb094216e46eb82d70a1500f601e895b132a031404889db071a04e43d786e912f6410c36b803d02820b34113892682731f141b74091807a274404880c5807a243c4e885ad008616441bc837b03861f0442a87c5007a26541a682a122d60a3c1c6837113b502462d48233008616441bc837b03861f0442a834d012208d437887108123010c2c881c306f60ddc1bc84f8808700f40628995007a031404889d70b12010c28c89db0a5e228425a890f038a0dec1bc843123390246062803d11be010c09c89db0a4a22844ca8091138210542269138812300f406288df008604e44ed85251142148c04889aa827300f406288df0b3607240218513094216d42bd813920422ddc314824d0d9e406c2fb91470a0e059c7d5803d018a237c09c9021132a0e3430e897b0d7204b42cd921507f904e6062803d0b6a237c0e4859b094215ec02185130586243c09c86e9228e27440a085ad132a0d641c6834113b104e6062803d114225ec17e80430a6e26ac46f859b132a04e415b92150d720ff209cc03d018a2284161890f12f60bf40a280430a6e26ac2da88df0392166c250857b0a260dd41bb8139062a05e404f83bd1cbd05e62da8017084e05e48188e2b073205c2161c0c5007a010c4508537135616d446f81c90b3612842bd82c302e6003c05683e687fb10540cc42c38b6a3f82126c03d018a237c0218513026d07f62449284826316dc07081fc818b160c06288cd058603140218513049a11d423c847b118e230404c83fd11b214a446984a107263e7420b813102420ef401480c3084a3f62201d1b31a710ff628f8042849b03142d282c300860dec1bc85c7103e20ac39e85290a3e234c46c861d117222f4126927887730cec93c42c3818a010c29a886c82e7166c0b980e1013e0ee2062c04306ea0de42c180c5044a166c855853510fe0b0c298851f1f024154443889f10ba02c490a87ed10ee103c44742c3844a42ac2c1851306f60de443f85310a3e3e04443889f10aa049443981c5257d089629a82c283cb0d042c185ff1a8900261b28008818b160c021837506f2031411281e52156446c058840310ba1fb41fe843a8807089402181e521560314883894283cb079435c80c50b060dd41bc86d103c644e419c80b10e2221743f684410fa219dc49f41e5818a160c1bd83790a3e07944b482bd1f021b0c25a885f19e224242d387be83cb44e481080b11326251c33b81e4844b14a402140c5818a0892200c5a51205089615e84b5044a169c16dc5291211089625a81850b060dec1bc8529136e100c4b48909044a3e0215ec51f0889031689c80c5130a111c4c9851d012225fa062c1e3067204b42c1851306f60de406281c50b4e0d6415e87c102821f146c781ba818b44e405881e30652160c062914b08020b6a1ffc5a307fd03160f183292272112406680c50a3e24342dc810d03f1112628f89ba83eb078c89c832b0652031c06081f48123121c048415f879e032c2ce80cd023a057a222c52913a510ce1778198844b071487741378256388c88d815702ce02340dc41258b6e1284092813707ce457c0708029077a08921f3c5b70942166c0e481f712a6419c07042c38a52))))) (q (q (q (ReplayFast.packedGroup 6 0x161419f82ae8313002c2db8189024614348a981d5062a0d94821924702da055c6ca84350d3e399a0c4c00b024a062423c81e71572182c55341e788f2079c1ab85530122497c61b41e7867e0c341b5856f0f8d062623c8a2d13de0d5c1a0856f0f8e4a3c0c4836b147a292417681e683230bd42e44125801604940b9c173194211ec64b417388fa44ea092c00b024a18640b98c1b16aa328413c8d0082e711e45ab8d0110423d542cb412580161864311915302460c540ea85bd0a7607ec092819101ba05ca311c00b0c32160c3118c1b19422b6c2d2834d24be14d42e28ca3103e20843d1876d1eaa07648cd8f5d0e26042c08486bf0d7602446398bdb06b6096405986710c5708ac313c26f08d209b2311c47901a51866528847914a518362c28581156d131e7ae86af0573466c8c280b9016a19bc3398408833720ac39e82b88017131c0cd84c7001618644ff860d16591866263800b0c32085c4fb461f8b4a2cba30cc4c7001618344fa860b86ae189a2fdc73d0c01131e00584c718362ca42d3844d176917768838bce898f160c005849f0b8e207c410877f1eaa131c7e48ca10b2f441c5ee44c7893e2d542268b16893f16942d38b5684bb0d7c2cb400b893e002c12e8583145630bc2d285c7104220ac7aa873d0bba303c0488ee484bb127c005860d06ae28645318583067a097224fc00b0bf6182c263849f1772441c43081230e7a454c2a9861e893f16042d28603103e20ac7c9873d093e113430c44c79422131c516460b801617ec1ab860b06ae188c50d86278cee0052311c5810b4a180c40f882b1f261cf424f8601142a0ee40918a128c3f21a42ee8bfc8c0f441c54d45fb8bf6183c3038bb907222ae2303c5810b4a180c40f882110563e4c3b6873d093e181c8b386198bba2eca307ca110c130e444f145fb86820d5c30483570682160412e85fa8c1b0d5c305c3410c1314d418692ec8c0f1774558460186ae49aa2ffca1122ce278a2fdc9ef137e286a2e4c33f24fd002e00585fb044217244108f55224e048c62845fb8016160c2d285fb0b8e20847aa91270246313a286c1230a1917ee0058583024617a62d28603089a20846948bc28b7b048c18a85bc8017002c2e1cca101a72b741c88bdc8017160c2fd85a50016306c56d89830b8e497c29a881f1042328c97987a30eda3d5435f86bb233649448c2810b02120244639835b17b609640598671045609b413780d30d061022005c5db0bf6138429a84210b4a160c2e1881f10423e4c3b68f550bd2070c1a6916724aa076c0ec8931017202d408487130dde1c4433786730d761eec20a800b0d06034c22245e99fa22a8224fc5b724660a2434085e881f73d7405c80fb02361aec399849e8bf7294c2d28a51089a285a2f9c0e103f117c619e8fee889f0bdc1f4c34107d10f9e8ce8f8b092507ee2cd85b707ce031c4a941238b6e048c0fd80c70182112c07081f683f716dc0918135089e038422581fa8bd303442224135869e04d40ef45db983a2ed460d84c78b4a11320fdc1fb0662131c4a945d9868e37fa048c1750dd202422e9c7691b0111162d290c882df15a481c40718b6a48ca036c06d00e2433a022c16f0089092e7c882b4841f3e0463040639e0e018c122923e80c738fc11e8e5080b30164031824504963b220cbc20f088a357c1238efc80c7018c77641818302346469381971a5d17463bc877f0eda3d5440f93028b7b1b442718e6a8b2f035427d452b8a561fcc8d74587826649ba264c6cb0991141e250850700f640c22b3c5611a55157e8ce8b6e8ab31b5c09c455386aa0d5c60845378a522bda237c5a5084211e423742c9a15a14a4164452d9f6626a493745278b8e34a441045239a521f1a28dc53116bd145e2c2857f15bd13fe35485bc89cf1ba4273430789fe0c1a287c503208514368a9831503aa39ba285c77f06820a7a284c2f7033113f67538e451d1237e469944fb8b4e3e8a273c50d060f472c8468dd6815b19a4056842883ab139c0ea830689f314a460f44e783aa139a278d19d166113be2d38b6689cf0c341818a3489cb1694161430794860c1c62144e38d861b0462944df85fa2e3226acb7721ba4082269c27b05d5134637586e320151116222820e89771b0425d414ba27e10dc0a58f2489930e7497b44c78ada02ba262c82b0e7a4a3a252c1670949130e29a852914d512fe2948b58897b15fc2c08b6889731b1c5b444b389262d5a253c47d0a4d12960ae80288927169423c910a8073169423c8038892329bc66b8a728917478492b44838a522fda0c9c33f032509863ce833b06ae096413087b288e71b5c16643c586b20f12236c5472625117e2c4858d1995117636186c118d910c62fc8c62872f0e5c22b43258b4e0c92204c409086111462d28caa889b160c2e384499f16441a223c54903e511161278d5288830d2c16142db820a00a201ec35905b5001601e8004887700f4421422b807a08aa005c03d001510c601e85e8882f00f44174415807a1ff2207c03d0e4d102601e872e880300f439443ff86ae2ef21fec35906ae2cca1dec77f1f92331a041c0830a110ed68558cca8733169457c438d8b4a29b21c4c39306f7155496e4379a3ba242a1bbc2f925750dd692e8c6286e30bd48ed43258b4a2dc216dc355169d0b3e167871085af160c3698d008593) (q (ReplayFast.packedGroup 6 0xbe652482f714a503de07b843a841f0bd494182f8815b01a418d802500160ec410780ad06ca16e482181d3248e007c0bf88fb05fb1c0410640ad8b0602b2107cc89194a24a41da40ad8a42168c22e83410d4609e2034c31b001610240349043003e02b20cfc6dd109502b60e985b906ca0c6c005820f0b36040c056814d8dda10a2034c31b004a002c2c183750b461484073881f1042208c3d788070eda3d543b38737093640f4623814d08c21b7417e8125230a067c08582cd09ee4aac30883df048e01a48b7445d8d3a2d521bac37515e50c6e1d8831b08ba04d6821831f03a605ac0ab8135089513be2c1929089d71fbc674445d86360ec4044820f801616ec2a880250a6a160c3688e9d08ba039c4108f550d82083a1d9c5eb07650c6e20483b1004a13bc18d8b5506820b0c334431b804a1024277800b076213ac8558583137a0c6c1ac82c3194513ae2de8ca488df0d8c39091b505d51026012800b08de160c073881f0efe10242088ebf189d11be652843188622daa204c41116790ece344818a8763009400584eb07622b6c2d1861906ae2ada1d8c5970b06002c01284eb01ce208440f88070b46110c7aa8f5d230a18443b6919b24a2042408585210b4600944c18ca10d762f6c0598671076204e482186d708dd0ec61d883b30811165e2c1800b004a13ac012834d01ce207c3bf85a30b2e2d5405b82788b2f3afc3578c1a89d7160c6528cc70b4a110e29a830d0885131e1ae86dd1f9903d607a876a89371044562442f9ea617c207ac8071ed9027e080902c81130c7c04480dd01ea103404f832b018e055c09e90d881cf168c4d2402581ce16040058025085e14d43058195187110be2d1852107ff11242e243f9832a2dc2012c02501ce160400583f90b460b1c1a0841105862ec48558bba87f32fcc1a085a507fe09e2163c5a3058d085e24c8aa8804b039c2c0800b085e168c29085c510423d541fc860701ce002c10b842f07f20092237c14109ed00962c085210b461714410876d004a04248b381c310461d9c7aa881f100e3e4c5dc892b061a10846a287bd0d7613ac15c819f08de13dc02b86d9098d10be37c85a50d7a0d042c086d2842f039c2c0800b085e168c29085c5103e20843bf876d1d7e18dc23c8216885f1be41928479089a16f459040678d12019a1fcc58106821b52073c00b0bd2176c37f852107f20d3c2c086ff0b4617144108f550b720d942dd859703a6491c855847901ba04fc0ef80e70aa23a3a1fcc5810b4614842e288211eaa441c2c085a30a4217144108f550eda207c4038f9312622a840e1918524a2466c2b7842f02121bbc2cb849b09d60ae41fc84f685730ecc1d882b889d705042758dd701a211ba2edc00b0cde16042d185210b8a20847aa859708f219cc35785da8cdf2d6c5f085a7220e217c3f7866e8e0348c437645e9801617a437fcbe11956169414e45e98b02168c29085c510423d542cb84790b0217a237ccbf307222be237acef7048e3c62376d2712395097623c825c8dd7035465543798c920de2371c521055d1b562d186d386ae09e220ac72d08291afe8838bbc8d7b2ef41c88abc880310043a846b788f22ae2357c35f13791ab63e2926a89df169427746a386aa0d645a4469d8b064bd46394691867a0cfc552468b954e21bc5e946858d0201c2341c49f0b8918b61ac862c8cff188c5428391163919e619e8a768ce744dc58b466f8b021a8a147c34d0b020a3a334d0ab16d110fe2c087ef0f8610fa333c5310b8108b68b380bb0459199623e847914b90be617c80a88cbf1694220465d816608aa32cc5350a522872326c53513c1180e2d287f30c05192e298853513f918ee1a6863a8c7f1934909463b868e29ea31cd107162118de58e9167150918d629a85311451188e2d28602844b0bcc112417986ba05e2301c5810c05111623c8444860f140418344e782ea139a239c5151339066e1a68cf282930d644ec412585fa1c1205bc35706b22cb2005c19b0016298c0928c2f06ae02dc3168b66816f066c0058a63024a0c3461783570b060d04959916106d633143e287c701221e8c3d7876d1eaa3214893923518be184435d812315de2fac7f6925104b219c405980b7021208ac894826f01a21a046eb91cb028211ca005c12503360524005847b184a0d5c2868a5a83370494005847d029211e4613860b17c905260cd8149024a188c6178a6316ce0d5c316c5a70c31188e0cd8149024a169431183590c320d642d28a2b0a163f22311c9ff165a0b1e2c18357058d16f629a830d06b207ee2c185bc8337002c092814903f6188c2c085350b4e066c2e2462388f22cbc3058b1c8b7b0d0415741fb824a002c23c8a2d0313182c50d414983120f2c092800b03f630bc53189af061a0d5c2c18341256645841b58cc50f8a1f1c04887af0eda3d546429235224e1aec35f8c5f02462bbc7f68f4f021604242408beb0fee02cc3388417080208ac36d8149059907ee0c481250b4a16f40fd4619868217262c182788b7b1694286831b06ae0d5460782c3012230c2286c5830b4a0b1e1a082798a6a0b1a0fdca2b0b06222c1ab8341053e0b0c3d78a650122291c17b92790332458415787c70d761bc435f86c30eda28ec09189ed1432070c7f68f4f04b219c43dc80b7016609dc08d822b0eae44a400282cc83cf) (ReplayFast.packedGroup 6 0x11a417f80490d4a1a54037807102022efc5918bfb06ae0c0401d8613144216445fc91a915590406038836300b2123c23482ff0682084c050805d020217c43e387c90f3a1cdc93380b121e2115c390814505b21b5c37382dd00ea31bc3818ec5048e350a03ac4571f760e741c7406f8d4a0164247831300ea34e4891806e80eb1a54352848f01d247541354049815601d40248bbf164602745fa40499fae0d8c02c848f08d20bfc1a082131da6028408085f10f8e1e7493380b121e21c7438f82dd0d260122080c2ff166a31041ac830106d2184c51987c7187e46a47aa8f77157d01d605582ff068203bc1098075177e1b645eb40ef80b2123c23483131da502ae02c867d0d3e1a3c33d818b23be19b438740a59a863bac1238ec480bb34e476c8ed31d9a34ec71d81e11d961a7c34a86b500ba3b4407284631b461be40524095802200340c1405980b2004c04a4097a462281a04ac05920a6008c09c84ff01b2410c04b82e3012a03bc08082e30b720d940e584031a72087410d8de70bda003c106833706a241541e4841901560f8411c8503189620b42a7409580b6025204bc0592086025c09c40ef96fa19dc5d240ab97d219dc65c405b8156016c122824f1aa1016e78482431af9016602c80ed01de0394707805b012a095c182806f0d4a3dfc3968de880df34e435a8ed90502078202dc313012a016470780ed00b61a94349890505ba173202dc319012a0bb402c8e0f01da03bc0728ced1db241cc6968333050a0f6c13e814300de016a1edcc6f0da213f2199c68f0d3e2412142cdc11d463f74743406f8cee01ba055cf1d1aba091c77d40879aea35cc1ed8d6a80eb1c04591405b97d230b465c83b1193d016602d807500b21a9c3528d1f012a095c1828ed3010e084c5f8406f97e211dc5fa405980ea0164078806f043a086c2f5800d046e47ec04a406f9c2a025202cc33300ea02ac074809500de1a5467e805880df095c182826b23aa01bc0388237000617dc2f582130d9e1cb46a4426b850a1cb41098ed104d63aea055c07500b6025469c8ed901e641f4055825798ae081c12b40ab860a10040558bf08803084c7688e3b1d9e3b3469d8ecb0cee017423180a483c319a471d407585da0c4c1b180750d4e1a9468f86931fae1c7c7df856905ba1b9c2d78319012a095c2e680e9035e06d4827800303c2136c109863680eb0c4c1b18075092a1aa434b80f11fae1c7c7df85710ad20b7c16e8319012a012411191691bce13742a681b880eb01d4199c21b1b96023e007800d19b501d618982ed0632025403a809901d206d419986810d2a33f47eb808f00050cce03880030bce095c10984e917d101d6189805b00ea03ca168d07d009102565be80951749095e5e68c6518120fa462b40ab96460f145f1407586320bb40a1808304ae33b48c4918700ea003c055823705a217ac1a891390755095e04a8b7c811f023c12b91e90503084c396426b84d60a0212bcbcd18d6302422a8b42812b19dc200408f96fa2c3c5c28455175500a604a808f0051050e5b68143194d018e6358c0918ae02745a1405b80c63d0c347869f00b6095c0c2831880b7016c839871a84af0ed403183330d3e1a8434791130cda1004189890506c63f5c38f85710ad21cbc04c809301d206bc0da80031ec2078426b83510c6e31bc16a821304ae31945668af51bb51cbe33684010d36444c67640639e861a6c35080628e5b2c8c5df80d517e919a67668fdd1d95018e33684012226018c11b807500de03ca200cb991716338c5c2432f81fe4012174d12323aa03ca0fbc2e905c9036607281d280c3018420080d8828707a46648c650cd230d2082c10d0ad615a40fc81f7065e037c225814302091cae84e81b688d3088c5264281970a11a461d41218502048486c40a19b960282116c259069208b2234c46925d51ca606182608e4f2e2c13a8b8e8e4b02642a481c08e0b05ac061437186aa0dc236cc35705de1b641b3470184262c3a37fc099091203ca130c45708b20e7c212802883af1db413081d6840f0c0c1034669867626b433446f99c7610d47674637955a2f345fd863717f110be2178fc886f3072c0e9836520923f6c8e783788db31f143bf92928b1f08c40db41938b1e064a36ac6dd05f6055492d87b501511b4e1a0858d21d11af604680288d3b02c488d463f86c63ee476d863f0e41047e08f812f005103160b880c48ce72f8c05d8ae28cdf0bdc0bc4669a2d60dac1ab8b348c6f126428c801c840f0c2c5c54205840a081c3dc4609820e42ca25dc49909750a9624c82a48c0f16a42f9d19d1f12440a2f4c5a92265176e18185f08b7b16dc2f9459790921f1424dc357093515461a6897489e71e04446449b85e60d9a1dac3b50e46440424d90491fb643e482181d321aa1b5c28186810afa164c0a080d10a2615445288a191456298c5338a6506ae16a424c901d09e6203c3d345518e46410c82485030b2e15443044597942e278450d8a1f143a070c21085a9254246722a8c677076227a48f88a548937126c5288a19145627fc1198a62893744043078551142e126c4fd4551876227d404e8a1a893727a48b3876b08df1dfc7e48a5288c3084c505445d8176353c8b3442986ae0bbc13a8409913617c21daca691442296451983b186ae16344d943758dd211ba18dc0fd0e41))) (q (q (ReplayFast.packedGroup 6 0x3e54107c39f073a0ada098c61913c9046608c8131041e087408282570c1a2adc558835505ee12d48218abd157205042d1851f0dba11e42e0881f10561ebc39e82cb063a0da210ec20f026202b451589e3215628bc1f38a2c841f04c410784b504ae161410e886f181e0e445d9421d8f8e1f347aa87ef21fa1afc619420f83a2002c0568207146228ac8d388210eda17fa098c13104ae0d942dc81d3208608ec92380dd02b2043412180c301260d5413e8b808263038c09889e30b060d041078abd0b4643f408082c310422ac455d8f55043a1664277866d063e123c394420f8682160c10d8ab106aa09e42d28ab8840f14d428f8a30826304c42c2820714de09c4410876d1eaa3d3c10785a5233a110c5174207891e04c419f858504d609c4410876d03b602c4103826f81ca41248e586890d1a01d43648040840f20ac39e886f0b0a305451285a3088504c610d81310a5246747aa82068263123c098821b067e28bc609826f186d04c610d83650b6e072c2cc80431a4a144c29d830708461094103876d1eaa3d3c0838d450d723e541cf839d026109be1aa826e84fb008c829820319d909c62c285c5234e169461c426b84d6122413e8271146109f62908533185509ae289826b146207cc138c51d145109ae28985210a6607cc615420fa30228b2103c5850f8e20846988a2d03223042098c171026104662dc8365041e12d4082921103a6410c923823b01a20374086811f012609c4135858304fa16941038aab154a2a7c546851f08f21b744248118840f1694142819515a6081c54942858a26147c0e08af305030bb41f4427d95de2b542278aa684d7410c0e980dd021a024c0ac85b906ca491c25a85bb091e030c011813920a6080c12284570dae0e7c135854d038234f41768a97112a2a52138d04303a6037408680930b720d94923811f01a2484425a835704860d5c13885a502860cfc1ab85130a3e0704176817b06d61bc43e687ef0c4632242cb8ba284e30d5c12985a30a3e050a129cbf30c16331a121d04303a60374086809302b216e41b29247096a030c0119053040609146768871254e1302107c357041e090c13881d301ba16e41b29247015a094c077c135027e03ba129c25313da27cc4f0851f032903be2dc8365248e410c0bf890103a60d3c85585fd01de0aca138c357041e090c07182530b4a09c44f98583068209ce28f855c84e30d5c107824301c61434129c9ef15f2168c30c424386ae002c24783410486002c12985a50436048c13789e705ee07ea137c5a50b91094e09185130a6a14a402189f08487048c0058341091e086c1ab89ef154e2b54137892904b218042c186190332458457b87c50aca1ae433680430f723ecc18382730a1e16e40e58d25084a123c1b291cb201a04c434480c900e9083e1ab8585067e083c12180ad0472157412180ad04a5090e19f858506ae123c12185a50aba071e28981c703e629ba121c48f048509be18682f8848718f419f858506ae15742c283570b76168c11c830d12ca05ec8b08fed19a21ae433681ff016248047dd810706f5083e005848f048604e436b86e50dbe083a121c21b00160cfc2c281c306ae169413c81430a2614a40218a1d14961ab412c82f70f4607fc96f8897002a1ee47f680350c4e184435d867101f21972107c00b017a123c10d858506ae083c524925f061a32341218fec841f02f4247833f0b0a0d5c17b8fed016201d4137904312ca05041078ba684df4acc535426b8a3e14a457e425786c209ec188865084a7002c28f920f137e299a123c48903e5091624480df0896030c1cb4243816201d211cc5a3071908a63328a5a843b05ac4cf421b86ca0a2403886e902ea41f4269402983a6410c06e816d01c200a4829915c808716e40e58d25084a108c25084c902e20c8c28385e50276010a0c9c33f0b0a064c4c384351f9d04c609880e10a2212a4225420784b20d5c17982270be21f143e687a30fde189c2e041059ec6446c06380c10209080e247927280c309bc138820300c1078637d847b03c107c636e889483c30ebc1fa418b81f208aa0c3cf55059d051630c89ee8287161443541018b460d541a0858305ea1b8a077c1cb05a60bf419b409783960d947ed904903a6025c82140e58dce1b8405e8074817f0d7c0f840aba27204b42c740a58b221ab498888291fd902862cc80be8137123c6e4406f812606bc16d40638cda488202cc22904de18cc129404980b201245c5809b0092018a02ec5890549012602c804917322e141ab805d040e00ec3098591175a08bc54c405d80922e645c2835716fa016458781c500ba01bc34a820700e200ec3098baf0b222eb41808a992352283a037cb0f17320d5c7eb8baf060600ec18086130b22283c5d691a9153101765cc835718961c9c204404980b2123c04d804917c6308c5ae8213068609640e2835f015611a471d80ef0d4a1a54182806f0d860d8c0388295014209cc02e8319014a1c5c8788cad01ca061c06a885105d63b646e640a586c6051439086e705ba336405286d10d9e46a403a85ed06a2029c16a40ef80b2123c234809b16ba308c07783631fae028465680d51bb20394878871f0d260b42077cc4b01dd02ae1a1866d0d1e1a7c33e867b222a062c946409b891e410c00981390046414c17184690135012602c848f0156) (ReplayFast.packedGroup 6 0x1cf40ed8d4509de18e493c80b10d7219b45968b27165e473422d839506de2cac1c281e1166504f62c1834f027a43f4599853d026d04f61a0882110563d5439e8d4524f21ae48638b26808b0d0459884f1058621842d1873d166649e402240f780be03dc0ec410d830a04f40868abd048e30aa09ec05f06822adc607895124f2053c3e3876d0875043625081330b0e419460686b90a1103be28f8c2080d305542634045872a2c9a012c02514460044592862d17fd01061c9920125323812012c011004a010400580ad146227dc51580690b022162020c025091e01044fb80ef0b4e0d642eb89e30286144c0f98634808318b42c1861f088500962dd8b29144e009424785350b06340497a882118161db47aa810d156642b48cd91851eba494460f80b10cda1ae40838599019248047dd845b21e20114211839d04c213440bb804122b20efc03a410d8bae030a077c9f7145e169c1a082c281872ca42d380c281c302f415f40dd8b062162061cc1f250e0b0a034c4e1040d009e7aa8549059d0046034802700222ffc5da82571816041455983650b7212d40e99043248e308460e80dd0282056436e851f023e04345c180e1032a0bec60f8c1b222e030c1cf848f0d723812012ca27004a306a008c02700d216ec5ff8a27183a16942c18535015a038c2478ab30a56171460f88210192086c11d8010804f03bc0138069017212d462a8c51189e147c23c85a3226e2f0a077c069004e03bc51b8025189d03be01380691786096451b8c510b4a16e41b281cb091e37fc2c18535038e2b0c1a881c30a56314c07785c50122349440f8c43243e1dc2077ca370b76315409d898c80534b9c7ae8a9c804f01a4013802880b708d413491ca804f0d9412b823b2086074c06e810d0b72491c04981592296041402d922d024a03bc0134125a586087424a820881df08ec1b281cb0272414c9388d3d239e0a6a013ca91172e147c013405ba086074c06e810d01260d942dc9247023e05648a581050382144c821814103a603bc01380d909fe04e40119053046a016c201841908ae05cc0a58bd90cee325a013d04302820d942dc9247172e2de45c98b8d032a1b745c880e1091e030c5ca839f004d03be5508ae115ba2b3c548819504d62b6c32d8023048a2b62014c069005103868e990ac805300a40708a570a3e03bc4f48585142e294c821814106ca16e4923819514a2123c09e816b0272030c36b826f024904f65298a570a3e285c0ca8a5101de27a42c2904302820d942dc85bb02fe290c00486dd024a166408180430d72445c17d8a0a824b29548e9822e81c300a409e80ad06ca16e49239043091e0384382826e81c303bc056848f0b3214d40e980dd06ca16e49239043039616ec0bf81030012240402187710d720ce4092813b01c104965678ae10b061c4484f8124827b00a40e980dd06ca16e4923904301de02b4247816d02d604f409c80c30dce1b8416f80bd048a115c1d08f97065e092a0b6c23b04f903be0e980dd06ca16e492380ee8053086c11d800b06ca16e4923904302da030c0e980dd0b7a086c0918011091e04e437286df0a0602f4014845707423e5c1978f91062e0ad209dc0c9104103862c2898d08a21712064c5990eda3d54928919b1eba461408380b10d7219b422c80438aee090a008c599091e16e41b281cb1a4a010c21284230a760c1c0708011001a032409d839f0e52381433e86c9031e05c432086890ca90386070827084fb145c95780ad091e09e413e85a50b8a14ac40f8bdf0f46096463b835b062e2e54113862706ed09f692f8ca884f32b74550865f15bd09c66eb899f089509ae36e82fb01521edc38442438b320e2426e422f94aa1f5c50b421d8a3e4b220f3cadd08f62b620e8c5dd18e504c62cc87a9072648042bb860909b904662d2847b0ccd02d60f98cbc80d301a408c813103a230041b285b9096a410c9238c0702b2300c05a8aaf02ae2ec489c81950a2a301205ac11900d20744600813124222ff41aa84b5180e168c2c0833f016907460988119017104c60348119144602b40988aaf1bfe300c2d282c3045e3012098c0690232288c056848f0b0a0cfc18685351806169492f81fb19d230141aa882117fa1db40ed80b101ca04e205ac51f04fd01a608c8069016a02e409885a5208605640a081d301a216e41b29247242212d40e881572272160c0f3851f043a11e42e0881f1f26201c222868123961b5c8818195179108766238c6103e30bdc0f841e798c60f9c63641d18b4a0d5c2c18acb15822b1428f82f708f20d041bf85c0826348446248c5f05ee0fa45e340b982be027a05ac0690232074404fd04303a603742dc8365039604e41a88f51013d01a61ab8119016a02e4098800b00d228ec520851f032a284a098c0b90b4a04c40e3c3cf0012014401188648173090c51e8ac7061a08bc9598c66816b0d5c08c81c30b0a0cfc10e85a504f221ec0e3800b1476290423c84210c46147c40f882103ce201c3b68f5503b63d3c6a283e7017202d437986bb0f82127408d82b90eae1fc400284f6838f123c1ab826b038e050a135c33f0b0a09e41618a3f0a5a024451c81d50a62079a10ec35702320874121c0691479087619f85850b72072c51e830d12ca09e41b58c670b461f1c2cc8c690eda3d546928f4f1a8a108c21281070d72)) (q (ReplayFast.packedGroup 6 0xbb40db405f800e02d42c18035004a037402f802504ba034a02fc00b15b60d3465080d51f921de43be83950eda1e94639919b24a2017c5ed40dda34a002a05ac007004a00d405a92d50b4e002c07080dd0a522b7c147877f01f33f2465440dd86be169c0e2818522da35342e280d510421db456e834d01ba0dcc07b40e199462b6c1a682c2816b4b54005835f0b4e04dc289916d01aa010201ac011004a001c05a80fb006a182c0058341072a2c5493c87cd0fde19fa01ac0070016004401280b501c212b407d858306ae061447e8a83072a2d2417b8fed16360d0493c87c70eda494401a835705ee05ec35d93110c221f143d787a3038609640528671016609dc08d822b0eae09b4002840f0db60b32070c0fb0b06038407c860b14ee037458f40f986ae03e207dc00b234a002c09583410b060d5c71181372236144c0ab808d02ce06dc17681f3055d03e61538b6881c30d5c07c852916d2441454340b58022001c5aa800b016a038425680b514fe06141a681c30b022d5c24f84210c460a3c3e088210eda3d540ed80fb03b1038653f8b5516b242b442f87ef09650376856885b10061b041a6858105920b0c44490b4816b04dc8d2911b0a862d6458b80b116a611f41c3843c802b0d342e84007800e005401280e1021a042c247835f0b4e0d0406e82a10a263f2457c8531016904361af85a70682037415e814e82170d7c2d385bb0bae211c248858322da171406a88211eaa467466840e1800e0054012848f0b4e03845708585069a0b0c6578cab06be03547e4916d0ef2144c0c3821c81c30d7c2eb8caf258615fc375916c818b09648874007804a005400380c5072a03840c2835f0b0603bc28980610942166409984d90d724ada030c58306820d7c2d3810b03de3f247a6853700c21f1c294876d138a03da085c34106be169c15040ef86be169c26040e1908e03161af85a701de12842cc90ab0b060384289810b1f92051406286010aa21f1a085c5130ef21dfc3e286010aa21932077c58301c2196411984c281c30d7c2d391450b8a035441585fb018b186450d40618c021a2a003c015004a001c85585830b3212842568061030a14f42c38075018a14c464c40c586be03547e484fb0ef215440f340758b060d7c2d3916d0b8a353406a882115ba26243b6834d01ed018625080610a2608847e487790aa214d44f440618b6a0d7c2d3916d0b8a353406a881f0282294c5ee87a325ea09640868c74800f160c1af85a7008203547e4916d0ef21df43bf92af0eda3d543d2881f072a211c13c834d03b2076c7ae800718ee2f7c02fcf551eba4614308803506be071412c80b30eaa19c413686b103150106654844117b900560128011002a2d6c1ab848f00be175c5448585067e07fc1b681070f8e1f343b68f550fde3cd4058804116c604645b8405f96e64b3c2bf832508d5005600a84a102e6017c099853d20ca1ae41ab889680bf166425081732156017c289864b0992121c7d983930d920eec070405f891e0d5c077858506820d5c02f80ef02e21f143e381c303fe16943d1876d1eaa041c1b98a01163a3cd438987110212042c12c80b1016619b433a86710d721aec7028fbb00c20e7421180c500ea18c420b8840802b063c0cc817304060e5400a40f98a522c7a00ac1f30682160c1ab8fb71f9e1f143e387a30eda3d542af8357002a4adc30883410dfa14a435d8a87163e2d340e181ff1e6a029412c867101f200d4059862a840707840f9c58306ae16941538b6e83c30d5c2604199908e063e0b992b90b060d5c0c78a030a1a2dba0c7c357031e17142d282ad1401063e8f1882082e7160c0c7819914fe05cc250853d0a5a16642a88b53104214c43414173869a05cc5ac4199908e063e4fd8535031e29fc92f8b590a5a014e5a98b17091e0d342c1849f16ae171423d882125e61db47aa86b92336494438980b1020e097c7028e3b073a014c10f418fa1562d6424f817785860d2c58b4173893e0b0a0b8c55d028619e20b6c5850afe2a1a0b5d1c11e99053e2948cd0827b02b452b410d84f60dd2077ca850b4a130202fc35724d60dbc18689f4804b01140088b250b4e00945ff83590b060d0414f82c30efe3d340f7805f180e147c157830b16fd017e02f8c050682253c0c2861d17fa49e417b814f0f8e06643b686b90876408455740c384f60d3c095911b04621caa022c011004a01142d3858301860d641a0829f05861dfc7a681ef028203bc289851f0a6204f40b5810d02660c4412683951855043601285830b4e0d041618359053e1dfc7a681ef02d604340c98ab115360bdc954416b8682061455d8957187a03dc1ca876d0816304a09ed1a50a3e144c2d38341058604dc61e40ef8682169c1ac829f0efe3d340f782c30b06071401281850b8a07ec41082ed05ee0c2c3b68f5506e603dc6a286b9151e0d3c09590f3234a304a061c0250186144c29884f901de30642c38c1b026e2acc1c88bb48187004401280450b4e160c2e288210eda3d540618ab3069a076c0ec90ad183e4614336810701620d342c18bb50722097c60d848f0082306460e847b040638ea061d1a5018501165948341008a04f453c816b0a3e14c45998b2b072a14b45938b2d24f21f343f78623165d05ae0b5861f19d105ae09e8a790266160c1a08821104a20ac3b68f550fd2) (ReplayFast.packedGroup 6 0x187453e41938b0a160454140f98a9207f2014c029026203e40c98bdf183e0d7c28f8caf19523f2406a877d0f4a2e5406284550d0a31da0ccc35f01aa11ec27d41938a5203e20accfc90c46306a07cc0290262169c28b85c5103e1dfc07c80290262169c28b85c510421db440f877f000e0564940819e82b3169c28b85c510423d5400390c3158504c604f8007041229fa014c13102b200a42fc80071792161404f8007117614a48a240298bf200a20c5c531090100a60ac81850326062c19f858506b2169c00381cb03321db401487c70dfa45aa0c9c52903170d642d3814282db0d642d3886682b317e42d38007159205643bf81d1158d056640f8d2a8263027c098815902da057c0c5801d16d2188c5b7416d82da064c10341598262027c541800702b2082e3118a84826304c404f816d02be0cec97081c30316007458f8b6f0b4a171c23d8b61166218043e381d701621bfa0afc09f041504c604f816d0262064c0af420b800e14a45a04209967200745ac4207800e2c4c59e839114f5080e8618ade83a33f2401240f981f2307a0cfc0251f9231420cac36305d5064e0c585c50b4a00745b7418b904220ac3b6873d25022244586415f82da001c54285a50b8a05664108f55041504c604f800714f62cfc2d2812b004902e62cc857b084a028204fc0b903ea001c04f412b86ae050a094c4790e9904965ed87b3183502e60c980b902be484425a8011024a32bc5fb8c3d1996067c64841258172410c0ac81d3089604a41b285b9248e024c008819302be484425a812b03a204c4289818b024a0a040e0413182620652095c5a3186230dc23c812a832b32340ca8bd4832700442bf80b902be484425a82030326430c42f88610fde1cf410384931956154c01d420797de176c6524203a08600440a090c310aa201c2ac9194832715fc60a8c33184230e45de82ef21d61afc21084790cee00e425890e08257160c3a6401da5021db441085290ace007207bc59f08e502e6008812b068a070c07b84b5242202e46488bf7187a32bc13a835b05de029205cc12b01ee12d400380b9040504ae07b8011096a104457e40f780224a5c2bf84b501ee04ac0c98aab15f20a7457942038022080c908851f0b46081c0988c8c840f11e43854203a422332c0e8cc870a3e04c20c9c0f7208605040e980d10022484428a81d1032604c456a41d1a42204c4569419f85de0fa20c9c51508f210842e0881f1f26201c238922f232905c635b8ab682630bc40cf412b800e02e207bc5a3073103be099872480af02549718fa9019d0116410882b0eda1cf430092c6800f03bc0958171050e004407b858300a603bc09984ad000e168c02281850a3e43f4410882510561db47aa87e90e7a180453f88f7258a0d2c8c292e70386076c5aa866d0d7202c4098848f08b62d4c5ab8fbb070a0ebc23d841f07ee1fc43778057093a10ea0b8c287002203dc2c180070b46011428f8b1706ae05c207bc287000e147c07b412ba34a014a07bc58301de014c8d28287000e168c2e2882b0e7a20843b6804506be353440f916d01aa03bc2568053030a04ac1af828700a60614553834d01ed04ae300807481df0a1c00385a309c20044022805301de04ac96785830b8a20ac39e818f02e60d5c30080c30325063e543844114ed04ae14380070b06147c143804506be03bc00385a300a617146a68821105605547aa873d040604ac1e780c303a218040c742038406180413c42039552467455040ef850e001c2d184e10022011407792cf234e20844158f550e7a080c3008172840742b458f41f38af21dc2077c287000e147c0778287008a0d7c2c280070b4645b48d380d510561cf4300804081df0a1c022835f0b0a001c2d184e1031645b406a80ef008107b65b58b0921fa0c2c96c419990aa217c3bf873b033107863b680f683bf43f465241cb8b060d642d386ad01ee26020ccc1ed01ef1dfc0e281ef040a03da0c9cb1f25624aca0c7d19d17a9030e18880c28317147c24141878b4a2a120bbc6c115bd05ce0bb8b5882cf059c2e98d5e82cf059c93e8ed282cf09243b48eec829f4b4c33140fb899603ea0a2c52917bd04fe24780c8826f0d641ae8a428237168c19241198b324bdc97c8453021b128c05e410b8b0a16044f640fba366133415a40e787b23cfa070c56b21c5037625081cb0b3212bc211820e80b701ec02d4053850e014a069c13f03bd02d627980be80c346f40aa877f103e42f487e855b0b7e131a029c025000e014c2d1851f03c1014e0128053002227ec003835f0b06147c8b680d514a5014e003802500220b1c02985830d5d014e2c180e710423d543b68521015a2c5c973834b0d721c4c3368061215629fc098805280c30d2c2d182c316b100d604986bc800f00d400380250022018405a80d30b02097412940d38c162c8205ac035004a01840088b5b0b0209746554061806a001c012801116d632942d3835f00c22bcc19f83bd053d018602f91a506820b0c665405f815a299a01ac03500be00940038061016a160412e835f0b4e0ec40c98aa680c300d402f8025000e02d40058061095a160c1a0802506be169c0c2829f0efe07bc7a68fc906822bbc4d78beb01ee3dd4300406180160e54012818500c203ba05ac00b02560d7c2d38e230682160c09b911b0a26055c157808d02ce)))) (q (q (q (ReplayFast.packedGroup 6 0xd041ac85a705860a7c5e4877f025a41547a6814100de2f2c030851f178207ec05282ed02ae023405540cd808a009c04f800716362c4c893885f0fde050a060c12d16ee01bc82a839b01821292022c04513720114013809f000e0334883885f10c21fbc39e862311222c2a037c12d0a7a12840f19055037606e419580c1011a01ba066d10710be1fbc086407588fa16041c384a70ac610e2026c5a5167d01160228027002a0134003809f004e03342d3833d0bf20b0c630404d825a14f45bb9055009a030426a84a5054501160138015013e011409680d701f2415405881130b4e01d2089d253220e21743f690b916e103e606b8581089243f2059c5a3016501d61ac910700ea217c28984ea81af009c04f80070862009c04f80b70b460cf42c18272819b02dc2c1803b1679011619e8007008a169c06685f9058631b2066c0270b06011400380cd0b4e147c1ff40cd8b060d642d3833d0a3e171415788211eaa0c0c8ce8c608097147c0b64045804e027c00392cf00960fe4003809f004e4b3c25e85a30b8a20847aa80448097012c5b540b38a3e219a03ad1070cee21548b0877f05da05aa025cb3d01ee2da2022d1071a8a12e459e4027802a027c00391a9004e011458b8bc317ba2f7c86188550efe3f245da4045802a46a40138583013e127c8cc832d06720f3c08e8107019a032c003848f003a03440228173009632a460f92891f91012e36390c310aa216c3bf87ad03de0c8414b82130531011624f82c318a5009e00a9199065a0ce41e7811d019a032c01385a706b2160c025801d08ea3f3a013c015079e041c04f80070b06009c34c8b12804f027c00a91a90b06466419c83cf020e001c34c8b41004a180486987c6803b035c35e80f2802b005400e809f008a001c05985c303261de44108158802b03e400e8045091e01d407c801d008a070c01380d1000e176400a929717be32a460f835f1f9209643bf877324f60c9a07cc01d013e127c0228585000e2ce458b8b5702620d14247844716a611ec2e388210eda3d549728713052602c4336893a802b169c6298025002a4872022c09f003a29fc2d38aa1008a2b6c14e85c2808b00740038583013e29fc2d38ac302e2007456e8007004e2a842c1848f15860d0c04f8a7f01a22acc1af8fc922da1de42898f55059e080a00ec045004e00741ac833f0b4e012e068811303dd007604f8045003a3dec0038b13167a26fc012401d808a027c003801d16262c44014c3571ecd007602585850386027c003801d023600a43e387cd0eda3d543f78f4f1e6a17142e38107016203e410340298c02048430e841116650076014801d06061f1c2f88b3082430ee43008b2680530cfc0e1876d05223d3c9408b3106ae00a444b404b804a0d5c19f8585013e001c59f85a502563f3c23d815f00962cea052c15b0241011601380d1008a169c1ac80478a1607ba022c09f030e027c003819f031d00a614580a4804f01140238029004e16140c585c3024a06645ed4125800e0e440e5861d0249072e2c281cb0c46077a0e5c81f10421dfc3b68fc922ce306a0ccc25d176904960e28c4f183631cc1af8fc904ea04943bc41939eaa064c8938bc283271db47aa9167224e313a0c5c027008a011c014848f00eb16142d3800700ea314422391270316326203ac4ad030a111c03a819318323f243bb9126832716142d3819908f607443854075800e0094626853100e9062e2988734804f01142d380470052001c5618aa115ba0d0c013829d15b5009e56e848f0b062acc0cc8fc915b2009c3bc417183ce149a022c09f008e29fc2c28007167200a424f8b57008a123c2238b5308f6171c410876d1eaa026c1498e3a808b2c5c5948b5516ae011431140b3962e2d548b3876d1042188c5ab4047808e064c0b880b30bf2072a059c1e5067e0d640598beb1f92044e3bf87c506d902ce2c2833f03ca37d41ac85a7038a001c300823306fa07fc3e287c718be26bc089877f03ae3d340f780b3000a1fd40c541e58bf200920b8c193008e07942c085a702e209741d88aa682e305c42268a9a83cb2a9455b86010f8a1dfc7e48aee8327011c04f81e50326027c00381ed06ae26fc5898b1d098a188a0f6cb11039e2cba0c9c09f008e07940e18029165a2c6c022809f16362cb430087c50f46096405b8007167a064c08d8b670b8e189c5848227169218740f641e594ee2a0c53c80450415072e2c28007004a09744df8bc68287188c58e41198b020972086cb3d0c462cfa023c029000e123c2ec8047021a02641c98549083a080408c86610d721b3c2518f9d020e091c0a1830303c9050e0038a9d004a08cc563410d808e04342fc8007004a050c289853118b208cc0e54143804a169c095410d800e050c08685830a6205b2086c025021a2b1a0a1cab5154608cc5734047813e001c0238549048e067a023c09f0b06001c02381c30286082408d85c70b8a081c28d886108f61cf459586011631046e2d2811b0c3a07f2104c82110561cf4148836e8287001c0128b3b167e0d5c2d285310285011e53c8a8515020d5c2d28046840f146c23d8f811675067e2c18a7b0d861044219819e821b160c0cc404b891e02641c98549040207fc083804b021a3e720fecb1d165e10a45a541d18a6230620e7c60322cd02e60e780b88397091c5e2419f9512) (ReplayFast.packedGroup 6 0x47fa0f2c00723cd078e003920883c3001c8ef41df800e2efa0eec0071669075e0038a3283ab001c66441d1800e12120e7c00713a9072e0038c168377001c56b419f800e322a0cdc007190506660038c788327001c660418f800e33320c5c00716e906260038a70830f001c6494173800e32c20b8c007187d05b60038bfa82d7001c66a4163800e330a0afc007199d056e0038cb282b3001c5b2414d800e2a2a0a4c00716d905160038b508287001c5ae413d800e296209dc007194d04de0038c9e8263001c530412d800e2f5a095c007164504a60038bf4824b001c5f84121800e2f8a08ec00717f1046e0038bae8233001c5c24113800e2df2086c007161d042e0038b8e8207001c5cc4101800e2ab207cc00715c503de0038aec81d7001c57f40df800e2eb206bc007153103360038ba48197001c5cf40c9800e2bea063c00719a503160038baa8183001c61a40b9800e2afa05ac007188102ce0038c3a8157001c611409f800e32fa04dc007197102560038c5c80bf001c616405d800e2fa2029c41b0832151482240218b62178c01085e0809b1c8c7eb404ba4560772024c0070091011e0038c17191e10bc5eb402f800e0124016c02f005901069598ae88077125c236402fa1ae1b44361802e80730d642c8833f1aae052406287c4805b1c8c24b802d0bc6151c368905d1d323adc3608c5b18c211dc6334031800e327c1818c5c805b152c01840258b56071402e40158a323fd404a4011847e00b2005ccad000f001c00580110016009401d8015019a00e41ab804d0c3100ee2d3803906ae18642d38357002a002c02f8046807300540058b39146e160c29a835f001645b406a8c508017002c01d8039038e160c0058535224e217c3f785c50b4a0b5c5ab80b906ae2cba01dc00b0b0614d492e912710be1fbc2e285a515ba02e41ab8ab88053123c055400b8016160c014803b07f61a6201dd12710aa00a400a800b0076071c4fd403b88de289a014c015005227a406089e2805300a41a38015008200ec0e18015224e21547bd809f142d00ee94b803b1ece0d5c0818091145d00ee52a809114ad00a600a804b0076043401481128077005402581c30b060d1c1438053062a0754059803b026e026c389931110aa027e513809f1485026e336828701363b0471a8fed08c1012e02589e880a7005402980b48167005405989f4816b0a1c18c809b051a066c34a87c700e24a7452b40b3802a17e450b40ad838a02d204fc259214d01be8a89026803b024c07880e90039019e11a904880b7056c233404180a6104402d80410b06019c04f8b3880cf002c037859d0196014c208805b0a42168c2c185c510423d5440f877f0082123c08083411d7e48d49488b370d7219b41b190af10ca43c422c8b41073a15dc21180e50506019c390406f80a6104402d85210b46160c2e2882109c20104037809f8d5e0092037c00b091e00542dd8a7b0c760324063405b88220042029c01500a6002c2088a3700b6071c4fc806f00be0092037c5830a3e451202fc0d51479016e00a841100a628dc005848f0b4613842dd89e50b0a0cfc16190fd027628fa025c5f913bd011634790f0807727dc01d89fa8017005401c8053001628dc20880ac8017005402d800b0072017c00a8039008a016c1ac8053009628ec19d80b28097016c00a80530072012c03780248097016c00a8039008a0cec025405f9462017c08c8a6c80df046451e405b802a016c01c805313f2002c2088a0480b7005401c80cd00de002c02d80ad01be03dc52a405b802a00e4037800b00b628ac5338a190c021f343f7847301be299202dc01500a6002c01c904303a6016c04f80eb01d2036401190531a5a088c041409f88f2062406b406f813e005401c800b140a27fc03785a3002a014c4fc81291401027e00a8039019a027c19d84ff002604e4829806f001600e411c810b046a0d5c7e7855d01f2144c28e841b0451027e5288a17144e27a450582590426027a089c60f145504365288a17072227a2085c0391456278c50881cf1459040e2088a3080770d5c01d40df8b36410c04481d30b720d9400f80df020610347e3814c81f3002c01c8a6d08f2017a06bca2b08f228b2066c053002227e2063cb3f09ca2d02062c1e10f8d03061ab80b98a464a3a050c0b9014102b6005813c81571664394409f8692117204ac5890975017e005805e80eb0d6c062406f8072042a030c5f5076501162c183b4808306140294039830a02b2016c3d30059009e04a81b6802b00e40228041002a009c28f853117c203045ec4027808a001c0208bc3224e217c3f7809f162e169c0138bdb0b02171201cc045000e01045e18bdf028a009c5ed803917b901060228027002a001c0308041025a415406380cd00de0872020c061008a027c25f80ab0b4e0a740204061802a009c03a812d20aa031c03080cd81821352030c007013e009c02280cd0b060182066c58316aa313c2d3816280eb00540228027013e001c96a80ab0da2138c74e80cd0a8601d42d383fe80eb01d45a940cd808a02ac01392d5013e018603083fe81570114013809f000e2d546278ca30b4e0d0c1614075a20e21743f6885f0fde19dc03a847d226e10fc2d380b122722d62037c099025a41542a48725037208c418940618b46169c5ad4045819a011400a85f9000e)) (q (ReplayFast.packedGroup 6 0x8c403a409595be01040bb85890a26126425b87ff012a1c8c07c409589c2162407c8add0472108404a8d070bd1024e162919c805306d486a8029062200ba042c037030d011e05c81dd0cde02d2014c09901ae06a4176807f0052066409080ab042604dc12a87970f4601d482180e0805306bc0da81a901ae0264046831323aa024c176807f02ae00a407880ed01d202141a0813f008e051209fc22706d21f2c3cc825504a2195c10891eb027e393a014c1df006e048c0b8820b133e19b433b80290181055e82181e481af06a4189808d01ae3d8c88d81570ad64b0206bc1a906260bb4081810b06aa410c0868287030a035c95980390b5a03120c0c3cb071500861f2802082ff0f8c010417b87be00820b1c3d9004105761eb802082b30f440104153879a00820a5c3f1004104fe1f68020826f196c01040cb8a7a032a098c03303f5025e1bc809681ef1c8c38c40f58b12164407540b38166075a070c2310285032e250850720620574050409f8c4247ca04ec1c1030207fa04dc6530c8e012a04ac3af0041021e1c88b1e80c7018c187830b05f6290a031c2471411017620d80870041012e20c814b004101061c38020807713dc2b084f480631e743b6804a805716642c8834d0eda3d542a881db230a15dc0314021804200ac64e8031026e14e486a4031804200c401d81fd149d00ee010802b193a054409b402b804204dc01d84e100822d4c860802a8083008464c805d0062010460c8fc90ef21db48b38bd88077066c018804100420d3409b803b149e401c0ce8c9b0b26008487c813680771b7401081370b6202545a986cd0076326a04ac0211932008409b9043028201740188041038602541c18c9a812b1464405405d8042017464b409181ca37ea044c0f524a9017682e81368063440409b802180ba008401891e517ce30a439183b1196e270c5b0823319750086018835706b23d7c59584970e46454c860802080bf0d5c8f2405d8062125c82f80318062066c17b835500ba02241a0927925661f143e381930efe1db47aa91070136123c8d48599008205ec988919b24a21ae433680b1020e12ac83a80e120ca0e7c29e8163082605fa018c09d0112095c04f805f06ae02241a0809500623d9c95991830082064c0fa8158811302240ac83590682079c02f9183013d022606580910196017c1ab81e706820dac95987c703260224020813f00ba0fa404d40cb8262066c07b804103221f140a9819b03a6410c02f80d10282089406541538262066c1a0815281ef04c40cd82f5068203dc0a9c15906e216b404f40f7838e026c02f83e900b90246048855709cd00661e180170032054a020cad901ee069407b81d1033616c44f5830d03f21ba4038915315020d6402085390b2a141c83f41f9805603da0e8c0f7092e0d540d2872313d60bd40e88a8112fa01043028aea83a303dc0d280698e4601a20d2c72303a22a0425a9043034a2bac0a086d715ce16a457585df15d217cc56c41d183f207440cd41f9956a1c8c7eb8aeb15ce16ac86a854715d212640fc905d15c907e67e48781038a22320e8c7230b62432c852854115d21b34575419b833631c41258b4703f229141268c811d7e1de43b690f922020744568424d8336125c638824b168e07e4522835920463fc49598c7e849731f40cd83a9033631c464085a921f2410c0d2859302821b5c2f98c7e83f3066c0fc905d18f507e60fc819b225e0f1462241f9833616c45688723214a31fc0fc919c83fb2b6492f8c9a83a3164c8d78c7e82ff46f40ac41238b2202e42c4858d02e246a406040d387960742053c1fd027501ce07c813b0722048200fc34f0246410c1b2807302fe007c47d80d3014e19ac376421586820d2c0904073a08601cc0e940e78696085433a8262810f021c12580e7049a35b212ec5130451094e08980d707220332121c3570485093e78e8f19086a36aa126c24b07ae35ea125c08701ce0fb41ea8d6e81cf0fc41f780e6816702ac05981dd03960d042d68370810f021c6b983f307ba3cea124c56b1c15091e18684de848b1bd46ac423b86ae00da0d0c3630635052e11d814b086e0682121c359160508fe00380378b1200da11dc14b04760f941e68d6e8477359c1ec8f288473398c82d8718846b0794055835f028508c606a800a813b056409b805f013a027a117c56d1b49085e2f591f483f30cfc1ac9264820344bc07181fe815b303c60d81f1186101a61d48497004100b6550802d14ee0d9408085b3034a2a9c36b83a921f207e455585930282181c554402d805a1c8c080402d815a2784080802d015a278408080690a82432a034caab015a278408084970bc6151c55484990a262a840348a9f062239bc1858a8c815b04043918aa106b208bc5558aa7028e04042d690f920ba2a6c2c98aa5042e02b2117c10121460ab4554422b869244341324229a1321c320f6c2b5016249ca0b5ce171d223a146df84ed08ca05aa0bec17d03da385c1208e0c8447040405c83b101f108867558e6f1a6e39fc12783eb0195087617d819884374af481342138156089c0cc411b8236035c086810b0cde040a107c00704170d048744209833e0bcc06642078616044a101c0ab1f92002a0fdc3e503f508062d8848c800f001c8fe41ff800e0ed20fec0070ce507ee00383b683db001c17041e7800e) (ReplayFast.packedGroup 6 0x2c6c2d8839508da2fbc0018bec801702ec05e4007a5c603ca002c18b22022a1c043905d16d1000e2d5859106b207141a090ad002a009424c851910aa217c08a80930efe081439d91bb03de466c0518005085a1d22000c01f001e006c00580010092000c12b8007005219dc01b80cc8053003c00d80490006095c00380010b12261a001c00b03fe00042c4800f03ce122c00180070ded000e00f800f0036002c024813500060fa405c401f801e0004089823b03bd003e024801b0016000409d8121020602ac2c482150cee441c12c885510ba013c3d1879f001e030c09a81ff02860d7c01486c10a5e08a4120801e80530d7c12c823d003f08c4136401b8016012400d8215005204ec09081430cee441c42e80ab0f3e096413280a7020a007a014c1e3000216240f086f68037006c014800b006204ec0cc8103220e02d442a403180620ec41044031869609641af83e91fde03340cf87c5044e1e8c13680d503a900a600d81e90016000408c80ab000e03040e5858905e619dc105401b82420d6400080370225002e000800b005204f40188775003646bc07c40318002085443090b080530124000800b00be046405581d70612122c07180b880170004024800b023202ac014825703c200da014c23f0231005600a90b08017012400084ad005200c412b8215001642c2018c19902160d5c04240298052085400082bb0062040c06b86c12162215442d87a30e6e01d494d80d102b64534070403186b60aec2c480d70ded00ae4c3836d256e19b43e386b903da00c2014c001024208ec089401d836e06e4176825c8037038c024400b90c21cf442a877f1f6e080c0a140018002002c08e834b01be05cc0b88007061605cc0c59183018d002e000811d0696037c0e78049050e05c412c8173061617c41ab83e90f8a1f1c3e5818f0f461db43ce8f550f32038c07380eb01ea070c7ae91850f721aec338800b0576095c0c48fed24a2097c08480590829002e0008171023a037c0b9830b0be21f143d1818701b601d2000c049215600040058003002613fc82985b920860d9409c801d00360f2402e804b245a03ea00dc0d705c60c5c00d401d85c6095c16f81e70037094c039836f0f8e09142b782228017123c2cc801301b2414c01190430272480422b907507920e7c06e805d08261552001c0cd02761a44060830b1fde1f143d788070276033418580c10092004c27f9053208604e40a086d705c602a40cf817504ae0b7c0af81ff0806149401d83ad0095000602490ab0002000c0f380730682001c00d80c10016052200dc07303ce001c1a0801b03be00ac0954003809242ac000825300060074014801b0242077c103812b068200ae8c1812880530e5411a401d82761a440608149016e0c2c005d18303a9000e02490ab0002000c005401b842a441c33b885d10c21e7c39e926b001d002e06b821515ea02fc00591070cee2174107879f001f02ac053913480170484096816d025605e401640038006012409990ab04a609ec188836300160ad48d984db0a92006c93a81b7001e4484025401ba366012418891bf043e023c007c6a90d4e0882005c049062204cc07786cb06c609ec005808b24da003c006801d0c7e03f437386870cc60f1c00d884e803b15d419b83c3041a17d43318237032e006e354804a80171b2c1b1827b0556002c00d82e71db63b6403c8fbd02ce1aa402e84cb0095006e38b86e70cc6059a005c63f25fa03f437386870cc6213c69c86a9196a0e9c0254003809204cc07480ed00520264001827b014a427401a832d015e15cc21392cb0c7e1b2c07e4003805203b40788049026642ac11a80d7042a2bd405f80030d720ad48d988450105000e30b8121015609640504001809242ac247800100fe03b44a48003026600a404c82b5066a1ae400e8e23014a267c093823501ae4a9408d81ab0672002c30b8591024604fc0dd400381da123c4a480e9009242ac0f3800300361a540388317016647546dd401b803639ba001c00303ce00ac737831706c6018407280450e3900ae34a869f0d4a480422b90f11f760e7c1ce84231c4e06840be811a8003123c02480330d2a1a7c3528001005609ec03880430aaa017476c8d1d21760652021c36300e209ec2cc8393240a05bc2e581f303421b2c31782a9008500ae0f3831700da02cc0898103021a08cc0624001809242ac34f86a5091e0154015853d008e012c8d980fb062206b408d8ced20e6448c000813702d5011e29e804900aa42ac76c8d1d07860f0400685eb043e3ce41888ced023500ae099848f005601740de8d1d0a0a16d40654033891e3a6469b80330042052c0b18e7f1d564144746403388560e4c0698e7f0fee00cc7c781808057123c1768311008e085411a802b0016040a015cfef0f8e00ac0a691830191011e0ee80ab0172072c96680470f8e14f401540d783c6035c081408b84f646cc04584ce821f0d341a5802c817f08d4066813b033e03040a4815f0b560554911849a8143048409d867701421a7480f40bd821e08aa050c1210276029c95a406180c2213c7df90f10dc202f2036ce611a4e01b48d98e5d0262399c34d8cdd05d247ea036c5a121423852005c1210332050c05581330016035403a87a70ee607ac05f815b028216d429e8e230942028403681b881af078c10e40b58f46))) (q (q (ReplayFast.packedGroup 5 0x49d40d382e4800f20cc04d804b046e4224003400f80ee001a001c01903fe003c00b80010a82151c2a585130012006c01180030cee00b40138009006200143378bd48063163402084990125009e01e8b7b006e2fda001c1ff0002005c2a38541001e006400d802300060024351802f050e00a4176802708be1bdc66540278d46009c00280371611009e2d583690f8e3d5487d803915e1008e004801d0cee32945aa8c7319462e4436a80ac803b2f845ef8bcf162e2de436a8bb4803706cc0da80010a82151c0d6854b0a26006c011801d15c2025456d401d8046043c2c8801d004e31cc651925b0d8247bc40440278b2200c40138bde80631644013822d183d009e24c80410d820d4a00ec591172e32bc36081370039008e176835926220d6401186d315e1008e1ac85890415006e0d981b5000215042a381ad0a96144c1768009000a006c0118a8903e229f2011c58b00121b0400e820b026e090a00dc00916b629fc5838b45021e164409b86dd0d821c1c84f87148033000400781010625005e86a800080270f0c4a28006802317ac7cc86b3000d003e0ff8013001e000486a8099000206c42a38011212a00bc93a82b5257a198a008c00101e202642a388af011a006c7f2902b01ed003e00481ff0002004c011854b0a8e009c24b800f009600442e785d511020f0c4a283c1002e03cc2fb85f5019e072400c4027874a096c01340118002125c82d83c11e861aaa007c00103fe008c2a580130c8a07fc85086a5006206dc04f807d000207fc01881b7013e1a9434980230a96151c0e6869b2142125c008800f04360ac40b0400f80de2e2400740119c7600ec01f8033050e004201fc6150c363cc201dce3b25d200fc6b1403380ca08643c1878b0f1a1d140408d211a9635ac1608d5880231b445c48e311af23cf46848f0300223cca018c001092e004c00487b101e6440402b400f801e3cac0b18d68801f00840074023802600040ff8009037e027407f818300f6125c86580158d4a0172009c1ff02a20002004c01509fe0004821801320ba1c8c8809053075204e486a80230d56019c029804b0c921a1c004806b012e0d4415a82df022d005600984ff000216cc203803108da12d4416905d20a604e400a804a806301a4000400980a20022014c33f067a00b2012c3291f71006e00d80251cee054c742402582fe0574738401f862209ec395832903ed006e7408e7302b23a4200ac5ef0745003e6b881531af1000e0929101000607fc016830d024a2edc1ab896321fe2fb2001c02f024a125c0c28101001e000c5e8400f824a125c2d890d508da15045f681f117dd000e01681252182) (ReplayFast.packedGroup 4 0x140478a401380423972008c00b000606140008063001e01345cb400f861a000a005c00300160c340048003030a001c008800b04860d04000849707020d9c53a8b0116061f1c7bd92b30b220e4412c876d1fda2c1400281d9161202c4083800f062e00aa008c00700160d0400084970006002418483810022417c00240118612122c11d8a78801f1c8c048400b801e002c00180090002001c0098bdf176a00445ee40138b621c8c0098c1f172a32a46f280d508aa1df434087a5109e01d463b40138e46004c559801115b9004e0a385ab0692022440286d70ed6423c3bf8266802303543918de50efa1e941af84e108fe1b5c07b8dfb0d02407400e400fa1fe0002005c009162e2ca412c8001092e1c8c8808a7f000216c40048b1700061784246857d0b262d5400286770015001e8808000800700043918001040207fc017800303fe001c046800f035606c400f400f811a03c407680e900020924117800f006a047c02d400f862209ec0578331065a42740d18e68800f07fc00180010202001c00084970002178c00a8311037e059404e812f02d23d6c009914f00220eaa003c1ff00060c4413d80010202152c2a385411f5e125c00380170096003c1e3864f0031005e2a3854b062209ec00b86430033009410b4017862209ec0a786630652)) (q (ReplayFast.packedGroup 3 0x3400583fd0006003c54489650009003e00a8009001a002c1fe8003001e004c008842f15f20054004800d00160ff4014800306ce1f1c3b6925719a10056005800d15c2002c0068be1195e000c402877510c20d248584013987a258c55e401197ee258c016400d80024354000849700024174001800d061e0042006c00100060614006804d062d003600085390a7e000c00981cd115e3ebc7c183a50746189482c800d0bd618a400b824f003235640c6817b002900660a58d0b086a357200bc003046e100c5d08b8702221b147044013800214fc0098e611cba05fc0a98e65080a397a009c0010a7e349c0098e60802b) (ReplayFast.packedGroup 0 0x243fc00380150012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26245 : (runProg 6 (evenMask 217) (s26245,get4 s26245 0) p26245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h72 h80 h88 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s26245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4929 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1849,(R Z5512 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2517 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z162 u8 8),Z4074,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 Z1292 93),Z5063,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5666,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2787,(R (R Z7453 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z4220,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,(R (R Z5193 u84 84) u86 86),Z1425,Z1425⟩,⟨Z2224,Z6426,Z2224,Z2224⟩,⟨(R (R u60 Z3073 60) u64 64),Z7608,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z563,(R Z4516 u96 96),Z563,Z563⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5328 u84 84) u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2331 45),(R Z6873 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z933 u84 84),(R Z4961 u86 86),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u45 Z1873 45),(R (R Z5536 u87 87) u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2552 113),Z7311,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4103,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1345,(R (R Z5091 u86 86) u96 96),Z1345,Z1345⟩,⟨(R u109 Z2110 109),(R (R Z5717 u96 96) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z489,(R (R Z4282 u84 84) u103 103),Z489,Z489⟩,⟨(R u29 Z1473 29),(R Z5216 u86 86),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2249,Z6771,Z2249,Z2249⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7726 u64 64),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4558 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1757,(R Z5383 u84 84),Z1757,Z1757⟩,⟨Z2382,(R (R Z6944 u16 16) u80 80),Z2382,Z2382⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,Z4985,Z993,Z993⟩,⟨Z1949,(R Z5572 u87 87),Z1949,Z1949⟩,⟨(R u113 Z2602 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4151,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1368,Z5115,Z1368,Z1368⟩,⟨Z2165,Z5769,Z2165,Z2165⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7495,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z512,(R Z4342 u86 86),Z512,Z512⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5240,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2275,Z6801,Z2275,Z2275⟩,⟨Z3352,(R Z7793 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z617 u80 80),Z4603,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1812 u103 103),(R Z5431 u86 86),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2456 u64 64),(R (R Z7077 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1116 u24 24),Z5016,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1982,Z5618,Z1982,Z1982⟩,⟨(R u120 Z2666 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4172,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1402,(R Z5142 u96 96),Z1402,Z1402⟩,⟨Z2189,(R (R Z6309 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u127 Z3038 127),Z7537,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z544,Z4435,Z544,Z544⟩,⟨(R u93 Z1591 93),Z5270,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2302 45),Z6839,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3424⟩,⟨⟨(R Z719 u80 80),(R Z4906 u86 86),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1829,(R (R Z5458 u86 86) u96 96),Z1829,Z1829⟩,⟨(R Z2485 u80 80),Z7102,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4940 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,(R Z5516 u87 87),Z1856,Z1856⟩,⟨(R u49 Z2523 49),Z7245,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z166 u8 8),Z4084,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1315,Z5067,Z1315,Z1315⟩,⟨(R u72 Z2069 72),Z5674,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7458 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z460,Z4227,Z460,Z460⟩,⟨Z1430,(R Z5199 u84 84),Z1430,Z1430⟩,⟨Z2237,Z6617,Z2237,Z2237⟩,⟨(R (R u60 Z3077 60) u64 64),Z7618,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z568,(R (R Z4521 u96 96) u103 103),Z568,Z568⟩,⟨Z1733,(R Z5345 u84 84),Z1733,Z1733⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6886 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z4969 u87 87),Z943,Z943⟩,⟨(R Z1920 u103 103),(R Z5544 u87 87),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2556 113),Z7323,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4126 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1350,(R Z5095 u86 86),Z1350,Z1350⟩,⟨(R u109 Z2122 109),(R (R Z5725 u96 96) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2886 88) 120),(R (R Z7477 u16 16) u80 80),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z496,(R Z4296 u84 84),Z496,Z496⟩,⟨(R u93 Z1484 93),(R (R Z5224 u87 87) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2254 60),(R (R Z6783 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3319,Z7735,Z3319,Z3319⟩⟩,⟨⟨Z599,Z4568,Z599,Z599⟩,⟨Z1762,(R (R Z5391 u84 84) u103 103),Z1762,Z1762⟩,⟨(R u45 Z2393 45),(R Z6970 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,(R Z4994 u103 103),Z1003,Z1003⟩,⟨Z1961,(R Z5590 u103 103),Z1961,Z1961⟩,⟨(R u113 Z2612 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4156,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1382,Z5120,Z1382,Z1382⟩,⟨Z2175,(R Z5791 u103 103),Z2175,Z2175⟩,⟨Z2982,(R Z7500 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z520,(R Z4350 u86 86),Z520,Z520⟩,⟨(R u29 Z1508 29),Z5249,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2283,Z6809,Z2283,Z2283⟩,⟨Z3372,(R Z7814 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4624 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1817 u103 103),(R Z5436 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7084,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3938,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1165,Z5024,Z1165,Z1165⟩,⟨Z1987,(R Z5626 u103 103),Z1987,Z1987⟩,⟨(R u113 Z2719 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4195 u86 86),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1409,Z5150,Z1409,Z1409⟩,⟨Z2199,(R (R Z6318 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u127 Z3044 127),Z7553,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z548,Z4443,Z548,Z548⟩,⟨(R (R Z1628 u24 24) u64 64),Z5278,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2313 109),Z6845,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3439⟩,⟨⟨Z724,(R Z4910 u96 96),Z724,Z724⟩,⟨Z1833,(R Z5468 u86 86),Z1833,Z1833⟩,⟨(R u49 Z2505 49),(R Z7127 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R (R Z4952 u86 86) u87 87),Z883,Z883⟩,⟨Z1860,(R (R Z5524 u87 87) u103 103),Z1860,Z1860⟩,⟨(R u49 Z2527 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z176,Z4088,Z176,Z176⟩,⟨Z1323,(R (R Z5077 u84 84) u96 96),Z1323,Z1323⟩,⟨(R u120 Z2073 120),Z5687,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2872 120),(R (R Z7462 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z475,Z4236,Z475,Z475⟩,⟨Z1442,(R (R Z5208 u86 86) u87 87),Z1442,Z1442⟩,⟨Z2241,Z6735,Z2241,Z2241⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7688,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z575,(R Z4528 u96 96),Z575,Z575⟩,⟨Z1737,(R (R Z5364 u84 84) u96 96),Z1737,Z1737⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6932 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,(R Z4973 u87 87),Z960,Z960⟩,⟨Z1936,(R Z5552 u87 87),Z1936,Z1936⟩,⟨Z2575,Z7374,Z2575,Z2575⟩⟩,⟨⟨Z247,Z4138,Z247,Z247⟩,⟨Z1355,(R Z5103 u87 87),Z1355,Z1355⟩,⟨Z2151,(R Z5733 u96 96),Z2151,Z2151⟩,⟨(R u49 Z2902 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z500,(R (R Z4325 u86 86) u96 96),Z500,Z500⟩,⟨(R u93 Z1490 93),(R Z5228 u87 87),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2259 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3327,Z7743,Z3327,Z3327⟩⟩,⟨⟨Z606,(R Z4591 u103 103),Z606,Z606⟩,⟨Z1782,(R (R Z5418 u86 86) u87 87),Z1782,Z1782⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7033 u64 64),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1010 u24 24),(R Z5003 u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1969,(R (R Z5600 u96 96) u103 103),Z1969,Z1969⟩,⟨(R u113 Z2616 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z4162,Z300,Z300⟩,⟨Z1388,Z5128,Z1388,Z1388⟩,⟨Z2180,(R Z5817 u103 103),Z2180,Z2180⟩,⟨(R (R Z2995 u124 124) u126 126),Z7518,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z525,(R Z4385 u87 87),Z525,Z525⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),Z5253,(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R Z2291 u124 124),Z6813,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3384⟩,⟨⟨Z671,(R Z4631 u103 103),Z671,Z671⟩,⟨Z1821,(R Z5445 u86 86),Z1821,Z1821⟩,⟨Z2469,Z7089,Z2469,Z2469⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1172 u24 24),Z5037,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2001,(R Z5653 u96 96),Z2001,Z2001⟩,⟨(R u62 Z2743 62),(R (R Z7444 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4204,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u60 Z1417 60),Z5158,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2211,(R (R Z6337 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u60 Z3055 60),(R Z7560 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z555,Z4452,Z555,Z555⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5286 u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2318 109),Z6853,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3455⟩,⟨⟨Z750,Z4914,Z750,Z750⟩,⟨Z1837,(R Z5476 u86 86),Z1837,Z1837⟩,⟨(R u113 Z2509 113),(R Z7166 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z4957 u86 86),Z907,Z907⟩,⟨Z1867,(R (R Z5532 u87 87) u96 96),Z1867,Z1867⟩,⟨(R u49 Z2531 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z185 72),Z4095,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1332,(R Z5083 u84 84),Z1332,Z1332⟩,⟨(R u45 Z2084 45),(R (R Z5709 u96 96) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2877 120),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z479,(R (R Z4270 u84 84) u96 96),Z479,Z479⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5212 u86 86),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u60 Z2245 60),(R (R Z6749 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7706,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z585,Z4554,Z585,Z585⟩,⟨Z1752,(R (R Z5368 u84 84) u96 96),Z1752,Z1752⟩,⟨(R u109 Z2360 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z4981,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1945,(R (R Z5560 u87 87) u103 103),Z1945,Z1945⟩,⟨(R u49 Z2587 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z265,Z4143,Z265,Z265⟩,⟨Z1359,(R (R Z5107 u87 87) u103 103),Z1359,Z1359⟩,⟨Z2158,Z5756,Z2158,Z2158⟩,⟨Z2946,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z504,(R Z4334 u86 86),Z504,Z504⟩,⟨Z1500,(R Z5236 u96 96),Z1500,Z1500⟩,⟨Z2269,Z6793,Z2269,Z2269⟩,⟨Z3335,Z7769,Z3335,Z3335⟩⟩,⟨⟨(R Z613 u80 80),Z4596,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1789,(R (R (R Z5423 u86 86) u87 87) u103 103),Z1789,Z1789⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7069 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R Z5007 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,(R Z5609 u103 103),Z1974,Z1974⟩,⟨(R u60 Z2637 60),(R (R Z7421 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z322 u8 8),Z4167,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1393,(R Z5138 u96 96),Z1393,Z1393⟩,⟨Z2185,Z5974,Z2185,Z2185⟩,⟨(R u60 Z3007 60),Z7525,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z539,(R Z4398 u87 87),Z539,Z539⟩,⟨(R u29 Z1556 29),(R Z5261 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2297 45),Z6831,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3413⟩,⟨⟨(R Z694 u16 16),Z4656,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1825,(R (R Z5454 u86 86) u96 96),Z1825,Z1825⟩,⟨Z2478,(R Z7094 u64 64),Z2478,Z2478⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4066 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1278,(R Z5059 u87 87),Z1278,Z1278⟩,⟨Z2032,(R Z5658 u96 96),Z2032,Z2032⟩,⟨(R Z2757 u56 56),(R (R Z7448 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4211 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1421,(R Z5166 u103 103),Z1421,Z1421⟩,⟨Z2215,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2215,Z2215⟩,⟨(R u60 Z3066 60),Z7582,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z559,Z4487,Z559,Z559⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5316 u84 84) u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2326 109),Z6860,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩,⟨⟨(R Z773 u80 80),Z4924,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1845,(R Z5489 u86 86),Z1845,Z1845⟩,⟨(R u113 Z2513 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4930,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,(R (R Z5513 u87 87) u103 103),Z1853,Z1853⟩,⟨(R u113 Z2518 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z163 u8 8),Z4075,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1293 93),Z5064,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5667,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2806,(R (R Z7454 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z447 65),(R Z4223 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1426 60),(R (R Z5194 u84 84) u87 87),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2225,Z6522,Z2225,Z2225⟩,⟨(R (R u60 Z3074 60) u64 64),Z7609,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z564,(R Z4517 u96 96),Z564,Z564⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5329 u84 84) u87 87) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6874,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z934 u86 86),(R Z4966 u87 87),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z1905 109),(R (R Z5537 u87 87) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2553 113),Z7314,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4104,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1347,(R Z5092 u86 86),Z1347,Z1347⟩,⟨(R u109 Z2115 109),(R Z5718 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2883 120),(R (R Z7474 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z491,(R Z4286 u84 84),Z491,Z491⟩,⟨(R u29 Z1475 29),(R Z5217 u86 86),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2250 60),(R (R Z6779 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z7732 u64 64),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z593,(R Z4560 u103 103),Z593,Z593⟩,⟨Z1759,(R Z5384 u84 84),Z1759,Z1759⟩,⟨(R u45 Z2383 45),Z6948,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z997,(R Z4991 u96 96),Z997,Z997⟩,⟨Z1950,(R Z5587 u96 96),Z1950,Z1950⟩,⟨(R u113 Z2603 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4152,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1370,(R Z5116 u96 96),Z1370,Z1370⟩,⟨Z2166,Z5774,Z2166,Z2166⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7496,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z515,(R Z4343 u86 86),Z515,Z515⟩,⟨(R u29 Z1505 29),Z5242,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2277,Z6803,Z2277,Z2277⟩,⟨Z3353,Z7797,Z3353,Z3353⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4604,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1813 u103 103),(R (R Z5432 u86 86) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2457 u16 16),(R (R Z7080 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1117 u24 24),(R Z5021 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1983,Z5619,Z1983,Z1983⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7437 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4190 u84 84),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1406,(R Z5143 u96 96),Z1406,Z1406⟩,⟨Z2191,(R (R Z6310 u16 16) u80 80),Z2191,Z2191⟩,⟨Z3041,(R Z7538 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z545,Z4436,Z545,Z545⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5271,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2303 45),Z6840,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3427⟩,⟨⟨(R Z720 u80 80),(R Z4907 u87 87),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1830,(R (R Z5459 u86 86) u96 96),Z1830,Z1830⟩,⟨(R Z2486 u80 80),Z7103,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4941 u84 84) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1857,(R (R Z5521 u87 87) u96 96),Z1857,Z1857⟩,⟨(R u49 Z2524 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z167 u8 8),Z4085,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1317,Z5068,Z1317,Z1317⟩,⟨(R u120 Z2070 120),Z5675,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2867 120),(R (R Z7459 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z470,Z4228,Z470,Z470⟩,⟨(R u60 Z1431 60),(R (R Z5200 u84 84) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2238,Z6720,Z2238,Z2238⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7622 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z569,(R (R Z4523 u96 96) u103 103),Z569,Z569⟩,⟨Z1734,(R Z5347 u84 84),Z1734,Z1734⟩,⟨(R u45 Z2336 45),Z6887,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z953,(R Z4970 u87 87),Z953,Z953⟩,⟨Z1924,(R Z5545 u87 87),Z1924,Z1924⟩,⟨(R u113 Z2557 113),Z7343,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4132 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1351,(R Z5096 u86 86),Z1351,Z1351⟩,⟨Z2133,(R (R Z5726 u96 96) u103 103),Z2133,Z2133⟩,⟨(R u120 Z2887 120),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z497,(R (R Z4313 u86 86) u87 87),Z497,Z497⟩,⟨(R u93 Z1485 93),(R Z5225 u87 87),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2255,(R (R Z6784 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3320,Z7738,Z3320,Z3320⟩⟩,⟨⟨Z600,Z4571,Z600,Z600⟩,⟨Z1763,(R (R Z5392 u84 84) u103 103),Z1763,Z1763⟩,⟨(R u45 Z2395 45),Z6986,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,Z4995,Z1004,Z1004⟩,⟨Z1962,Z5593,Z1962,Z1962⟩,⟨(R u113 Z2613 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4158 u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1383,Z5121,Z1383,Z1383⟩,⟨Z2176,Z5796,Z2176,Z2176⟩,⟨Z2992,Z7513,Z2992,Z2992⟩⟩,⟨⟨Z521,(R Z4351 u86 86),Z521,Z521⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5250 u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2286,Z6810,Z2286,Z2286⟩,⟨Z3373,(R Z7845 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4626 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1818,(R Z5437 u86 86),Z1818,Z1818⟩,⟨(R (R Z2461 u16 16) u64 64),Z7085,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4050,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R Z5029 u103 103),Z1167,Z1167⟩,⟨Z1996,(R Z5627 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4198 u87 87),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1412,Z5151,Z1412,Z1412⟩,⟨Z2204,(R (R Z6321 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3045,Z7554,Z3045,Z3045⟩⟩,⟨⟨Z550,Z4446,Z550,Z550⟩,⟨(R (R Z1629 u16 16) u64 64),Z5279,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2314 109),Z6848,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3451⟩,⟨⟨(R Z745 u16 16),Z4911,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1834,(R (R Z5473 u86 86) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2506 113),(R Z7144 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,(R Z4953 u86 86),Z894,Z894⟩,⟨Z1862,(R Z5525 u87 87),Z1862,Z1862⟩,⟨(R u49 Z2528 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4091 u103 103),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1327,(R Z5079 u84 84),Z1327,Z1327⟩,⟨(R u72 Z2074 72),Z5688,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7463 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z476,(R (R Z4254 u84 84) u86 86),Z476,Z476⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5209 u86 86),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2242,Z6737,Z2242,Z2242⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7691,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z579,(R Z4531 u96 96),Z579,Z579⟩,⟨Z1749,(R (R (R Z5365 u84 84) u96 96) u103 103),Z1749,Z1749⟩,⟨(R u109 Z2356 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4974 u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1937,(R Z5553 u87 87),Z1937,Z1937⟩,⟨(R u49 Z2576 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z255,Z4139,Z255,Z255⟩,⟨Z1356,(R (R Z5104 u87 87) u96 96),Z1356,Z1356⟩,⟨Z2152,(R Z5738 u96 96),Z2152,Z2152⟩,⟨(R u113 Z2921 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z501,(R (R Z4327 u86 86) u96 96),Z501,Z501⟩,⟨(R u93 Z1491 93),(R Z5229 u87 87),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2260,(R (R Z6790 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3328,Z7745,Z3328,Z3328⟩⟩,⟨⟨Z607,(R Z4592 u103 103),Z607,Z607⟩,⟨Z1783,(R (R Z5419 u86 86) u87 87),Z1783,Z1783⟩,⟨(R u109 Z2412 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1011 u24 24),(R (R Z5004 u96 96) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1971,(R Z5601 u96 96),Z1971,Z1971⟩,⟨(R u113 Z2617 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z319,Z4163,Z319,Z319⟩,⟨Z1389,Z5129,Z1389,Z1389⟩,⟨Z2182,(R Z5818 u103 103),Z2182,Z2182⟩,⟨(R Z2996 u124 124),(R Z7521 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z530,(R Z4388 u87 87),Z530,Z530⟩,⟨Z1553,(R Z5258 u96 96),Z1553,Z1553⟩,⟨(R Z2292 u124 124),(R Z6817 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3385⟩,⟨⟨Z688,Z4651,Z688,Z688⟩,⟨Z1822,(R (R Z5446 u86 86) u103 103),Z1822,Z1822⟩,⟨Z2472,Z7090,Z2472,Z2472⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4055,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,Z5042,Z1254,Z1254⟩,⟨Z2003,(R Z5654 u96 96),Z2003,Z2003⟩,⟨(R u62 Z2751 62),(R (R Z7445 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4207,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1418,Z5159,Z1418,Z1418⟩,⟨Z2212,(R (R Z6338 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u60 Z3056 60),Z7562,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z556,(R Z4483 u103 103),Z556,Z556⟩,⟨Z1659,Z5292,Z1659,Z1659⟩,⟨(R u109 Z2319 109),Z6856,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3456⟩,⟨⟨Z768,Z4915,Z768,Z768⟩,⟨Z1838,(R (R Z5482 u86 86) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2510 113),(R Z7169 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z930 u84 84) u86 86),(R (R Z4958 u86 86) u103 103),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1869,(R (R Z5533 u87 87) u96 96),Z1869,Z1869⟩,⟨(R u49 Z2532 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4096,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1335,(R (R Z5088 u86 86) u87 87),Z1335,Z1335⟩,⟨(R u45 Z2095 45),(R Z5710 u96 96),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7468 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z483,(R Z4274 u84 84),Z483,Z483⟩,⟨(R u29 Z1468 29),(R Z5213 u86 86),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2246,Z6756,Z2246,Z2246⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7711 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4555,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1753,(R Z5375 u84 84),Z1753,Z1753⟩,⟨(R u109 Z2362 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z988 u87 87),Z4982,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1946,(R (R Z5561 u87 87) u103 103),Z1946,Z1946⟩,⟨(R u49 Z2588 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z4144,Z267,Z267⟩,⟨Z1360,(R Z5108 u87 87),Z1360,Z1360⟩,⟨Z2159,(R Z5761 u103 103),Z2159,Z2159⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7490,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z505,(R Z4336 u86 86),Z505,Z505⟩,⟨(R u29 Z1501 29),Z5237,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2270,Z6795,Z2270,Z2270⟩,⟨Z3337,Z7770,Z3337,Z3337⟩⟩,⟨⟨(R Z614 u80 80),Z4599,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1799,(R (R Z5424 u86 86) u87 87),Z1799,Z1799⟩,⟨Z2435,(R (R Z7071 u16 16) u80 80),Z2435,Z2435⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5012,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1975,Z5610,Z1975,Z1975⟩,⟨(R u60 Z2648 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z323 u8 8),Z4168,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1394,(R Z5139 u96 96),Z1394,Z1394⟩,⟨Z2186,Z5978,Z2186,Z2186⟩,⟨(R u60 Z3008 60),Z7529,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z541,(R Z4403 u87 87),Z541,Z541⟩,⟨(R u29 Z1564 29),(R Z5262 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2298 45),Z6833,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3417⟩,⟨⟨(R Z695 u16 16),Z4675,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1826,(R (R Z5455 u86 86) u96 96),Z1826,Z1826⟩,⟨Z2482,Z7096,Z2482,Z2482⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4069,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),Z5060,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,Z5663,Z2035,Z2035⟩,⟨(R u120 Z2763 120),(R (R Z7450 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4216,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u60 Z1422 60),(R Z5167 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2217,Z6350,Z2217,Z2217⟩,⟨(R u60 Z3067 60),Z7583,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z560,Z4495,Z560,Z560⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5321 u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6863,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3463⟩,⟨⟨(R Z774 u80 80),(R Z4926 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1846,(R Z5494 u86 86),Z1846,Z1846⟩,⟨(R u113 Z2514 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4931,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1854,(R Z5514 u87 87),Z1854,Z1854⟩,⟨(R u113 Z2519 113),Z7206,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z164 u8 8),(R Z4079 u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1304,(R Z5065 u103 103),Z1304,Z1304⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5672 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R Z7455 u16 16) u80 80),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z455,(R Z4224 u103 103),Z455,Z455⟩,⟨(R u60 Z1428 60),(R Z5195 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2235,Z6589,Z2235,Z2235⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7611 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z565,(R Z4519 u96 96),Z565,Z565⟩,⟨Z1712,(R (R Z5335 u84 84) u87 87),Z1712,Z1712⟩,⟨(R u45 Z2333 45),(R Z6877 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,(R Z4967 u87 87),Z936,Z936⟩,⟨(R u109 Z1906 109),(R Z5542 u87 87),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2554 113),Z7315,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4122,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,(R Z5093 u86 86),Z1348,Z1348⟩,⟨(R u109 Z2116 109),(R Z5719 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u88 Z2884 88) 120),(R (R Z7475 u16 16) u80 80),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z492,(R Z4294 u84 84),Z492,Z492⟩,⟨(R u29 Z1477 29),(R Z5222 u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2252 60),(R (R Z6780 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3317,Z7733,Z3317,Z3317⟩⟩,⟨⟨Z594,Z4564,Z594,Z594⟩,⟨Z1760,(R Z5385 u84 84),Z1760,Z1760⟩,⟨(R u45 Z2384 45),Z6950,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z998,Z4992,Z998,Z998⟩,⟨Z1951,Z5588,Z1951,Z1951⟩,⟨(R u113 Z2604 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z282,Z4154,Z282,Z282⟩,⟨Z1377,Z5118,Z1377,Z1377⟩,⟨Z2171,(R Z5789 u103 103),Z2171,Z2171⟩,⟨(R u60 Z2962 60),Z7498,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z518,(R Z4344 u86 86),Z518,Z518⟩,⟨(R u29 Z1506 29),(R Z5247 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2279,(R Z6805 u64 64),Z2279,Z2279⟩,⟨Z3357,Z7800,Z3357,Z3357⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4621 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1814 u103 103),(R Z5433 u86 86),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3899,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),Z5022,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1984,Z5620,Z1984,Z1984⟩,⟨(R u49 Z2682 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4192 u84 84),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1407,Z5148,Z1407,Z1407⟩,⟨Z2197,(R (R Z6313 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u127 Z3042 127),Z7546,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z546,(R Z4440 u103 103),Z546,Z546⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5272,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2305 45),Z6841,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3433⟩,⟨⟨(R Z721 u80 80),Z4908,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1831,(R (R Z5465 u86 86) u103 103),Z1831,Z1831⟩,⟨(R Z2487 u80 80),Z7122,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4942 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1858,(R Z5522 u87 87),Z1858,Z1858⟩,⟨(R u49 Z2525 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z172 72),Z4086,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1321,(R (R Z5073 u84 84) u86 86),Z1321,Z1321⟩,⟨(R u72 Z2071 72),(R Z5680 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u120 Z2868 120),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z471,Z4231,Z471,Z471⟩,⟨(R u60 Z1432 60),(R Z5201 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2239,(R (R Z6733 u16 16) u80 80),Z2239,Z2239⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7626 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4524 u96 96) u103 103),Z573,Z573⟩,⟨Z1735,(R (R Z5352 u84 84) u96 96),Z1735,Z1735⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6900 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R (R Z4971 u87 87) u103 103),Z954,Z954⟩,⟨Z1931,(R Z5546 u87 87),Z1931,Z1931⟩,⟨(R u113 Z2558 113),Z7345,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4134 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,(R Z5097 u86 86),Z1353,Z1353⟩,⟨Z2136,(R (R Z5727 u96 96) u103 103),Z2136,Z2136⟩,⟨Z2893,(R (R Z7479 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z498,(R (R Z4314 u86 86) u87 87),Z498,Z498⟩,⟨(R u93 Z1486 93),(R Z5226 u87 87),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2256 60),(R (R Z6785 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3323,(R Z7740 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z601,Z4572,Z601,Z601⟩,⟨Z1765,(R Z5398 u84 84),Z1765,Z1765⟩,⟨(R u45 Z2397 45),(R Z6991 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,Z4997,Z1005,Z1005⟩,⟨Z1963,(R Z5598 u96 96),Z1963,Z1963⟩,⟨(R u113 Z2614 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,(R Z4159 u103 103),Z291,Z291⟩,⟨Z1384,Z5122,Z1384,Z1384⟩,⟨Z2177,Z5797,Z2177,Z2177⟩,⟨(R (R Z2993 u124 124) u126 126),Z7516,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z522,(R Z4352 u86 86),Z522,Z522⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5251,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2289 u124 124),Z6811,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3375⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4627 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1819,(R Z5438 u86 86),Z1819,Z1819⟩,⟨Z2466,Z7086,Z2466,Z2466⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4051,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1169 u24 24),(R Z5030 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1998,Z5632,Z1998,Z1998⟩,⟨Z2734,(R (R Z7442 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4202,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1413,Z5152,Z1413,Z1413⟩,⟨Z2209,(R (R Z6322 u16 16) u80 80),Z2209,Z2209⟩,⟨(R Z3049 u124 124),(R Z7556 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z551,Z4447,Z551,Z551⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5280,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2315 109),Z6849,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3452⟩,⟨⟨(R Z747 u16 16),Z4912,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1835,(R Z5474 u86 86),Z1835,Z1835⟩,⟨(R u113 Z2507 113),(R Z7151 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,(R Z4954 u86 86),Z896,Z896⟩,⟨Z1865,(R Z5526 u87 87),Z1865,Z1865⟩,⟨(R u49 Z2529 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4092 u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1329,(R Z5081 u84 84),Z1329,Z1329⟩,⟨(R u120 (R u72 Z2075 72) 120),Z5693,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z7465 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z477,(R (R Z4258 u84 84) u87 87),Z477,Z477⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5210 u86 86),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2243,Z6742,Z2243,Z2243⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7697,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z580,(R Z4535 u96 96),Z580,Z580⟩,⟨Z1750,(R (R Z5366 u84 84) u96 96),Z1750,Z1750⟩,⟨(R u109 Z2357 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z4979,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1940,(R Z5554 u87 87),Z1940,Z1940⟩,⟨(R u49 Z2578 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z256,Z4140,Z256,Z256⟩,⟨Z1357,(R Z5105 u87 87),Z1357,Z1357⟩,⟨Z2156,(R Z5753 u103 103),Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z502,(R (R Z4328 u86 86) u96 96),Z502,Z502⟩,⟨(R u93 Z1493 93),(R Z5230 u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2261 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3331,Z7748,Z3331,Z3331⟩⟩,⟨⟨Z611,Z4594,Z611,Z611⟩,⟨Z1787,(R (R (R Z5420 u86 86) u87 87) u96 96),Z1787,Z1787⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7054,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3578⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R Z1014 u24 24),(R Z5005 u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1972,(R Z5602 u96 96),Z1972,Z1972⟩,⟨Z2626,(R (R Z7419 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z320,Z4164,Z320,Z320⟩,⟨Z1390,(R Z5130 u103 103),Z1390,Z1390⟩,⟨Z2183,(R Z5823 u103 103),Z2183,Z2183⟩,⟨(R (R Z2998 u124 124) u126 126),Z7522,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z531,(R (R Z4390 u87 87) u103 103),Z531,Z531⟩,⟨(R u29 Z1554 29),(R Z5259 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2293 u124 124),Z6829,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3408⟩,⟨⟨Z689,Z4653,Z689,Z689⟩,⟨Z1823,(R Z5447 u86 86),Z1823,Z1823⟩,⟨Z2473,Z7091,Z2473,Z2473⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4062 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R Z5057 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,(R (R Z5655 u96 96) u103 103),Z2030,Z2030⟩,⟨(R u62 Z2752 62),(R (R Z7446 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z406,Z4208,Z406,Z406⟩,⟨Z1419,Z5160,Z1419,Z1419⟩,⟨Z2213,(R (R Z6341 u16 16) u80 80),Z2213,Z2213⟩,⟨(R u60 Z3060 60),(R Z7563 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z557,(R Z4484 u103 103),Z557,Z557⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5293,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2321 109),Z6857,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3458⟩,⟨⟨(R Z771 u80 80),(R Z4922 u86 86),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1839,(R (R Z5483 u86 86) u103 103),Z1839,Z1839⟩,⟨(R u113 Z2511 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z4959 u86 86),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1870,(R (R (R Z5534 u87 87) u96 96) u103 103),Z1870,Z1870⟩,⟨(R u113 Z2550 113),Z7307,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z4098,Z194,Z194⟩,⟨Z1342,(R Z5089 u86 86),Z1342,Z1342⟩,⟨(R u45 Z2096 45),(R Z5711 u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2880 120),(R (R Z7471 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z486,(R Z4275 u84 84),Z486,Z486⟩,⟨(R u29 Z1469 29),(R (R Z5214 u86 86) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2247,Z6766,Z2247,Z2247⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7718,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R Z588 u16 16),Z4556,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1755,(R Z5376 u84 84),Z1755,Z1755⟩,⟨(R u109 Z2364 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z991,(R Z4983 u103 103),Z991,Z991⟩,⟨Z1947,(R Z5566 u87 87),Z1947,Z1947⟩,⟨(R u49 Z2589 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4147 u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1362,(R Z5109 u87 87),Z1362,Z1362⟩,⟨Z2161,(R Z5762 u103 103),Z2161,Z2161⟩,⟨(R u62 Z2952 62),Z7492,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z507,(R (R Z4338 u86 86) u103 103),Z507,Z507⟩,⟨(R u29 Z1502 29),Z5238,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2272,Z6799,Z2272,Z2272⟩,⟨Z3339,Z7773,Z3339,Z3339⟩⟩,⟨⟨Z615,Z4600,Z615,Z615⟩,⟨Z1800,(R (R Z5425 u86 86) u87 87),Z1800,Z1800⟩,⟨Z2440,(R (R Z7074 u16 16) u80 80),Z2440,Z2440⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1105,(R Z5013 u103 103),Z1105,Z1105⟩,⟨Z1976,Z5612,Z1976,Z1976⟩,⟨(R Z2651 u56 56),(R (R Z7434 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u72 Z328 72),Z4170,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1395,(R (R Z5140 u96 96) u103 103),Z1395,Z1395⟩,⟨Z2187,Z6006,Z2187,Z2187⟩,⟨(R u60 Z3009 60),Z7532,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z542,(R Z4427 u96 96),Z542,Z542⟩,⟨(R u29 Z1565 29),(R Z5263 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2299 45),Z6834,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3420⟩,⟨⟨Z696,Z4676,Z696,Z696⟩,⟨Z1827,(R (R (R Z5456 u86 86) u96 96) u103 103),Z1827,Z1827⟩,⟨(R Z2483 u80 80),Z7098,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4070,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),Z5061,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R Z5664 u103 103),Z2041,Z2041⟩,⟨(R u120 Z2772 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z429,Z4217,Z429,Z429⟩,⟨(R u60 Z1423 60),Z5172,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2220,Z6365,Z2220,Z2220⟩,⟨(R u60 Z3068 60),(R Z7587 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z561,Z4496,Z561,Z561⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5322 u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2329,Z6869,Z2329,Z2329⟩,Z3464⟩,⟨⟨Z776,Z4927,Z776,Z776⟩,⟨Z1847,(R Z5509 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2515 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4932,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1855,(R Z5515 u87 87),Z1855,Z1855⟩,⟨(R u113 Z2521 113),Z7240,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z165,Z4083,Z165,Z165⟩,⟨Z1307,Z5066,Z1307,Z1307⟩,⟨(R u120 Z2068 120),Z5673,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7456 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z459,Z4226,Z459,Z459⟩,⟨(R u60 Z1429 60),(R (R Z5197 u84 84) u96 96),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2236,(R Z6597 u64 64),Z2236,Z2236⟩,⟨(R u60 Z3076 60),Z7612,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z567,(R Z4520 u96 96),Z567,Z567⟩,⟨Z1723,(R Z5343 u84 84),Z1723,Z1723⟩,⟨(R u45 Z2334 45),(R Z6880 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R (R Z4968 u87 87) u96 96),Z941,Z941⟩,⟨(R u109 Z1917 109),(R (R Z5543 u87 87) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2555 113),Z7316,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4123,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1349,(R (R Z5094 u86 86) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R Z5720 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z7476 u16 16) u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z495,(R Z4295 u84 84),Z495,Z495⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5223 u87 87),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2253,(R (R Z6782 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3318,Z7734,Z3318,Z3318⟩⟩,⟨⟨Z595,Z4567,Z595,Z595⟩,⟨Z1761,(R (R Z5390 u84 84) u103 103),Z1761,Z1761⟩,⟨(R u45 Z2386 45),Z6957,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,Z4993,Z999,Z999⟩,⟨Z1957,Z5589,Z1957,Z1957⟩,⟨(R u113 Z2605 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4155,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1381,(R Z5119 u103 103),Z1381,Z1381⟩,⟨Z2174,(R Z5790 u103 103),Z2174,Z2174⟩,⟨(R u62 Z2965 62),Z7499,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z519,(R Z4347 u86 86),Z519,Z519⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5248,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2281,Z6807,Z2281,Z2281⟩,⟨Z3359,(R Z7811 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4623 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1815,(R (R Z5435 u86 86) u103 103),Z1815,Z1815⟩,⟨(R (R Z2459 u16 16) u64 64),Z7082,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3907,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1160,Z5023,Z1160,Z1160⟩,⟨Z1986,(R Z5625 u103 103),Z1986,Z1986⟩,⟨(R u113 Z2713 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4194 u86 86),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1408,(R Z5149 u103 103),Z1408,Z1408⟩,⟨Z2198,(R (R Z6314 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u127 Z3043 127),Z7552,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z547,Z4442,Z547,Z547⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5277 u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6842,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3434⟩,⟨⟨Z722,Z4909,Z722,Z722⟩,⟨Z1832,(R Z5466 u86 86),Z1832,Z1832⟩,⟨(R u49 Z2490 49),Z7125,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4947 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1859,(R Z5523 u87 87),Z1859,Z1859⟩,⟨(R u49 Z2526 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z174 72),Z4087,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1322,(R (R Z5074 u84 84) u87 87),Z1322,Z1322⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z5682 u103 103),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z7461 u16 16) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z472,Z4235,Z472,Z472⟩,⟨(R u60 Z1433 60),(R Z5203 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2240,Z6734,Z2240,Z2240⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7629 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z574,(R Z4527 u96 96),Z574,Z574⟩,⟨Z1736,(R Z5358 u84 84),Z1736,Z1736⟩,⟨(R u45 Z2338 45),Z6918,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z959,(R Z4972 u87 87),Z959,Z959⟩,⟨Z1934,(R (R Z5551 u87 87) u103 103),Z1934,Z1934⟩,⟨Z2574,Z7351,Z2574,Z2574⟩⟩,⟨⟨Z244,(R Z4136 u87 87),Z244,Z244⟩,⟨Z1354,(R Z5102 u87 87),Z1354,Z1354⟩,⟨Z2150,(R Z5732 u96 96),Z2150,Z2150⟩,⟨(R u49 Z2895 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z499,(R Z4319 u86 86),Z499,Z499⟩,⟨(R u93 Z1489 93),(R (R Z5227 u87 87) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2258 60),(R (R Z6786 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3325,Z7742,Z3325,Z3325⟩⟩,⟨⟨Z605,(R Z4589 u103 103),Z605,Z605⟩,⟨Z1770,(R Z5403 u84 84),Z1770,Z1770⟩,⟨(R u109 Z2409 109),(R Z7015 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,(R Z5002 u96 96),Z1009,Z1009⟩,⟨Z1968,(R Z5599 u96 96),Z1968,Z1968⟩,⟨(R u113 Z2615 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4160 u103 103),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1385,(R Z5127 u96 96),Z1385,Z1385⟩,⟨Z2178,Z5802,Z2178,Z2178⟩,⟨(R (R Z2994 u124 124) u126 126),Z7517,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z524,(R Z4369 u87 87),Z524,Z524⟩,⟨(R u93 Z1532 93),Z5252,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2290,Z6812,Z2290,Z2290⟩,Z3382⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4628 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1820,(R (R Z5443 u86 86) u96 96),Z1820,Z1820⟩,⟨Z2467,Z7088,Z2467,Z2467⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1170 u24 24),Z5036,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1999,Z5633,Z1999,Z1999⟩,⟨(R u62 Z2742 62),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4203,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1414,(R Z5157 u103 103),Z1414,Z1414⟩,⟨Z2210,(R (R Z6326 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u60 Z3054 60),Z7557,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z554,Z4451,Z554,Z554⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5285 u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2317 109),Z6850,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3454⟩,⟨⟨(R Z748 u16 16),(R Z4913 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1836,(R Z5475 u86 86),Z1836,Z1836⟩,⟨(R u113 Z2508 113),Z7158,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,(R (R Z4955 u86 86) u96 96),Z906,Z906⟩,⟨Z1866,(R Z5527 u87 87),Z1866,Z1866⟩,⟨(R u49 Z2530 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z182,Z4094,Z182,Z182⟩,⟨Z1330,(R Z5082 u84 84),Z1330,Z1330⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z5708 u96 96),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7466 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z478,(R Z4268 u84 84),Z478,Z478⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R Z5211 u86 86) u96 96),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2244,Z6743,Z2244,Z2244⟩,⟨(R u127 Z3243 127),Z7699,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z581,(R Z4536 u96 96),Z581,Z581⟩,⟨Z1751,(R (R Z5367 u84 84) u96 96),Z1751,Z1751⟩,⟨(R u109 Z2359 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4980 u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1943,(R (R Z5559 u87 87) u103 103),Z1943,Z1943⟩,⟨(R u49 Z2579 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z264,Z4142,Z264,Z264⟩,⟨Z1358,(R Z5106 u87 87),Z1358,Z1358⟩,⟨Z2157,Z5754,Z2157,Z2157⟩,⟨(R Z2942 u125 125),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z503,(R Z4332 u86 86),Z503,Z503⟩,⟨(R (R u93 Z1499 93) u125 125),Z5235,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2262 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3333,Z7751,Z3333,Z3333⟩⟩,⟨⟨(R Z612 u80 80),Z4595,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1788,(R (R Z5422 u86 86) u87 87),Z1788,Z1788⟩,⟨(R u109 Z2421 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R Z5006 u96 96),Z1042,Z1042⟩,⟨Z1973,(R Z5603 u96 96),Z1973,Z1973⟩,⟨Z2628,(R (R Z7420 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z321 u8 8),Z4166,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1391,Z5133,Z1391,Z1391⟩,⟨Z2184,Z5838,Z2184,Z2184⟩,⟨Z2999,Z7524,Z2999,Z2999⟩⟩,⟨⟨Z536,(R Z4393 u87 87),Z536,Z536⟩,⟨(R u29 Z1555 29),(R (R Z5260 u96 96) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2294 u124 124),Z6830,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3412⟩,⟨⟨(R Z692 u16 16),Z4655,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1824,(R Z5449 u86 86),Z1824,Z1824⟩,⟨Z2475,Z7093,Z2475,Z2475⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4063 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1266 29),(R Z5058 u86 86),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2031,(R Z5656 u96 96),Z2031,Z2031⟩,⟨(R u62 Z2754 62),(R (R Z7447 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4209 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1420 60),(R Z5165 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2214,(R (R Z6342 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u60 Z3061 60),Z7580,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z558,Z4486,Z558,Z558⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5298,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2322 109),Z6858,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3460⟩,⟨⟨(R Z772 u80 80),(R Z4923 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1840,(R Z5488 u86 86),Z1840,Z1840⟩,⟨(R u113 Z2512 113),Z7180,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z4960 u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1871,(R (R Z5535 u87 87) u96 96),Z1871,Z1871⟩,⟨(R u113 Z2551 113),Z7310,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4099,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,(R Z5090 u86 86),Z1344,Z1344⟩,⟨Z2107,(R Z5712 u96 96),Z2107,Z2107⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z7472 u16 16) u80 80),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z488,(R Z4278 u84 84),Z488,Z488⟩,⟨(R u29 Z1471 29),(R Z5215 u86 86),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2248 60),Z6770,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7722 u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4557 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1756,(R Z5377 u84 84),Z1756,Z1756⟩,⟨(R Z2381 u126 126),(R (R Z6942 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z4984,Z992,Z992⟩,⟨Z1948,(R Z5567 u87 87),Z1948,Z1948⟩,⟨(R u49 Z2591 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4148 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1365,(R Z5110 u87 87),Z1365,Z1365⟩,⟨Z2164,(R Z5763 u103 103),Z2164,Z2164⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7494,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z509,(R (R Z4339 u86 86) u103 103),Z509,Z509⟩,⟨(R u29 Z1503 29),(R Z5239 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2273,Z6800,Z2273,Z2273⟩,⟨Z3351,Z7776,Z3351,Z3351⟩⟩,⟨⟨(R Z616 u80 80),Z4602,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1811,(R (R Z5426 u86 86) u87 87),Z1811,Z1811⟩,⟨Z2446,(R (R Z7076 u16 16) u80 80),Z2446,Z2446⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3878,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,Z5015,Z1114,Z1114⟩,⟨Z1981,(R Z5617 u103 103),Z1981,Z1981⟩,⟨(R u120 Z2660 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4171,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1396,(R Z5141 u96 96),Z1396,Z1396⟩,⟨Z2188,(R (R Z6173 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u127 Z3037 127),Z7533,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z543,(R Z4428 u96 96),Z543,Z543⟩,⟨(R u29 Z1567 29),(R Z5269 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2301 45),(R Z6838 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3422⟩,⟨⟨(R Z718 u80 80),Z4904,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1828,(R (R Z5457 u86 86) u96 96),Z1828,Z1828⟩,⟨(R Z2484 u80 80),Z7099,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z4071,Z141,Z141⟩,⟨(R u93 Z1287 93),(R Z5062 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u56 56),Z5665,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4219,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,Z5173,Z1424,Z1424⟩,⟨Z2223,Z6378,Z2223,Z2223⟩,⟨(R u60 Z3072 60),Z7607,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z562,(R Z4515 u96 96),Z562,Z562⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5327 u84 84) u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2330 45),Z6870,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨Z830,Z4928,Z830,Z830⟩,⟨Z1848,(R (R Z5510 u87 87) u96 96),Z1848,Z1848⟩,⟨(R u113 Z2516 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26245 ok26245)
