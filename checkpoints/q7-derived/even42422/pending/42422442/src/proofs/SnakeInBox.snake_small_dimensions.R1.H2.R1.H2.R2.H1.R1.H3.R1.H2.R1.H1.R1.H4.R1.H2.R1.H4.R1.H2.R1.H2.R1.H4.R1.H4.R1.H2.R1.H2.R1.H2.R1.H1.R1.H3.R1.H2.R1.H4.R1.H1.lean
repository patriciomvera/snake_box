import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s34650 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490077) (lf 7969885243834116915238) (lf 155653)) (node (lf 1026919682631049378) (lf 954873085252239432) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172896167502018) (lf 7527082324569524437036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 1071964473856475204) (lf 1990891) (lf 1990891))) (node (node (lf 9740205138888510980100) (lf 3490135) (lf 140750642741316) (lf 9740205138888510980100)) (node (lf 1062952877763674252) (lf 6715317483540607893520) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124504285601103884) (lf 9298239976024551850036) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016382146554406048989228) (lf 828737101985349640) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671480967) (lf 702640711203520528) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025301) (lf 9371954874934276915216) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 138553498501216) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753663525096) (lf 140746884644876) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118208171532435) (lf 1008893184392585246) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 117658213859356) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 16845553686) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 972859988790083606) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1204363) (lf 3457327) (lf 12348489776) (lf 1204363)) (node (lf 2617548809) (lf 13691543628) (lf 2617548809) (lf 2617548809)) (node (lf 8486466154191170060422) (lf 9371900847131911159852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 16846274670) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3514795) (lf 129757942218856) (lf 1155085)) (node (lf 131403384971431) (lf 9297870661063897497616) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040648847) (lf 9298167919530025418806) (lf 16040648847) (lf 16040648847)) (node (lf 139104127393965) (lf 8560181037701221892104) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724190736521) (lf 9664225296) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730988573316399126) (lf 6715389547731715719196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 1130504670667014152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664576181) (lf 9529851918) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101165137297544) (lf 900827139401121836) (lf 101165137297544) (lf 101165137297544)) (node (lf 16980091053) (lf 9297933719155262193694) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 1071946881670430756) (lf 14832738461) (lf 14832738461)) (node (lf 2105473) (lf 8560036937906308562980) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 16375513136) (lf 10000343173)) (node (lf 7046832137) (lf 1080981565829988419) (lf 7046832137) (lf 7046832137)) (node (lf 110514274869385) (lf 100067235512366) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 5534653800828964536328) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552868493) (lf 3309935) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703085) (lf 95667175669776) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 116561923440716) (lf 1744981) (lf 1744981)) (node (lf 16175194343) (lf 7969669056758351577100) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 918820090991370268) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 6715425576528734748700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 747682759690207244) (lf 14564384969) (lf 14564384969)) (node (lf 13798732086115580952630) (lf 129751902421006) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 121506572181645) (lf 878301994572759086) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819226783) (lf 8265042151815214858270) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1071947981182058534) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 9445561718239270469668) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 7969885253729721565240) (lf 2617434119)) (node (lf 90671650296583557193433100) (lf 16107044931) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5167996939) (lf 131953073193006) (lf 5167996939) (lf 5167996939)) (node (lf 1080992019110461640) (lf 738665108900970504) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961376916589078724614) (lf 3187075) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64324987412517) (lf 7822338300747308433424) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307415701) (lf 9371954912317672259668) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913457) (lf 101164465455116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 774706001822973982) (lf 1237015) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 109961632350236) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 1044920335231418382) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 1153002877057630228) (lf 1040507) (lf 1040507))) (node (node (lf 6509797393) (lf 12080144436) (lf 6509797393) (lf 6509797393)) (node (lf 1630403) (lf 9371909846634584522782) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1130511270958104632) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 9445795905419894161444) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286731) (lf 3440927) (lf 130853024677926) (lf 286731)) (node (lf 1368103) (lf 13422362659) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 98967589650476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 13288824902) (lf 1990819) (lf 1990819))) (node (node (lf 9731907717) (lf 3293529) (lf 118760544075846) (lf 9731907717)) (node (lf 61026184060971) (lf 8264843985735028801552) (lf 61026184060971) (lf 61026184060971)) (node (lf 121509793800333) (lf 8265042165009354391606) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 1062924286098276360) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 783715955024183312) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 138548129792016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 139654083887216) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662515) (lf 9003074034455920082956) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 10940039198) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 9371954881531346681884) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 90170355744804) (lf 6241820701) (lf 6241820701)) (node (lf 70927023792239) (lf 108861718052886) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1597587) (lf 3391797) (lf 1153022668266995760) (lf 1597587)) (node (lf 7046832167) (lf 1135019269370642508) (lf 7046832167) (lf 7046832167)) (node (lf 40136939708425) (lf 123156845821996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 16510050422) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3178857) (lf 140753058660456) (lf 42334217805837)) (node (lf 855780147877691534) (lf 7822194185559232315408) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130855441318030) (lf 139650191573046) (lf 130855441318030) (lf 130855441318030)) (node (lf 9298240007368015970476) (lf 134149546344456) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9731948680) (lf 1143993478645571600) (lf 9731948680) (lf 9731948680)) (node (lf 101717107859607) (lf 8264916049926136627228) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 10402988040) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664330421) (lf 1098956382188994574) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118759605043336) (lf 963864889196724268) (lf 118759605043336) (lf 118759605043336)) (node (lf 4228309023) (lf 9297942726354516951070) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 1153011674963247140) (lf 6510338135) (lf 6510338135)) (node (lf 70926889525345) (lf 828752495148138532) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 1108004263508508720) (lf 11074117765)) (node (lf 11745468587) (lf 1144031961552699459) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 7822338317239982850094) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 76974940848136) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 3457393) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 7379517363785671557136) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 8855446073854818779212) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194287) (lf 90169349013516) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925139) (lf 1008895937198424092) (lf 12147925139) (lf 12147925139)) (node (lf 1515703) (lf 8855247889082935050268) (lf 1515703) (lf 1515703)) (node (lf 15101272265) (lf 882790748511567884) (lf 15101272265) (lf 15101272265)) (node (lf 135805995245751) (lf 8560262105793049591822) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 990895282651873420) (lf 1080959579020197934) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17248526521) (lf 8265060166213724373022) (lf 17248526521) (lf 17248526521)) (node (lf 1843297) (lf 138001057775664) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 130854232637496) (lf 10134560903)) (node (lf 90673421238057828838834188) (lf 1144046259834699888) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1925323) (lf 7379517383576880857140) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 8560027915313891016712) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 3416479) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 9298077826646756917264) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 9372081013107238862932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111225898279995991999184944) (lf 7969876222341210996748) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10256777044238822162438) (lf 810734798842003486) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548443) (lf 8265060165114212745244) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 882786895388696596) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 127553281785876) (lf 2056427) (lf 2056427))) (node (node (lf 352291) (lf 1144013269854871604) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 9371954882630858309662) (lf 46734412161093) (lf 46734412161093)) (node (lf 843811) (lf 1130531062167699512) (lf 843811) (lf 843811)) (node (lf 3457297) (lf 11140464678) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 8781623047872106397734) (lf 1138821)) (node (lf 127005875364007) (lf 1135017070347386952) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 109962706092076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 1130531063107223622) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3440987) (lf 135253218738246) (lf 1138699)) (node (lf 61026049810471) (lf 9371648630159615164432) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062962225558880396) (lf 8265060179407863906358) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057823949) (lf 8707691939896383438856) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140973577) (lf 918813493921603600) (lf 1140973577) (lf 1140973577)) (node (lf 1499191) (lf 6641539521041959993372) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 698134917183275016) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056519836713138) (lf 9076473702282449567758) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14563860629) (lf 1134993975838007326) (lf 14563860629) (lf 14563860629)) (node (lf 1548469) (lf 139648446742556) (lf 1548469) (lf 1548469)) (node (lf 15101305045) (lf 882795697320525860) (lf 15101305045) (lf 15101305045)) (node (lf 115457138711704186097745982) (lf 129752439291926) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 13288128560) (lf 1409359877)) (node (lf 3825606693) (lf 1008922871206674499) (lf 3825606693) (lf 3825606693)) (node (lf 57730333745221) (lf 138550008840236) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 1044953871208480856) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787531) (lf 3195245) (lf 140753327095916) (lf 112709673787531)) (node (lf 1071961176664227982) (lf 94567664025616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 8855446071655795523656) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574767) (lf 9445705818034183798792) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82814444134824463330082835) (lf 774708756574732316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 9371720694350722990108) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691792317210438565960) (lf 1130531058946473992) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1103514964915290292) (lf 7969876223440722624526) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1286299) (lf 11544059948) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 8264952079822667284510) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 828753601303609382) (lf 6376054815) (lf 6376054815)) (node (lf 17249067249) (lf 1062939679261065252) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 1153049056546455600) (lf 13221798021)) (node (lf 15772016811) (lf 15033172035) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258756) (lf 9298113871936450363438) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15503777959) (lf 6124958618387998687240) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582794) (lf 3309941) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282405043) (lf 8855256889685120040976) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 131955086458956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040911023) (lf 747674507178983436) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147990677) (lf 10940022812) (lf 12147990677) (lf 12147990677)) (node (lf 499755) (lf 7379517370382741323804) (lf 499755) (lf 499755)) (node (lf 761883) (lf 1062934733606715404) (lf 761883) (lf 761883)) (node (lf 135805189939383) (lf 9076897040647423164430) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86441664369572064459407374) (lf 819754099167117364) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17181425852) (lf 7896161313535881281566) (lf 17181425852) (lf 17181425852)) (node (lf 141302345490649) (lf 127553751547952) (lf 141302345490649) (lf 141302345490649)) (node (lf 3514795) (lf 135250937036836) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 108864805060676) (lf 11208351879)) (node (lf 130303739125901) (lf 17046986878) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710733) (lf 8855355988668131672116) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 747672308155727880) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3539325) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025196665124454420) (lf 116557896908816) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 9371954913417183887446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 8560181039900245147660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429642899) (lf 900827138461597726) (lf 14429642899) (lf 14429642899)) (node (lf 1564827) (lf 7896161312436369653788) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 16845537300) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672658419804) (lf 9003056024455457079316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1400995) (lf 954863182198366262) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 138549069316126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 13153894427) (lf 1925349) (lf 1925349)) (node (lf 3162391) (lf 1098969576328527910) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 9445777892120896274470) (lf 1138823)) (node (lf 1035927981061849222) (lf 963882476215304259) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 8855355984270085161004) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 16846225512) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3375457) (lf 9076843028238220197958) (lf 13624254603)) (node (lf 91277957880799342247591950) (lf 7822131135164449013776) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040681671) (lf 8265105215404137693238) (lf 16040681671) (lf 16040681671)) (node (lf 132507057627309) (lf 7969876220142187741192) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175837705) (lf 1008885487811190800) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424633159703) (lf 8855148809891132719132) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1130494775062216712) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781667380) (lf 747675606690611214) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 12416360585) (lf 1144021518340046878) (lf 12416360585) (lf 12416360585)) (node (lf 12685058221) (lf 7895981169550786134046) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 1044925283906158628) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106302) (lf 747687701318516772) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630618117) (lf 3473719) (lf 14496235568) (lf 4630618117)) (node (lf 7046897701) (lf 14228676692) (lf 7046897701) (lf 7046897701)) (node (lf 12101532535098123534404) (lf 98967723868206) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449927751) (lf 1108013062084804712) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 3211631) (lf 9003056061838852423768) (lf 95117487743109)) (node (lf 3288719377) (lf 7527055287578597376016) (lf 3288719377) (lf 3288719377)) (node (lf 16309215443) (lf 131954818023496) (lf 16309215443) (lf 16309215443)) (node (lf 13503521126143666995246) (lf 9076897037348888281096) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12013723795) (lf 783712101566103580) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8264925057125391384604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 1153006725885853704) (lf 119311441764553) (lf 119311441764553)) (node (lf 65427854778423) (lf 7969885230639977381902) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1286173) (lf 1135014320024813612) (lf 1286173) (lf 1286173)) (node (lf 2089151) (lf 7896026205547059920926) (lf 2089151) (lf 2089151)) (node (lf 17114603743) (lf 16845684774) (lf 17114603743) (lf 17114603743)) (node (lf 17249050849) (lf 1153011673150652452) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 1108019656671526960) (lf 2617319431)) (node (lf 26941055082509) (lf 1144037461594194016) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258696) (lf 8855446057362144362542) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404873) (lf 8559928836122088685576) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308920467) (lf 7822320286348798918672) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 9372081008709192351820) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 1044912086343614476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295670933) (lf 1134992876326379548) (lf 14295670933) (lf 14295670933)) (node (lf 516139) (lf 9297978754052024352796) (lf 516139) (lf 516139)) (node (lf 679963) (lf 85221681004558) (lf 679963) (lf 679963)) (node (lf 1112522164304265398) (lf 91269397528596) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459918) (lf 963869282075697204) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 8265105202209998159902) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 138005084799024) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227913) (lf 8707908128071660404772) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3539285) (lf 127556503011396) (lf 13356032135)) (node (lf 130304812884109) (lf 1144052856904466556) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249052438445024641036) (lf 8265105214304626065460) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930605) (lf 8560036922513145774088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911371) (lf 3441023) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 9371909838938003128336) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106488855) (lf 139652339056726) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731837160) (lf 129751768203276) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282159239) (lf 954870333990141982) (lf 12282159239) (lf 12282159239)) (node (lf 2056371) (lf 9298113862040845713436) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 738675561106538518) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 747680004737122326) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6778363941) (lf 1135007169977540662) (lf 6778363941) (lf 6778363941)) (node (lf 117111478853765) (lf 7822203208151649861676) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 972885282054144068) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 8707691956389057855526) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 8560181054193896308774) (lf 286725)) (node (lf 1026915284114751620) (lf 963880277192015939) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7822338331541218279556) (lf 7822230229749414133804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 1098986069003108379) (lf 1925315) (lf 1925315))) (node (node (lf 9731907719) (lf 3178841) (lf 8560262135479863541828) (lf 9731907719)) (node (lf 8707709974640019669132) (lf 7379400270195359711248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 138550545711156) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 9127198728) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222791) (lf 878287698908119056) (lf 11745222791) (lf 11745222791)) (node (lf 134702322458773) (lf 131951059927056) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 139653010145376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913395) (lf 8560262104693537964044) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 1080953531370700830) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 9298122869240100470812) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 1044920335768289302) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513899808129212) (lf 1107967979624464406) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335435) (lf 3244337) (lf 1044936275599491120) (lf 1335435)) (node (lf 7046750245) (lf 13690830915) (lf 7046750245) (lf 7046750245)) (node (lf 1646665) (lf 8265105209906579554348) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 16375513115) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957921293) (lf 3162467) (lf 130857453863016) (lf 24740957921293)) (node (lf 131403384971407) (lf 9371657637358869921808) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040845455) (lf 9371954895824997842998) (lf 16040845455) (lf 16040845455)) (node (lf 9298240007368016167116) (lf 118756383326216) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 79724123619464) (lf 13087408144) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957927) (lf 7527046286976412385308) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 882790748243132424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 134706483601589) (lf 972855590743572494) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118757323341960) (lf 918828892922937388) (lf 118757323341960) (lf 118757323341960)) (node (lf 16980091037) (lf 7895990176750040891422) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 1130537657895387172) (lf 16980353181) (lf 16980353181)) (node (lf 70927023841393) (lf 8707610890496253411364) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074084997) (lf 3473723) (lf 16509747248) (lf 11074084997)) (node (lf 7046897673) (lf 14362632278) (lf 7046897673) (lf 7046897673)) (node (lf 128107668906183) (lf 7822320302841473335342) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 6051162634893771505672) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 3342703) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672337) (lf 9297942718657935556624) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327403610181) (lf 9298113888429124780108) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192058031) (lf 8559964867118130970636) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 918841536836894748) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 7822230220953321111580) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 85221546786828) (lf 123709622493385) (lf 123709622493385)) (node (lf 113039213249465437307715638) (lf 130851414065166) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 846763051944411276) (lf 900827139535339566) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325167) (lf 109961766567966) (lf 17114325167) (lf 17114325167)) (node (lf 2089183) (lf 1098969578946330662) (lf 2089183) (lf 2089183)) (node (lf 3219847) (lf 107763145932836) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3375433) (lf 8560181064089500958776) (lf 4764917767)) (node (lf 90673421238059478307651620) (lf 16107724912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679563) (lf 138550143057966) (lf 1679563) (lf 1679563)) (node (lf 128108541542600) (lf 6789140484234552836104) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 8265060158517142978576) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 131955623329876) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926084186217) (lf 8707691942095406694412) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 47832447049751) (lf 878296495940796446) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 9298059818845317169180) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 1062934733740933134) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 101165002326036) (lf 2072827) (lf 2072827))) (node (node (lf 158336117080080) (lf 13087703092) (lf 158336117080080) (lf 158336117080080)) (node (lf 1663171) (lf 8855446048566051340318) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 12349300792) (lf 876645) (lf 876645)) (node (lf 3211535) (lf 9076897052742051069988) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3490079) (lf 135251071254566) (lf 286739)) (node (lf 3691372583) (lf 13423108168) (lf 3691372583) (lf 3691372583)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 16845946950) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004101) (lf 3342681) (lf 127556637229126) (lf 13490004101)) (node (lf 26941189316623) (lf 8855139796094808195088) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 109963377180726) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 1098953083654111240) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9346855575561) (lf 810727102260609040) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002839869819446395028) (lf 139647641436176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415315) (lf 9372081028500401651824) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880275) (lf 9076897039547911536652) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551422750854) (lf 10603749406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 131951865233436) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 90168208261156) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227999) (lf 8560181045397803286550) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 13153894448) (lf 7158066364012550996100)) (node (lf 3825524745) (lf 1144026463994478659) (lf 3825524745) (lf 3825524745)) (node (lf 57730333745223) (lf 9298167914032467279916) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 16846340214) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 130857722298476) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 7895981161854204739600) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783528078) (lf 112163608428616) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298226494919463764140) (lf 135249057988616) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731932296) (lf 734173611149213724) (lf 9731932296) (lf 9731932296)) (node (lf 135802102669479) (lf 8855211860285916020764) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 16845438984) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513980628) (lf 101164599672846) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 237595) (lf 963864884029186092) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 9371729702649489375262) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 91269867372582) (lf 8523620447) (lf 8523620447)) (node (lf 141304359002337) (lf 11006246948) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 1153040260453302320) (lf 13221601413)) (node (lf 11611234443) (lf 1080987066810892384) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 8265060175009817395246) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 7969624018563054534664) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 7527091316375616405520) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 123158993305676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718443) (lf 8707601870102859120652) (lf 17114718443) (lf 17114718443))) (node (node (lf 14295408787) (lf 1080953531236483100) (lf 14295408787) (lf 14295408787)) (node (lf 1515701) (lf 98966515908636) (lf 1515701) (lf 1515701)) (node (lf 1008925627905638600) (lf 10403020812) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310323415) (lf 8781623034677966864398) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8117414155484147122316) (lf 11678277678) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12752224440) (lf 8855355976573503766558) (lf 12752224440) (lf 12752224440)) (node (lf 6510338137) (lf 108862053597232) (lf 6510338137) (lf 6510338137)) (node (lf 3416479) (lf 129753378816036) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 3440973) (lf 134152767569976) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 16912769148) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663115) (lf 8264961099116549947444) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 8707601867903835865096) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 3441021) (lf 9731956875) (lf 9731956875)) (node (lf 93089501971846011145191444) (lf 9371864802941729341456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 8855446079352376918102) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577380161132323242032) (lf 8560172032700990390284) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10256777044239291965446) (lf 878300893987373086) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056381) (lf 8855355975473992138780) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 882790749048438804) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 129752305074196) (lf 2072701) (lf 2072701))) (node (node (lf 417827) (lf 900819985864613942) (lf 417827) (lf 417827)) (node (lf 55531042086981) (lf 131951999451166) (lf 55531042086981) (lf 55531042086981)) (node (lf 942187) (lf 891820488761327684) (lf 942187) (lf 942187)) (node (lf 3391763) (lf 972868784883105830) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 9445705834526858215462) (lf 1204357)) (node (lf 819750800901554310) (lf 1144024264971190339) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504384708614) (lf 7822338316140471222316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258181) (lf 14496784472) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3473755) (lf 140750776959046) (lf 1006739467)) (node (lf 61026049777679) (lf 6346391609265000529936) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 112162400469046) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823917) (lf 9445561702846107680776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175854089) (lf 954842291477438480) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772698647) (lf 7822131141761518780444) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 698140414741495816) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 738668407435853838) (lf 2007157) (lf 2007157))) (node (node (lf 12416376969) (lf 1135014319085289502) (lf 12416376969) (lf 12416376969)) (node (lf 1548461) (lf 9372080982320913285148) (lf 1548461) (lf 1548461)) (node (lf 15101305037) (lf 11007123492) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 8560262110191096102934) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 972886377069330480) (lf 4630585349)) (node (lf 3288637449) (lf 1080980466318344259) (lf 3288637449) (lf 3288637449)) (node (lf 48933166948361) (lf 139649520484396) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 1130533264412213352) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049483) (lf 3309933) (lf 135255903092846) (lf 95118293049483)) (node (lf 3288719405) (lf 9297933711458680799248) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 123158724870216) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324271) (lf 8707908112678497615880) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 774704902311346204) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 6715398554930970476572) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549287205854937160) (lf 1062934733338279944) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1135041811574325428) (lf 8560172033800502018062) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1302683) (lf 11543273516) (lf 1302683) (lf 1302683)) (node (lf 1564855) (lf 8855247890182446678046) (lf 1564855) (lf 1564855)) (node (lf 8523603999) (lf 882796796832153638) (lf 8523603999) (lf 8523603999)) (node (lf 17249067233) (lf 1071946878650023972) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 1099008059235991600) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 15033983072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972888033719779464) (lf 9371900848231422787630) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1908841) (lf 639585917098639368) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980775231620) (lf 3162487) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 100065222246416) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 9372026965513663807564) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114718383) (lf 91268860657676) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295474325) (lf 10469531676) (lf 14295474325) (lf 14295474325)) (node (lf 499739) (lf 7822239228152575868956) (lf 499739) (lf 499739)) (node (lf 778323) (lf 1130533258238197772) (lf 778323) (lf 778323)) (node (lf 1144050111280365782) (lf 9002686729286012026900) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 855771350710796430) (lf 900827139937992756) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17181425848) (lf 8855392005370522796062) (lf 17181425848) (lf 17181425848)) (node (lf 141302345474265) (lf 138004279394352) (lf 141302345474265) (lf 141302345474265)) (node (lf 3547567) (lf 140748495257636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 7969885260326791331908) (lf 13355835527)) (node (lf 103915460010125) (lf 17046683715) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625468997) (lf 112162266251316) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 6789149491433807593480) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593222676) (lf 9298113855443775946768) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 131955757547606) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419363565) (lf 9076689873965052117004) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546503) (lf 918821190502998046) (lf 10671546503) (lf 10671546503)) (node (lf 2056383) (lf 8265096193911231774748) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 1044920335634071572) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672658419772) (lf 9076897043945958047764) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1466531) (lf 12215148598) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 139648580960286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 13154607172) (lf 1990885) (lf 1990885)) (node (lf 3211543) (lf 1107976775717486630) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 9445804913718660546598) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1008918473160097859) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 112161729380396) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 15838961772) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3408225) (lf 127557845188696) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 8264852992934283558928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13624729743) (lf 8855401025763917086774) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590605) (lf 8560172030501967134728) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3288473613) (lf 1080943082922860560) (lf 3288473613) (lf 3288473613)) (node (lf 93694038668630720082395158) (lf 86871887822876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 85221278351368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724904574675183108148) (lf 91268994875406) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14563844233) (lf 878297596391964716) (lf 14563844233) (lf 14563844233)) (node (lf 12685058205) (lf 8264916051025648255006) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 1130531060825522212) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 6789149506826970382372) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 15570108464) (lf 4630683653)) (node (lf 7046733833) (lf 1135023662652096579) (lf 7046733833) (lf 7046733833)) (node (lf 12101460469257547055112) (lf 7379517380278345973806) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986798663) (lf 1099008059235991579) (lf 7986798663) (lf 7986798663))) (node (node (lf 112709673787525) (lf 3244399) (lf 9076843038133824847960) (lf 112709673787525)) (node (lf 7583703087) (lf 7822203192758487072784) (lf 7583703087) (lf 7583703087)) (node (lf 14430134419) (lf 138551887888456) (lf 14430134419) (lf 14430134419)) (node (lf 13503584177088541573166) (lf 78074720927756) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 14161207443) (lf 810733699330375708) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8855220867485170778140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 698136016963354636) (lf 14564384981) (lf 14564384981)) (node (lf 13798732086116386390070) (lf 8560181040999756775438) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1946329101) (lf 1144008871808360492) (lf 1946329101) (lf 1946329101)) (node (lf 12819292335) (lf 8264961087021922041886) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 1044926383417786406) (lf 15101321375) (lf 15101321375)) (node (lf 17248952545) (lf 101166076067876) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 7305793459875714990136) (lf 4764803079)) (node (lf 59926672416805) (lf 1144037463741677664) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296242312) (lf 123156980039726) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789388489) (lf 9002650693891923230728) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603750411) (lf 3309943) (lf 25840603750411) (lf 25840603750411)) (node (lf 8929043885775664726162) (lf 8855337954478412857360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007239381) (lf 117661971955796) (lf 134705007239381) (lf 134705007239381)) (node (lf 70926084202605) (lf 1062926485121531916) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 99516339626117) (lf 1135014318951071772) (lf 99516339626117) (lf 99516339626117)) (node (lf 516123) (lf 9371765730346996776988) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 828747553117241358) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050110474928310) (lf 9002758786880050085908) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 2080612369) (lf 1008905279020490804) (lf 2080612369) (lf 2080612369)) (node (lf 614467) (lf 8855401012569777553438) (lf 614467) (lf 614467)) (node (lf 140752589668572) (lf 135248185573424) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326217) (lf 9003056033251550101540) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 129755526299716) (lf 7305658333200028598407)) (node (lf 846771849111306380) (lf 5829873768000938803216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124496039062568972) (lf 117659824472116) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722466349) (lf 8707610875103090622472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480971) (lf 3473791) (lf 10671480971) (lf 10671480971)) (node (lf 103916265447573) (lf 8855446040869469945872) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 9372081014206750490710) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507124990184) (lf 130851279847436) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14429642887) (lf 963857187447791646) (lf 14429642887) (lf 14429642887)) (node (lf 1400987) (lf 9371900838335818137628) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 85222217875478) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 9076545764274534137878) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044026257412) (lf 1144014369366499382) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907571875973) (lf 7895990184446622285868) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 1044942876092203076) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 9076626837863919976486) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548871) (lf 3359007) (lf 118758396592166) (lf 548871)) (node (lf 1026919682161262724) (lf 963880284506996808) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 8264952087519248678956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1107993270875504708) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 3211609) (lf 9003056050843736145988) (lf 110510650499207)) (node (lf 1062952877763625100) (lf 7526974222785304559632) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 139650057355316) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 972852292208689160) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11745353871) (lf 878288798419763216) (lf 11745353871) (lf 11745353871)) (node (lf 6936804533563976614036) (lf 9298239956233342550032) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511405016791359471638) (lf 9372081019704308629600) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577896691) (lf 9076770938758344933388) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 1080950779504255006) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 9371909845535072895004) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 747687708499165220) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 1153003976569258006) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3309873) (lf 1062950674377408560) (lf 1597579)) (node (lf 3825606695) (lf 13691805772) (lf 3825606695) (lf 3825606695)) (node (lf 48933166964805) (lf 117659287601196) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 16375832692) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 3195235) (lf 134155988795496) (lf 42333143965709)) (node (lf 131404458746023) (lf 6715389541134645952528) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783528134) (lf 131953610063926) (lf 130856783528134) (lf 130856783528134)) (node (lf 9298240007368016167084) (lf 127552476479496) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 79724123619464) (lf 1134986279256612880) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957911) (lf 7822194192156302082076) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1130511267736879112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461525) (lf 1044913185855242254) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118759605059732) (lf 918841537910636588) (lf 118759605059732) (lf 118759605059732)) (node (lf 1564735) (lf 8264925058224903012382) (lf 1564735) (lf 1564735)) (node (lf 9298167940976408625308) (lf 1107975678689460260) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023841377) (lf 9002758795676143108132) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 17180917808) (lf 13221568645)) (node (lf 1400875) (lf 14362001475) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 8265042160611307880494) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257831) (lf 6124949611188743929864) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 3375473) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703057) (lf 7822230214356251344912) (lf 7583703057) (lf 7583703057)) (node (lf 48933972254741) (lf 9371900864724097204300) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114734831) (lf 9076473701182937939980) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182981046450943836164) (lf 954870333855924252) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3825655861) (lf 7896017197248293535772) (lf 3825655861) (lf 3825655861)) (node (lf 15101272277) (lf 137998104920076) (lf 15101272277) (lf 15101272277)) (node (lf 140204310421719) (lf 135249460641806) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 990878240020267148) (lf 954870335063883822) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325151) (lf 7822338308443889827870) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 1130538757541249062) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 108862657576996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3408201) (lf 127555697705016) (lf 4765048839)) (node (lf 90673421184014633310388236) (lf 1135039060579942512) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15772262603) (lf 139649654702126) (lf 15772262603) (lf 15772262603)) (node (lf 131957033582792) (lf 90169080578056) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9961448981879765196806) (lf 3375485) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 64325255864357) (lf 8855355968876922372112) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 138552693194836) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722695729) (lf 7305793435686459179020) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10256632915856606773254) (lf 783715955963707422) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548467) (lf 7822338307344378200092) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 747682760227078164) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 8560172037099036901396) (lf 2089211) (lf 2089211))) (node (node (lf 303139) (lf 1135006073083625524) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 123155906297886) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 16845832248) (lf 942181) (lf 942181)) (node (lf 3244303) (lf 9445831934216913190948) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 140748629475366) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 13422362691) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664485213765386246) (lf 8264961094718503436332) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876069) (lf 972886381565771846) (lf 1876069) (lf 1876069))) (node (node (lf 13490069641) (lf 3359067) (lf 129755660517446) (lf 13490069641)) (node (lf 61026184060967) (lf 85771570872336) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 9298059833138968330294) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307900154029) (lf 1152996279987863560) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973581) (lf 900799095143424016) (lf 1140973581) (lf 1140973581)) (node (lf 9002857884217955877012) (lf 9372080975723843518480) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 139654889193596) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880243) (lf 9445840928222028414988) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659209) (lf 13087522846) (lf 10134659209) (lf 10134659209)) (node (lf 8389107757) (lf 9298239962830412316700) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 137999715532836) (lf 6241755165) (lf 6241755165)) (node (lf 69826975227967) (lf 118757322850326) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1089541) (lf 3473717) (lf 1098986069003108400) (lf 1089541)) (node (lf 7046897703) (lf 1144026468625399884) (lf 7046897703) (lf 7046897703)) (node (lf 48933166964745) (lf 131952938975276) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 17181139072) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720907) (lf 3309929) (lf 134156257230956) (lf 86321394720907)) (node (lf 1071952929991475342) (lf 8264916043329066860560) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130856783495310) (lf 116561655005256) (lf 130856783495310) (lf 130856783495310)) (node (lf 9298240007367613317292) (lf 140746616209416) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1204243) (lf 711654507528044572) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 94568469331996) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 972862740790706184) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513980596) (lf 7305793436785970806798) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 253979) (lf 1008900880973979692) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 7822230222052832739358) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 91267719888934) (lf 6510338079) (lf 6510338079)) (node (lf 17249067261) (lf 972867685371478052) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 1062977062656868400) (lf 11074183301)) (node (lf 15772000427) (lf 1080987068958376032) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 112161863598126) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 8559919828922833928200) (lf 16577781959) (lf 16577781959))) (node (node (lf 7526974222789667537028) (lf 3195253) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691405331) (lf 7822239221555506102288) (lf 3691405331) (lf 3691405331)) (node (lf 102762089264516544363790356) (lf 9298167931624653324364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040943791) (lf 9002749775282748817420) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670547) (lf 1080949679992627228) (lf 117108525670547) (lf 117108525670547)) (node (lf 516157) (lf 9297969746852769595420) (lf 516157) (lf 516157)) (node (lf 778333) (lf 16845471756) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 9003056021156922195982) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302559) (lf 11677491246) (lf 1302559) (lf 1302559)) (node (lf 140750240579768) (lf 112160789856286) (lf 140750240579768) (lf 140750240579768)) (node (lf 8657838169) (lf 1269808) (lf 8657838169) (lf 8657838169)) (node (lf 3449251) (lf 130852890460196) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 3457357) (lf 135252279214136) (lf 13355786375)) (node (lf 95119232770189) (lf 16912449603) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 100067638165556) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 9002749773083725561864) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 3473789) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593337380) (lf 8265096187314162008080) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 123159664394326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577380161132323209264) (lf 108861046964236) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10671546515) (lf 819741998096760862) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 112160655638556) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 9932333076) (lf 1826971) (lf 1826971)) (node (lf 70926889558125) (lf 134150351650836) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1351843) (lf 900827140072210486) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 9298239963929923944478) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 891820486613844036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 1044926379994775590) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 8707908129171172032550) (lf 1335429)) (node (lf 1035927981531652258) (lf 1144024269602144328) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430052551) (lf 7896125292435443646508) (lf 14430052551) (lf 14430052551)) (node (lf 7315693637) (lf 16846094424) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3490139) (lf 8560262136579375169606) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 6420178585559972954128) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 8265096208204882935862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 7305793433487435923464) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3288473615) (lf 954870333050617872) (lf 3288473615) (lf 3288473615)) (node (lf 65424767508519) (lf 7895918118056491204636) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 738675560167014408) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329415253) (lf 90169483231246) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14563860617) (lf 1144003926154002462) (lf 14563860617) (lf 14563860617)) (node (lf 1548445) (lf 7527046288075924013086) (lf 1548445) (lf 1548445)) (node (lf 16980386013) (lf 16845668388) (lf 16980386013) (lf 16980386013)) (node (lf 141304358953199) (lf 9003056025554968707094) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1107994367903711280) (lf 1409392645)) (node (lf 7046832165) (lf 14228414548) (lf 7046832165) (lf 7046832165)) (node (lf 57729259970569) (lf 9372080991117006307372) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1071984265065775208) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093899) (lf 3342701) (lf 135256305746036) (lf 112710479093899)) (node (lf 26941189365777) (lf 9371720687753653223440) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309199059) (lf 9298167929425630068808) (lf 16309199059) (lf 16309199059)) (node (lf 69826438291503) (lf 9003056017858387312648) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013707411) (lf 878296495806578716) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 7527055294175667142684) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549291054346977352) (lf 1071941932593037320) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2023543) (lf 8707745986390446866446) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 13087637548) (lf 1269907) (lf 1269907)) (node (lf 1564847) (lf 98966650126366) (lf 1564847) (lf 1564847)) (node (lf 15101321431) (lf 1130511269750145062) (lf 15101321431) (lf 15101321431)) (node (lf 141304224686305) (lf 1098968476816900132) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1153051255569743920) (lf 1105927)) (node (lf 1417261) (lf 1135030259721961539) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 8265105211006091182126) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584161865) (lf 7305550239107557474312) (lf 7584161865) (lf 7584161865))) (node (node (lf 7527046286980976582788) (lf 3211639) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308936883) (lf 9297978747454954586128) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771155) (lf 138552156323916) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372026984762366017710) (lf 828739301008605196) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12147925125) (lf 13087506460) (lf 12147925125) (lf 12147925125)) (node (lf 1007677) (lf 8264961085922410414108) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 1071941932861472780) (lf 778315) (lf 778315)) (node (lf 1144050111280365750) (lf 738671705970737172) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 999886538786652302) (lf 918833285130903604) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17181409464) (lf 116558836432926) (lf 17181409464) (lf 17181409464)) (node (lf 1153045214564942040) (lf 129752774836272) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178761) (lf 8560262117887677497380) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 8560181070686570725444) (lf 11208417415)) (node (lf 130304812884133) (lf 17047249022) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 9298077846437966217268) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 91268592222216) (lf 1941613) (lf 1941613))) (node (node (lf 10671497359) (lf 3383707) (lf 10671497359) (lf 10671497359)) (node (lf 101716973740181) (lf 9371900831738748370960) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 9372026971011221946454) (lf 1761367) (lf 1761367)) (node (lf 141303419363561) (lf 118756651761676) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282224791) (lf 918841536971112478) (lf 12282224791) (lf 12282224791)) (node (lf 1466539) (lf 8855392004271011168284) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1071941933398343700) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658288700) (lf 738672805482364950) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351717) (lf 12214362166) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 9372080983420424912926) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 13154345028) (lf 1876163) (lf 1876163)) (node (lf 3277079) (lf 1153012772662280230) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 9076897053841562697766) (lf 1335431)) (node (lf 3288653861) (lf 1080976071694614604) (lf 3288653861) (lf 3288653861)) (node (lf 15503909063) (lf 9371864818334892130348) (lf 15503909063) (lf 15503909063)) (node (lf 16443580645) (lf 16846258284) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3473761) (lf 129756868477016) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 8855148803294062952464) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040681615) (lf 8855446061760190873654) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590573) (lf 108860778528776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3288473609) (lf 9663963152) (lf 3288473609) (lf 3288473609)) (node (lf 93696104730989123407855654) (lf 9297870667660967264284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 137997836484616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936101521842143284) (lf 7969741115451901263886) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14564139157) (lf 819749701120606252) (lf 14564139157) (lf 14564139157)) (node (lf 16980091061) (lf 8855211861385427648542) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 1062939682415673380) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099197104318) (lf 91270471270436) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 15838576688) (lf 4630814725)) (node (lf 3825606665) (lf 1135023667417153620) (lf 3825606665) (lf 3825606665)) (node (lf 12101532535098123517960) (lf 7822239238048180518958) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 6912794663) (lf 1130537662727225452) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293082253) (lf 3260783) (lf 9445831971600308535400) (lf 95118293082253)) (node (lf 62125695688721) (lf 8264925050528321617936) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309182611) (lf 139651399532616) (lf 16309182611) (lf 16309182611)) (node (lf 16175194347) (lf 7305586270103599759372) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161436819) (lf 900805692213452828) (lf 14161436819) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 95667980976156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 738675560435449868) (lf 123709622509769) (lf 123709622509769)) (node (lf 13798732086116386258998) (lf 118756785979406) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 85837127663780156267462668) (lf 1144021519279570988) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 100066161770526) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 1130531060959739942) (lf 1827031) (lf 1827031)) (node (lf 1157564759124345056) (lf 8560118002699601379364) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1543626759) (lf 3260743) (lf 107764488110136) (lf 1543626759)) (node (lf 59926672416781) (lf 16107044899) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 9298167915131978907694) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 9076437670186895654920) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 25840603750407) (lf 3342711) (lf 25840603750407) (lf 25840603750407)) (node (lf 1482805) (lf 109960827043856) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 123159530176596) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946225) (lf 1098955282677366796) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525670533) (lf 1144003926019784732) (lf 117108525670533) (lf 117108525670533)) (node (lf 417835) (lf 8265042150715703230492) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 882783600545136654) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 1044916484390125588) (lf 2056315) (lf 2056315))) (node (node (lf 6509813789) (lf 1080962877555081268) (lf 6509813789) (lf 6509813789)) (node (lf 680003) (lf 117658348077086) (lf 680003) (lf 680003)) (node (lf 140752589668568) (lf 138005219033136) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195149) (lf 9445777891021384646692) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3408215) (lf 134153572876356) (lf 1122313)) (node (lf 1062952877763674276) (lf 6346382602065745772560) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285601153036) (lf 123157382692916) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792233005) (lf 9002758780282980319240) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222795) (lf 3506559) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 123154966773776) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 131956428636256) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753663541484) (lf 134149814779916) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14429905047) (lf 963877533244899358) (lf 14429905047) (lf 14429905047)) (node (lf 2056363) (lf 8265105201110486532124) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 882790749182656534) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653501) (lf 828744798566744086) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517413499013) (lf 918844280247222339) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 8264925065921484406828) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 1130531062973005892) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 9445561719338782097446) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155659) (lf 3408159) (lf 127554489745446) (lf 155659)) (node (lf 8412526040113556504708) (lf 1080973874818842696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 8855247897879028072492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1153029265336860699) (lf 1990851) (lf 1990851))) (node (node (lf 13490004103) (lf 3277145) (lf 9003074065242245660740) (lf 13490004103)) (node (lf 1433647) (lf 7822122127965194256400) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 7822320307239519846454) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 1044909887320358920) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6420178585566483398790) (lf 878296495001272336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759972) (lf 9372026932528314974224) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 138554572243056) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662547) (lf 9076842996352382992396) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 1080971123556745246) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 123155772080156) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 747687706351681572) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 107762206408726) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3375413) (lf 1107986671322202160) (lf 1335443)) (node (lf 3288653833) (lf 1135019264605519939) (lf 3288653833) (lf 3288653833)) (node (lf 57729259987013) (lf 8855446056262632734764) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 16846323828) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 3309923) (lf 135255500439656) (lf 42334217707533)) (node (lf 131403384938639) (lf 7527046280379342618640) (lf 131403384938639) (lf 131403384938639)) (node (lf 122059348295822) (lf 138550679928886) (lf 122059348295822) (lf 122059348295822)) (node (lf 8855504637150434525356) (lf 129751499767816) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731948684) (lf 1135014318145765392) (lf 9731948684) (lf 9731948684)) (node (lf 135802102669491) (lf 7895981168451274506268) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 1130512367248523272) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 1071934784022118414) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118759605059720) (lf 954857684640227372) (lf 118759605059720) (lf 118759605059720)) (node (lf 4228309039) (lf 95668115193886) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1130538757407031332) (lf 1826911) (lf 1826911)) (node (lf 70927023743073) (lf 9445480653445977653284) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 1071975465952673840) (lf 10000375941)) (node (lf 3154485291) (lf 14362894422) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 109962840309806) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 7305541231908302716936) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3408241) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124826914795126800) (lf 98965710602256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 64327403610133) (lf 117661435084876) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735727) (lf 738667307924226060) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10537312403) (lf 963856087936163868) (lf 10537312403) (lf 10537312403)) (node (lf 12416639157) (lf 8264952078723155656732) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 828747552983023628) (lf 14564368585) (lf 14564368585)) (node (lf 140204310421687) (lf 140747018862606) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 990895282651873428) (lf 1008901984982138926) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17248542905) (lf 7896125284738862252062) (lf 17248542905) (lf 17248542905)) (node (lf 17114587295) (lf 101165472088112) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 118758262374436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 129754720993336) (lf 9597689991)) (node (lf 90673421238059478307651596) (lf 1144046255204073539) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 9372080992216517935150) (lf 13758980235) (lf 13758980235)) (node (lf 131957033566408) (lf 7969732104954111623176) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 87420906365067) (lf 3391869) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864341) (lf 112159850332176) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 139652204838996) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084153393) (lf 107761535320076) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10256777031044682629126) (lf 878297595452440606) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548459) (lf 7896125283639350624284) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 828747553519894548) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 9002893894868871446548) (lf 2056435) (lf 2056435))) (node (node (lf 319523) (lf 1135006070465912884) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 9298167906335885885470) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 1044936279022436408) (lf 942183) (lf 942183)) (node (lf 3326223) (lf 828753594659766310) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 8560262118987189125158) (lf 1106053)) (node (lf 100617059360903) (lf 13423370312) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736542807803314182) (lf 100067101294636) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437))) (node (node (lf 900799099506311300) (lf 3391835) (lf 134153707094086) (lf 900799099506311300)) (node (lf 61026184060943) (lf 9297861653864642740240) (lf 61026184060943) (lf 61026184060943)) (node (lf 990904631520952460) (lf 7822338321638029361206) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091621) (lf 8560117987306438590472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175854093) (lf 900827137522073616) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424645268) (lf 6346391615862070296604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 2056219) (lf 122610110881991) (lf 122610110881991)) (node (lf 16309182643) (lf 82472901722126) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416376981) (lf 1134996726899245086) (lf 12416376981) (lf 12416376981)) (node (lf 8389107741) (lf 138548935098396) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 828752501791981604) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 127553416003606) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 872488965) (lf 3506485) (lf 1153029265336860720) (lf 872488965)) (node (lf 7046750217) (lf 963886881576763476) (lf 7046750217) (lf 7046750217)) (node (lf 57729259986953) (lf 9372026947921477763116) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 17181925504) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3178861) (lf 135255768875116) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 8855211853688846254096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071978770662473870) (lf 117661166649416) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1957999) (lf 8560262102494514708488) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 878288799225069596) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 9297933718055750565916) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287332425) (lf 1044920334828765192) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513849524) (lf 107761669537806) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 221203) (lf 1080971124496269356) (lf 221203) (lf 221203)) (node (lf 8523341871) (lf 7896017198347805163550) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 137999849750566) (lf 8523604055) (lf 8523604055)) (node (lf 141304358904033) (lf 1044925280483147812) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 1099005860212703280) (lf 13221666949)) (node (lf 11745452171) (lf 15033720928) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 116559910174766) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 9076428662987640897544) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 3277173) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7717969971) (lf 8264961079325340647440) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632852) (lf 9371954907919625748556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718439) (lf 9076536751577721241612) (lf 17114718439) (lf 17114718439))) (node (node (lf 10537312389) (lf 1080971123422527516) (lf 10537312389) (lf 10537312389)) (node (lf 499763) (lf 9371756723147742019612) (lf 499763) (lf 499763)) (node (lf 761931) (lf 1044920335097200652) (lf 761931) (lf 761931)) (node (lf 140204310192311) (lf 9003074035555431710734) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 2080563215) (lf 13087653934) (lf 2080563215) (lf 2080563215)) (node (lf 140750240579768) (lf 9298077834343338311710) (lf 140750240579768) (lf 140750240579768)) (node (lf 12987084341976450695256) (lf 2056240) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3482023) (lf 134151425392676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3490125) (lf 8707908139066776682552) (lf 10134610055)) (node (lf 130303739125925) (lf 16913031292) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 109963242962996) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 9445471630853560107016) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387271) (lf 3506557) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 8855391997673941401616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 9298167937122211463254) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577380161132188991536) (lf 7969885229540465754124) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 12282159251) (lf 900806791725080606) (lf 12282159251) (lf 12282159251)) (node (lf 1564843) (lf 9298077833243826683932) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 10403086356) (lf 1728715) (lf 1728715)) (node (lf 68727329366077) (lf 8560262109091584475156) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368227) (lf 918834384642531382) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 9372026940224896368670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 1130512371275055172) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 1071947978161651750) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 9003056034351061729318) (lf 1597573)) (node (lf 1035923583015338118) (lf 954875276826345539) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512007) (lf 8265060173910305767468) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 15570526312) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3318163) (lf 9003056051943247773766) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 6715326490739862650896) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097415308) (lf 116560447045686) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091565) (lf 107761266884616) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1140957193) (lf 963877532305375248) (lf 1140957193) (lf 1140957193)) (node (lf 65424767508503) (lf 8264852999531353325596) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 747682759421771784) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329169461) (lf 9076536752677232869390) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14564139159) (lf 1144001175226966046) (lf 14564139159) (lf 14564139159)) (node (lf 2072765) (lf 7822194193255813709854) (lf 2072765) (lf 2072765)) (node (lf 15101304989) (lf 972867689868099620) (lf 15101304989) (lf 15101304989)) (node (lf 141304358887647) (lf 9076843001849941131286) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 1153030364848504880) (lf 2483134469)) (node (lf 3825508361) (lf 14227767363) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745161) (lf 8264952088618760306734) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986864231) (lf 1130537662458789992) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720901) (lf 3162479) (lf 140753998184566) (lf 86321394720901)) (node (lf 62125695688749) (lf 6715398548333900709904) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916691) (lf 9371954905720602493000) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332567834670) (lf 9003074032256896827400) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161191059) (lf 783715955829489692) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 7822203199355556839452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 1107970729612066824) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975031351) (lf 108861181181966) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269899) (lf 1135001672419401772) (lf 1269899) (lf 1269899)) (node (lf 1564831) (lf 9297969747952281223198) (lf 1564831) (lf 1564831)) (node (lf 1843423) (lf 11141341222) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 1107975676205858852) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1153052355081388080) (lf 1543577607)) (node (lf 59926403964941) (lf 1135030264486920288) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 117659421818926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040712) (lf 78074452492296) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171471) (lf 3228023) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 9371765723749927010320) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 139651667968076) (lf 119311307530389) (lf 119311307530389)) (node (lf 1974385) (lf 9395634188) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 1134996726765027356) (lf 14295408773) (lf 14295408773)) (node (lf 516147) (lf 100066027552796) (lf 516147) (lf 516147)) (node (lf 680011) (lf 1107962482066153484) (lf 680011) (lf 680011)) (node (lf 1144050111280234678) (lf 90169885884436) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 999903581552459926) (lf 963869287243235380) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 9298113863140357341214) (lf 565315) (lf 565315)) (node (lf 123709958095064) (lf 138004547862576) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211529) (lf 9445705833427346587684) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3473749) (lf 118760409858116) (lf 13355901063)) (node (lf 130303739076749) (lf 1144052852273938499) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153092) (lf 116560312827956) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930637) (lf 7969741112153366380552) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745239183) (lf 3408255) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573477) (lf 117657408552976) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254343) (lf 138552827412566) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419347177) (lf 127552744914956) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429708439) (lf 954849988058832926) (lf 14429708439) (lf 14429708439)) (node (lf 1466523) (lf 116558702215196) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 1107970730417373204) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672121417788) (lf 90170020102166) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3557138469) (lf 13087719478) (lf 3557138469) (lf 3557138469)) (node (lf 112713432342661) (lf 7527055302971760164908) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 16845930564) (lf 1876131) (lf 1876131)) (node (lf 3326231) (lf 8560118003799113007142) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 891813885987192880) (lf 1597575)) (node (lf 3825524773) (lf 1080976073842098252) (lf 3825524773) (lf 3825524773)) (node (lf 14430036103) (lf 116559775957036) (lf 14430036103) (lf 14430036103)) (node (lf 15638241477) (lf 15973179502) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 140751984918616) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 86871082516496) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966907023) (lf 123157516910646) (lf 14966907023) (lf 14966907023)) (node (lf 130307497500845) (lf 7969885227341442498568) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035244958226898321416) (lf 10939924496) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93696104730989123407855638) (lf 9371657643955939688476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 828747552714588168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576213) (lf 8560036925811680657422) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14564139145) (lf 819749694678155308) (lf 14564139145) (lf 14564139145)) (node (lf 12684992669) (lf 94568603549726) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 1130533259848810532) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 7969741127546529169444) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 15972810800) (lf 9463472261)) (node (lf 7046897713) (lf 1144030862041055299) (lf 7046897713) (lf 7046897713)) (node (lf 128106595147973) (lf 8264961095818015064110) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 5239505895649074839560) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479126669) (lf 3285391) (lf 9445831973799331790956) (lf 112710479126669)) (node (lf 3288702993) (lf 8855220860888101011472) (lf 3288702993) (lf 3288702993)) (node (lf 8929188018558074372242) (lf 9372081006510169096264) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192090799) (lf 82472767504396) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 900827138327379996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 9297942725255005323292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 1130493675819008012) (lf 15101272279) (lf 15101272279)) (node (lf 13798700558169410289718) (lf 127552879132686) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 103914386137229) (lf 819750800632234030) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325175) (lf 9297978755151535980574) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 1062940781927301158) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 8707691955289546227748) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 108863999754296) (lf 4764852231)) (node (lf 59926403915789) (lf 16107462768) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 9371954891426951331886) (lf 7181279307) (lf 7181279307)) (node (lf 131957033582820) (lf 6125057697579801018376) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 81604190059559036492267526) (lf 3449251) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 29140480991253) (lf 9298059812248247402512) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771141) (lf 9298167936022699835476) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926084202601) (lf 1107962482066325516) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7822230220957683957892) (lf 1144000075715338268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417819) (lf 8855337961075482624028) (lf 417819) (lf 417819)) (node (lf 1810643) (lf 16845488142) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 1098959680723877908) (lf 1024123) (lf 1024123))) (node (node (lf 6509813777) (lf 12080930868) (lf 6509813777) (lf 6509813777)) (node (lf 1614019) (lf 9298122870339612098590) (lf 1614019) (lf 1614019)) (node (lf 140752589652184) (lf 882806692436803640) (lf 140752589652184) (lf 140752589652184)) (node (lf 3244301) (lf 9003074047650059616292) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899086345) (lf 3424599) (lf 135253084520516) (lf 4899086345)) (node (lf 1062944631225090188) (lf 6420169578360718196752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 131953475846196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016824881924623630630956) (lf 9445480638052814864392) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 96217938911367) (lf 3539327) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 9298167898639304491024) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 9298240000213807661152) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753663541480) (lf 135249326424076) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 100615985488019) (lf 1008895937332641822) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 8855401011470265925660) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 10403102742) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131196) (lf 891795194289455126) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 810742502000967812) (lf 918844288233209928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 95669054717996) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 1130533261996294212) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 7305793449980110340134) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p34650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc47ab8fc309c20f7c30f92258892101a911c3d90c7613dc2085221878a171c0eb521f8eae1d643238480a43b067c0cc8fc71eae13e40978166915b217c4568656a43715a42465219a376144630086d48a1b14442868578915b225c4565217823a3eaa90ac6010e55463e1eb861709860fc2291c3e10882463a290c5210ace148a909c53b242312cc28f409f8b7a01140f7819f0a3e023c2b784bb096603dc0158403049e02c404f520f81ee3c52070c00701c1483626283f0a3ef48248fb8168a41718a426f844a91470f7c451416787b210440b391f7a3ee2172904c63b09fa104219fc64d00da108219ec33d06da0cfa903c03f0242474a902c05d039e059a901c4b309dd480630e8662a3ff1cac16a86aca3fb0ee486951fb91b21f928fcc515084147de45f87f4861f0c3c1b2830aa3eb16f420a851aa3e716442da85d6a23f01e488f51f18b6e176a897c3c3225d1cee31986110e06195c45488e111a61cea8f7c1ed009207fa399c463094d1cbe38b8b768a8716442a185d68d5b1ccc2f9872e8d531ab42f886a8a3db1d7c2c580a70a9e19f413391eb91da20664658818a3d3091c14d51e78c5a081a8f2c13f0055136626c8578a3c719ac36a51e1812a032a8efc7050e59477638286290e59476e07d802aa3b30eec19b51cf8bde17c436a50ed85361d848764815a39e20528d9d1b31d76046c79051d7812a041a8eac5bd0af1474e04a80ce8eb71c1439847578eae17ec3ad51d1a07a40fc36c903aa3130d848c488e4a39f23a447b50ff836643fc2bc51cd83de086e327821aa397164c8ba51c9876a44d28e2c55d2389471e2db85d7238b158425245df87be16442c984088bbb177c2ae85dca387165c8ba51c191fe211e1b0884b108d46fe18f91bd91f220de46f8836a377191c3ca8754a3730f040ec41c9836207228dbc3b50da946d62dd85d6a36704540868ed6a363025406651af836e06c406651ad90b2233647188cca35707c4125802aa3530ed41e551a781e204a28d2c01d0c15103e1ec840e919f22fc467481183de192c30547c790221f1c42f8412a34704ec28684bea34316dc253519f8c9601ac10b519d80ce45ca8cdc8e30fad208e46c8822a333046c77e519784920aa28cac4cb232723ac43ac8df10e9437e3af90dea3231b4c08384a688970f7c225918f808a101a8c6c60b0ece1c2c2bc518b8c7e197a8c4c8f510791dc62c08770a30f0f5c1f7518591c2215a8c1c5650aee123a8c0c117023a3b5a8bfc06722fb01b425347718ebe1dc28bdc07122ed1dce3af83890ee545e631f865ca2ef01e425347078ece1c1a8bac5b70bad1c1e3838578a2e7092404d810681ab171c1e2879c81a3034400880d4a1df0ef4877516d8b320fd424747258e4a1c7c305454f871a19f43bb41d78366075a240c5b922d911ee23d854f090145c62be852f0b9d45be2c5867721bd45b63b287b322d70ee43ce516999fa459e3d18d028f07167c3c151658ec61e043c187050c46182a1eac1ed008618ac17f820487a70f541b183d2a2c7013c20147c3801a1f0c3e05161a1ae22628afc3c30f3d457630f8400a2b707bc1948218a2b3191410c515781360a7c08351558b32124a8a9d0cd16da029c596479f8eca1e7a8a8c3df03da0144015514f8c4a121c204514d8b3215e245bc8e1116d23463e388d0a29718b40288404901f225c42a47c98f92203a8a4c1b7013d451e05280a71655221e45f8886a28b0b9c63b51438b264506231848ea27f1d9410d864b0c9e1e7a89ec64f043144ee0f7821aa19f165c867415d873e071a0a6c15d029a00aa89cc14b02ae00aa89bc6010e5944d612482ae838f16740e351338b3213aa898c6d3095507662e281b3020a076288dc1b1223544be3b285c30da61e72896c1ef0ca2086a895c39507a11f7e42888d90fbd44a61cb83d0a24f16740a984f2a23306c488c512590a622fc3f748318b26123a3e9c7d31061448e3b18782a243238c427511f8ca2086243dc8f510f544763fd889a910323a440a487f914222023e6c7cd10fd444e0d89112a237168488cc3950391445e2cf8494a22b0e4c88050d18b424342889c5a322251e663b28798a2270e8c0e4511183ee3eba887c66b0d49443646286eaa21720ac46f88ea91e7092415546678bde1d52332c6650bde199a473c7d111dd232632387548f97239c33c87cb118e1bba462c8f311ea23123e7c7cf119143de1c590f6a213435c472510787260f2a869c34b21a5441606281c8a20707c40f98380a203092414050f38ebe43ca3fdc8e90ff543fe09d81d6905323a441450fd87c60f942bc50fb8962140a86ed0dd0ddd43e633c8266a1ef163c33c8776a1eb0e6c0a890c6a1e7163c3ba50f182b206a2877c1b302ea075a451c629080d1efe3df88a30bd943b68748790a1d705e40d350e991f620864658820a1cf0a6c462881d91ea2072872c1330055438e0d981d8a1c312cc27650df8dd61ddc86ec8c721b723a4473480591ea201286cc8fd1017228440550d791ea23ca86ac3650671434e1c883caa1a306c406490cf873e07223e8c7d1100143368668c1b014a2ac2866c0a301522b9a865c6010be20e8c2d190c7038e1e140a88730838f06c40a981c6a19318042fc81b303ae05dc0ba8758a18f06c40e350c588ca1232861c67306f615e2860c4690949) (ReplayFast.packedGroup 6 0xeec4448521065e3eac0848d951b26046c08a8ec91e2a0a7c1c081bf220e4782444c64503de086410b83bb1f560afc8838c2489e70c4418984f2910b3d5c7dd88851f9d0c2e084808f007e3b2408d8faa806b00247328fc9061600d23f7c1ef223d0c2e32183e1088e108418588d11f8e24343318fc30c3a3f3c2618cad031a480a185c64307c2111c21084f51eee0c2c900890d0cc618347e183d71f9e067c0cc8fc71eae13bc261812f00762b641f8884d10a6238445f87f10fde481406f8f1502423b22185c7490c86111c0f7821715ba03dc1858126910b0c3c91e4859805a01148c78fc289e73e740f7915889df13bc2af84f28fdb131401d8533110a22244718897109e236c1f885e50e7d1f961c9827a87df04bc26281690a661fdc424888a806b3f240048e6507de3f1401a844f089a3f0c0c985319f8e00247328fc51eee1f9431e814589f20f64031841110ae2384441885911c61fb40cc921d1eae04bc01d84c5028a077429847e59f8a3f1c7bb84f900c63f240048e6507b23e740f7864504320664188832b1eae3f4409791f681bf00e409784c503760512003c05f07b213e40e7841102ce216c00388d90fca037a01acd93006a023c0228041007e067c7e18f571d923f1c26281bb15b248fc5414035806a138e0c98f76806b138c7ce863d00ca3f4c76483d9033e06640448fc71eae13e409780350376104442c88e30fda051426084c7098a3f3c7e1861d24870f7c2034fd382423c5435fc1cf2439138e1ec81ef0c8a456c10c92011eee0c441958fcf00c63f44381863b09fa138c90443ef9f760fbc30686bf089a3f0c30a8fcb1fa6490291bc0e323f6216a7e9c6450cbe1bdc1e946bf9f76198c322924087df3eec7e28d93246e3b2435f8f7707de113c2268fc71f863f4c0c68f57037613145468af1247f16740e24fd39f8a02341f748558c82197a412c56f0ad2146a1f7d24107de3b2235fc6bf0e933e7491f8fba8d7f3f1491b8ec903de191490b8219042e0fbc227808d1f8a3f1c27c8ec91f8600e41dd806302c20f6457b832d0a421d2415390d31f9a3f4c31c884d230a1042128c65f0c16094435f82ae87df485c7e180390c8a07bc10b828707b2199433186d70c363f2c23a83ef10aa225c4128fab04ba0b1a91bcfbb246e49067ce923f844a3eaa91bcfc503de191410c830b089e3f1c91b8f77066a3f4427b808d02fa2bda91bcfc50616113c7e3864503de085c10c83bb0622485c7e1803f07b2058403184f90e863d5c046892315ee0cb404a802b0b7a04dc28e432d82c2364c78a81d3039e2a7a185c64503de085c10c83bb007e3eec6c9808f0cc6048430e8f151f9e48dc7bb832d031a3d5c185923d85ce31ba91bc161039e074c5e1523387660cdc1b283caa42f191442fc44d0fad1d0e01d84c5025e0fc40b4884d11c21fc2004d2170011178e1ef804b0bc5138e42f87430e7d0bee18084e30e610bd617d82f5070148a623184aaa41f19a434051f98e1a0e028cdc12f02d13f4e1eb918f07e23f3c260922891a3190c1f0844323f1230e2fe85ff00550c9619283808d6f044478a45e389161012244c489090a15e22f0c4c91f9d00ce31c840e80133f24004923b0c1a17842f181ef0c8a085c10c865f0cc60a1c18886d711863f449198fbb22b63ddc02b88d11f8618540198fcb0de21bdc7e68fd30f121adc45d808111b21f62468c449087e3f1c0008fc491871914461473d8e120e022f5c5c30f3d0cce1978333070100260048fc8800318ec00040098012186c4688fd10bd6190c486865f0cc63f0c37886f7088600cc7e68fd31f563f1c3c4823d044e3eec7ce915b03de08647bb831100ae13ec040873d0fb6212446e45eb80123f142f588d38c8a48ea460c8e3114a17b23a1c89711b517ae4688fd10c76016c1ec861b0cbe1b5c37886f71f9a3f4c7d58789047a089c7dd8f9d22b607bc10c82171eee0c44143920909fa217c44b88c111b61adc2f5874291a319047d5823d044e3eec7ce832b0fcf07bc10c475b91a22152096c8e111a5002691d923700121d6c7e8890d1f863f1c32183e11f9607bc10c821724660c441dd8fbb22b60c8c7bb84fb02591d6e4868fc300663f1c8cd8f9d00b208ac7dd87e70eb5466e32188c383de230c10c490d8c8610fc3ebc61f0cc504b602b8d951b260f5c01980810fae1f5447188e1109e1fc48c783ef07e205a47e78475098213140968ec91eae011c180802b02be025c0df838091870cac45cd2331f751f9e8cd8080801348dc32183e11f96110c21086630cca480428a85130bee187c7e78f771fa23f0c381805707ae002410b923a80131b5c14386c91f9a19a431b86b91172230c4718849114a1f9c2f68009121a038c90752379f8a48cc7dd923724773e7491cc2271f55000602d83d909f20004208523780b60f640f7864522b608647bb831106563f4490484fd0003215c42e88e1117e1f543fa8081000205a291ac02101a548ce11e8faaa4630cac10c522587be4892917d2150d4548b6916828d1f991aee36b87870d8a3f34334828d0d751d6e1eb803307e2463c262875b1f9e0c047ab522d89423c541458faaa45703dc094519ba336213a3a0c1bf02bd1cf63a085e70e791d6e01983f1231e13047e7861d0eb548a630e8730a44b013c91252278c8a456a018c02d0066)) (q (ReplayFast.packedGroup 6 0x466c26084c706323f3c7e886290e0a0d2c398463b88c6124a31cc0070c723f1a203c66b2181059e2f08f5700023f1431a800700d6002c7e8863b1f8e10ac27b922310ae238444185330a6a130426384c51f9e3f0c31483df008a101c0c9808d1eee1484097816703be2bda31dc0070c73067c2f045318a623eea19ac1ef066a44f22f0cfbb000214c611f8faa89cb15bc29244e383de0cac327821489b317141f8c4630949002e0f7800a865b226c193c8e910e50c2e1eb8613241902461ec80908437139426c41e787ae0fc20ecc07503de0cd410d4007800e3eaa030c1ef00c105a607e802a812313e420840618652447a005c64f2461001e0038e6480131b4c8af4007848200060ec85e11cca138c7d58001084607642f08e65001201b47e481991eae18e41968061121a190c90084ef0cc6001c30d8fcb1f860f5c3068fcf07c2108427a86650a6202447e887030632002c62786c91f990246000842303b21784732800900da3f240cc8f57025e0cb403086430cc6186c2f983e1084213d4332809102d20c443aa86c50f621bf2048c0091f92190c000842307c21784732806d0842145c0ec81991eae04bc196806102c224347e1803b0cc6186c7e583d70bee17cc33281e71b261fcc3fa88e3117e213c3e088bd0616003435d847501221d547648327007e479231cc1d90bc2067c73245e1a4720cb2298c32d245a002228cc07711a1135e26b857889e7127c2bc44a987c201dc28c8420865b3e740ec8fc90012190c000842324023f3c03c81ef04320cac7e887030622085c14383e1084213d433286630dae1b2430d8fcd1f9618dc33486b91176236446b873e841b166427641d99f764904004800108463f2432183e100f210842de81ef041a485c7e186650cc6085c10c861d07761b247e7832d1f8e130c2798041011e063407b81d91eee3c5425581cf0ade15842748bd4865b3f2400084230012190c331861d1f9e0f842108fbb03363d5c18782e7099214ec63b420d91723992005c6370015002600480551f8a0f647e4832d1cca01a403580671eee3e7478a81e70c7a12a431f86411f9a3f4414984fd06320832254c32d1cca12a47e480011f8a217c7e18425095b067c7e344a9865a39947dd8fab001201ac1128f9c865b3f244698001065a3f12209c8e3116108363e3820c881b118c2bc432f895215a4256416b8c2e132438d40099f8a0f640008fc900120cbc7e3842d084a05ac7328fc31f3a217c032863d0c82064c0cc8fd11eee3d5c27b812f063205a43fa88bf10ba104a197c19f065d0fbe12e861508ea483a197cfab1f9239941978645044e3e72197ce6500020cb62148fc31f92108c3eb400980123f12072c61f01c90c2e30f8fc30c1a001c01d83f2853f16e42ed40098e9205ac7e3800900b6018c73281951eed05ae0008fc9085a109473292171f8500260008fc902d600247e4864503de0004211829f0cca085c10c83bb06760d941ba82af0dea0f3214fc0091f9219140f78001084622e473286630cca085c10c920107763f3c2f98f771e2a3eec6c9819b03a63d5c18781cf000e0b9c5d683d30f6214ec3a940099f920004004816b82d6187c7e18429032a39920b5cfc90c8a00040b2c4230cc503962709224806b23d441e836080133f2432281ef1f760f6400084231eee00247e8863b09fa0c5c33182172402183430d82a71f9e3f2c7e68703001719a439f88d511ba238c42488a50fee17b4005816880133eac7e4864503de3eec00084230012485c3318217043248047e1861b053e0cbc7e78fcb006a010401f8f57061e3b2413f800705ce11d412e8c011806166424b40359f92186c7e58fcf0bea3eac7dd80010846364c047812101d2066c764827f00563d5c187825d027e001c17384b7180500267dd823d1cc90006004800100da399403c923a800300247e48fc5006a00040358f9d00ce01a402a8f151eee18f435f40e187721ec41e840019f92000400440318b6e1752000c0011f3a48e473240078c3e18742f08fc2800300d402a801d00ea01c478a8e651f8a04447bb8e651e2a00c47e38645025200041888215050e001c31c8fcd054a0cb2000cf771e2a073c6c980011fa20cac10a8a970782074a018c6450062044404087db01c2212427a84fd10c23f44019832b1f9a1d643ab82150be61b1c32f4035806a01ac3a440e18fb6212443083d9081900d601a80751f3a3eec1158e64806b399401a81a700aa3eec7328f7704563e740388f150c8a007401880810faa23843f087f1039e03940388f1500aa0c44070816481cb085414380e4806b3eec01a822b1f3900d603886b680133f240048e65006a04240b58643088e0c2c900808f1f9e064c0cf8199008a00fc7bb8fc71eae3f0c764885901bf449406f430b8c86111c084808f0082198c30e888482d73f240048e65006a05ac0848193033e0fbc047844d06150fbe0048e651f9200d40b58193033e0114185c5311f8505ae7e2830b089e11340b5818d1f763f1c7e18f5707de4902279cfc71f863d5c2628fbb1f9e0c3c277914487df0f640f7864504320c4419a8fd10c7613dc3f6416b9f763f141858f7709e6113c7e384f900c611347e1808b07b20fbc7ab88891f3a18f4208885710ba238445f88830fea05ac0ef853491133ddc7e28fc709f207bc32282170432) (q (ReplayFast.packedGroup 6 0x498605e81c8a4bf09ec12686a2a4bb013c45f525b8c461cb492cc6010d45495e02681fea4ab0ec40e8878f02c21cd419d52538c420802928c5972231493e2cb81c8a49b0ecc1a483cea4971884924c0430405236622388d88383011c0af81b1038215e2872c06f21c90a8625882a0a48f04d416d50c380e2430a922c0490255185e2648616912701c44495241806a209c177523f8c021cc291ec0351026099a91dc04904054836316920ca3e701348f95239801e081291bc38124631c2416d4741808e1d028adc07522b50c0e026862b06060812916c87d09fd489e0258402a44b18b40288408a43b0ecc869521784a60e02338c67104a5483e30085f10e61483602892428a1f143c2848578a41313843ea48a3809e228a902c47d2407210c41f44f3893613ca8fbc147005547ce310918785fa0812339c619230d11962328672a3db0b4419d51e78266075a8f2c6430886198a8d1c6450cc5467e3288216a33721d42ad518f8c5608128b7c55d0a3d45ae0b8813ea2c71884101515f896647528aec59109d645662b385d6a2af010c04f514f8c5a08128a5c393079645161b78280a27f18b4101513d808607fa896c5bd245144960368447011d447e2e281d6a20b05441cd85a1218d125e3de83c70f3d12462488561092d43e632880f7042d43de57b8afd21e714a457850cf8d321bea865d14108c6157425250c3854e192c89d4893854e224a26ec4bd0e1a04fa26bc4dd09ad024603180909fa70d241e54fd1850e1f827e7c2710cde3ea27e6c26910321faa019c05f00660a3c91b4fcb85a20c127e4c64f042d3f1e2b3856f09553f1609f802a9f8722ac32b4fbb8ada15dc25344e789ce10227d5c5f90d453ea604b82529f3b0ee41e847df876e0f4201cc615012600e412e80ab0fbe461a445c3b711153dde31f861b0de2197a7abc5a1152d3c5630d865e910f164c2ea485d910e2172764c6390061399631284089b2b16442754d938b8e438a30bc61703cd300e0228bad8c3e101256cc6410cc52a5e1ca90c695070d243f348f58956118c474c0990199238e7ea8f9f04523eb2470c1ef0c961f9c01588cb85ae04fa44ac8951195237e2b485d691bb189431d48a389ce228a46dccaf02c6322a46cc06d1109235e233914891ab2ef41a28bb491a717140ea48d18c921082465cfbd1f3608a47d448bf8c4a101245ec5670ade129a45dc46b005522e64538664916302b401548a78f760f4a452c8f721b6212a450c5bb21c5227e37a8664912f1b5c3324895912a08b411f8f9880bb45d42db805c912b3ebc1128fa09127192c10b48918b2247c2447c5b70e6522362e283c521c5222e2e290e29113194421048858c8610822f1d1750b6e178a441c75f22dd21ce1c691ec90df07bc89f486d8ed2430a434c769219521661c690f887df1b741f7485787b248222a7c75f0a9d213e2d091048ef31d7c3bc41fb83ca07ea0dec1ab03790fce1eb83f283a306b40e8441187b210423c9c7610f251e3e3b0878e90971d7c87b47758ebe1dd23bbc75f0eed1e463b087909007212c401480191422002424c8a1113d2116450886e8fb721243ed400d912e0032421c8cb10d91fa646587e89057237c41547f791d21fda3e2c8e90f8904c64748130908323a4434483d91ea20f2419c8f51065203646c880c8fbb238c3ee45ed914e17b22adc8910ab520fe449855a907b22342ad4801912a156a3fbc88f0ab50d8642083608fd7210c1b047c5907e0d82098c7eb026100363e2800c8feb180435247f3836248fa019c05f00651fc629b91f28fdb07b48f347e183de467a3ebc3e523451e0e3b187828fab0f7c8b147c7876a441a3e0c76522d51e761ef914e8f370f7c8ae478580e2455a3c0c1b1219d04fe0da813e8e231d9c388425383e2094a3bfc7650f351d0e3b2879c842f07bc10b421583de08520e1c1b1038507160d881c4839706c40e5420783da081a102c1ed040908060f68200840707b4101421383de084a201c3df080510261ef84088ce71da433945e18ec61e02298c7630efd10861f0842085b707cc16d44bf87ca12fa0ffc1ed03fd07560d981d483a706cc0e944ad8ec61e12254c38f21e510161ef840488030f7c200433580ea0cd2004c5c300110c2e32684a8850b01d491340d58eca035213fc0792259001e1ef914a800b00ac2fe82168003001c0028001032614c20a2c16d0055037e2358578813f09fc1b3828480bb158425540058bc2001c256830b000e07bc7bb809f00c63f1488f831100d6194410b805d1e2a001410c8fd109f606647ab80df028a03dc0474145800218cc003842308821fb47e1409f8616001c0f78145223e0c440358651042e0f8410c8fd11eee13ec6c9800103323d5c3a18fc30882027c210430b86163e723a4c6d90cad0a862ad836105422252185c00104523eaa06fc007008a00fc1858fc301be3b22185c007000200b40228fc308620c2a3a1c3d70c2610c43a146bf8042032a35dc0f7024d0cfe22283e10a260cfa35bc66b0d4518e62ae85e38ac2129a299c6250bc50a96400836105432284422416780d607bc8cf864b05420a940b3421980d6002a0a2c007028a00040cc853082cf08641918380828b00047e286390856059c7ce85e11eae18d41ec800703263ddc0a284f91f86104442b885d11c222fc44187f50a66) (ReplayFast.packedGroup 6 0xd0c637871726594ae66598cbb0f5216b436b8cbd0f7a0ec49a59275188d4abe2359148a47f05440e1523d8b1e19e43d193250eed078e5e1827103c64d1c6088b61197648f40548cab0b260a7c65e83b10b661e8c42588e521ae1e4435786b1247d48f633c838b247a32ac2c9829f197a0ec42d987a31096239447690d710321e4498d86af247f311c2db80f7245148f691e8c6f101a4aba91ec6790b1e1d7c1c581ad07220d2c5058c47075a091c15b931b247a206c40c82c90fa223b40de931702824ae2505c3b521a520361c5926b0e2e200c478931683c7172408486d703720e540e3931f0b2e49440f190c7015a02dc406814702a21f543ec8cab210e304433d86a91415421e3dc85e122463ade311923f0d4d282e0848a0f141632b465586ad18de32ec015871700aa020c8438eb707da02029a8c7b9224514462fd8510a69f162c3bb470b8e1612fa9a6c597053d4d2e15b92a6a6931c3492353478b2a1ee48f85345a37a1e4a9a1c1630f2643640e85341a53e32e214fc7b3053d4cfe16591c0a67b00d44098262a67701d4109530d870a0b2c1a281f705d64c3413553399f72415499bc62704013d4e38b8f52a66b091c15992d184161faa65fc7610ebe32fa3f5c3a9035a0d843f5883710424b4216fc2df03794cce88582eca663165c8f8532f88fa15542e7532d858207dc131835d05d94cae1ca93298282070a993c395079d4c9612388e511da207440c87cf052e098c11186e8a61719e41c6884b01464c2a991c201264318ac31384aca63f02fc88d531d84d64c34179531b848e0adc1335319859607dc17653178cfa162c3bc53158746448a989c58b0a9d4c46231848ca61f0e8c0e3530d9056205a985d1eb04d54c2638b92828f6b1ed48f853078d5e1e42267c875099d4ba623592e8a60b083c8ec5303801a17b2980c6930d0e182a97fc08902553f4e1d98fd2a5fb03dc15452fb87121c5c3ba427184e22f0a94bd10d0dd6155494b88c6a5f31ac444152f7873e02f40e18147029e020c8d592cea5eb164c2eb52eb81724baa979c24925e303dc36983c3055d4bbe3d085dca5db1ac43c852eb815e00aa974c0eb22914b9e2b48492a5cb050417952e38c4a490a5b1c59516c54b869328476863f0c7c8de878ea5bf030409547818b2e1e028fbc67708ed1e063c090c7008e02cc8fb528387124a0c3ba4809906e202296ec62908094b6e32582149ea7050c7a952d980e20aba964c39f25914b5e25b813ea5ab08847f652d38f6a1772964c59724c109c61c992c904e20ee494083cb07a2434c1a487a10f5a322c65992d3257e4b3e05e92cea5a7091463783a9059632ec0d6875f0b020e2401a88e50eea1c5c95f81c719594b4618d81cf05294b3e0e1828104f6053c96552cd84f64b2e3138204a5934a1c95d8270a58f2d84961c1db15b94aee1c9928084e309c465e4b5f87720e4c56dc7ad07a120be0a8830884e309c4417839316be09c456d86d70f0e0f4c95d87bca433191c90c5287905e2b725afc271105e09c49618b5f06960d241c983d106de4a1a962c39324e94b0e1c992baa58312cc28e4adb84e20e4c4178adb249a0f441e9836f06964a1c95dcadd257e168c9305287a50e32ea18ed1bd06394a1e94387a519654a1e95d92be95b709c44178adb16bf09c41c99287257e2b7405e81c3033204aa56dc7b715b632c40ee8b5f257b02f488952878f4232ec94392bd257f32cc0ee8b60a57b0e4c1e583b306de4aee0e38cb319162b746378cad0b0202f416583890e2e070c13d8775028207d4475882b05e14a1e1c98cb315ba07745b08151250d4ae63898308a56f082c18e5287817a070a417c1df196509c6138882f256a0e4c92683d107a60dbc1a585dd068615145b08c8b197631bc656858f250d4ad62ca91f0a56716d429f85d8905f09c441752b191be124a954c53f22e94a8e0a08308905f1eec3dc87a10b660ec41c98cb916c232ec0ed838f0b1e2b7441783cb0f8e0dbc62386b1255120be3dc8cbb0b1e1eec65c87a107260d0c1a4834b191631bc16592a3188e092441792af995a4ab62c8854522e94aa63c888f721b61ddc33a86770502030465552a38b660ec435882bb04161e4447c88fb106e2084829c31b039e0a72138c3930362071c86892510b2e431c0a380bd02a24a8c3dc87bb0d5a4aa43e383b506922b7465c8cab197632b463786770e2e0b148298dd904e14aae038802aa5534a8c3dd87b90f42494405e90d10b660ec456e8cb9195632ec6238677057a4a9e358910ca54b107c0bd8520838312fc0e0427184e20e0416d85f324b14a8e2cb8393218e4a861e9819d00614a7e2cb9294a53b23bc42485cea5371a6494cc0c1050144368868790a52f210423e52958f7647c2949c5bb21dd4a468f58262a51f0b2c10587eb251b208414b52778ec21cdc1659276a5170e5c93a52678782499a944c7070e614a1e165882f87121c5c0a182ef105e20ac3e888eb037a1de4050867505014a1639b8cf2a507442c177528187721ecc1e8527f8cfa2e3293ed1090ee949ee40088fca4f321d42655277a3821e4a93ac3b507a149ce1da82ae89ab13542bc52718b2e2a5a937c7370f1d49b61658034a407480c23b526b870a16140549269828606f2933c0f311411ffe42187fe90ff21fc47e5265908a23ba931c62b0401)))) (q (q (ReplayFast.packedGroup 6 0x2fdc15780f71346010c9bf85650aee011424a836906f60a041b88bf7055635540d8856d0ae600b46918d49046a08c46fd8ddf04320a140cf8e051afa37e428f84fb164e30540528aaa805b0dec1b88bf71346010c9bf85650aee011424a804105560a1c01683690502000436e82312706185433481b116461a0445788b3116a22dc40787c90d720fcc0fd862f0c6e050c3f38d67065635da6aac577036215946aa8d3504ba011402084951c0235d423a8e349a47348c02880451a29348e69180431b21306608c8d4a97ef4e2c5fb8c191a2a345c12082170c8a366260ccbf72716345c1198235042e19146974bf7a7162fdc69e8235043a353c9c78d4097ef15942bb89a3008a12541b4837b05024e2c6e0937f008a1b749c88d9108ea2fdc60c828d271a36129c8c045046a08749c884751bf64e3c6d9539197ee0ae40448aa69b83368411a821d1b814e2e4d1836906f60a042bb81b5036215940db9151009a12549c58e011aaa35d423a825d1c6b06ec5914dc19b8238d49c7c645042d4e2e2b28577036e06d48a884951346010c1b4837b05024e2c68882271a82085c32282411a9d4e2e36e825d271611d45fb8c19051a36dc9c6c2170c8a1bea9c5cd23044e36cc10b8645048237ea9c4c513067500160f78004a6ff4e249bf8d50a713096412e8d9c9347268c6e653818ada0f8425349a39c360da41bd8281270215dc2b284931346350410e82291a7a458c6a749a3836a06dc12e89a3270645446db9387843a00024d1c1b5036e268c4d2802aa7074e0c6a54d17a70e08741198d16a70f36141138d14a70b4e1411a82291b094e166cc821d1b754e060da81b703de00ac70d85650aee0f7c24a93810aca15dc1ef849504b626946a583df27054e062fa83df270209744d2938388ea37ca9c0c2031a794dfe12d8d3ca6fb0bfc10046918a5e2b72342c6850d22182a0c3d113008e09c20c0c181030e00aa9bdc5ab0ec206ac2c187f6a6f3093c157472787be0f8c24647218e421c9c3054189877a17040c481d6a6ef17ec2f78730a6eb0ef40ba81d2a6e317040bb81d4a6df17040bb81d6830b0ef40c281d29147118c135848c8833196420c845084d718a44519243018a072a132c26b06a20992272c5bd09ca12ba9b3d0791d4a10a484553518d561bea9a0c3a30bc14c562d1931484e3168c13842f3a2160bca35ac5a30d694cd61ae82f0856316f420f84ae855b0ac41b782ac8fe7054c3f9523f873648fa981c0f70d920aba2a7c57f253a153a95fc2b3048e099a943c69509194a060b080d703a13d4e0a984ea997f14fc8e14a098f4247c246dc17b034d1ed62cb90f48f5723e43c746b582a209c2359c0bf22250b3e2ca85b90f56176a138c3a3218d078e050930c81bb16543da4037978609c40f1803701ba0e541cb839119721eec167834918de32ec5b085dd0a8a14fc0ce81970d5a32b446d8f52859f09c45e181e3250e00da06ec2711786078c01b80dd06964a1a166c3b90f664d8a14dc7bb0bb907e62ca935081bb09c45e181e301ba00dc9408fd316c232e46088cbd18de322c1c587bb24ea1d841a282cb266a311a06ec2711786078c9a0803681b716d42ec403785364afc6088fd326ce00dc1e98343069632f46598cbb18de1e949b74037997e3f4c0d687a126e20e941da8cb303be077465e8b6115ba28245068cbb1916311c98f838d0b02091c159820b1956153c33e88e511da435c40e803510324d5c14a82cd059e098c13386b30d6a036c06e803703f24c0a9b9c64f04294dc67e983cb21a60d0c6378cb326df0e140ee8b611976322c0e38581059607dc65692fb0e2e4cca9b3c0e119714afe6088cb9257e1edc1e9834b072e49d47e985a32226431c9b580a1028219d46378c4719164b1e159930c90e7091c15a8872a50f229c65c42ef8e2e0bba646c7a107a5321e1dc83ca98d3051c61dc4bb027d0a6e1ca92be83c72f0c0f1829b250d2d4620f87328537078c5e1829b269a4b1a14dccbd05362d445b1c3951fa52d465e181e3258d2b7e020808e95930e5c3dc924c85372f0c1d8827103c6304456f8ac903b60b0c5a88395038e165c92890c7190e02840a0815118d20e145b18c8d0f724dac33a9367076a30ec12386b101b24c6c14d936d903a204a9b3c7b9079e4b0e0ce85dc96c70e1433c87a30b0e1c5c3bb88eb11da20ac40c885926360d7461d82ef076a0d0c1e54adf9786078c56f92c304e22f0c0f18c110cf22d8c9b38b61072a494486380a1028205449868c6e96c7165c9634adf83c62f0c9b6859516c6076c56f536d84e22f0c0f186d719761ee456e81db16c24dac1cb85e10c4606c40e390c702a20e5c84387310b6e118c3834b638b2e2d8a9b5c39722454da61cb87b907a14d9e1618adca6cb16d429f851f0abe175a9a1c5b307621cdc9a1536387220d2c1e7536180e2084a9afc2b7048e19ec0548266852f091c1058296a6bb1fbc197535b8616222419c44cf899e23aa9acc6b126af0ec42d98790a6ab16e42ec4f5d9db206ec7ae535390560bb2992c3b90f5a0f3a95cc34923514446160911083c72f0c13881e318224afc1ca81c7263e32b4655867b2572168c88990c7014205040a88c6f1fa6322c160930c95b70ee456d52b9996632ac608867b0afa32ec1c687a90eee23ac476882b10324ae41dc83cb21a6) (ReplayFast.packedGroup 6 0x15dc2b6837117ee191435c8d1b1a2a08c468f82851a7a34e47bb8d351a2e1d0c45b91e5094922de69b8d130ada15cc28f8a831a591ae61288bf71a5e362445b86451a7a36a41428d790c3615b41b885731eee345c6d087431b4a1ae48f2851f1506365a69ec61b1ac934be1198dcc9a2f0dec1b884e325b2002a541c4fb15052fde68b8dab1b12088468d4a838f1233e23adc75b150634f23adcd1f17ee34ba0b5c75b02d534f66f3823b1b1d2a0e1218a8297ef08e41218d14950734bc11b8d98928b05f40d243f38c4e09dc101425186e209441b483ca84a315b42b981b3033e064c6a883f303de002c6aa851f128a09444448d6e84a3022c1288a82928b067c2b681930ae6002c28f857711b234f21f9c193033e15b42b9894507e6186c2238bf711b10fce6a8894507c2351c1f949499292076c4bf4db7949e35064a881dd131125166a881b5036e35044a2915107e525166a8819f1f7636c46a084510366023c01b8045128936c6090880e9b3b111c227851a9b23186c8f24d5b836a06dc6ad4d518aee15b48bf43f3a70a0fcc6e84d3386f60da40d881b7019a0344024827c815710a4207402d8aee15b405584a7005a35446c8804b07be34cc6ce8db11b7e08746ea4db1836a06dc0f780790055364669985650aee1234055802d1aa23644094837b06d206c40db803f04fa034a6c8cd33005a35441bd83691aff09f46bf40ab9baa34cc6ce802d1aa20dec1b4827d1afe04840554d7f8aee06c42b281b701a2032c025848c9a7706c42b281b7002e1c9c0694d33805a35442bb81b50aca06dc0248d3b1b7e34cc8a8848d235e37546bf81211b2135fe0168d51036e01242bb81b51a6607b49c0802a9a6735fc2bb856d094e37540338d331a76089c6df4d91844e34ca6bfc06d1a6634ec6c84d63833e0c2269dc5770ada45ec0168d51009207b42bb81b50ada06dc01583e1094e00b46a881b7009215dc0da81ed00560f842b68893094900b6050802d1ac636c469d8d7f1a6536ce2a384589b6336fc038880e9a7700b46b180a11a75351e0da81b71a8d00b66d88d3301ae15dc050856d094e01b40164db181ae15dc050856d1b2245dc4074d919b7e35fe1138dd49a77019c01649a39a76268c6bf4d858b1e0e3c3bb4d7f901e01cc35c4d7d9ba210bc6e54d7b80f2467a6bbd0cd151934ee69d89a393461bc440785770ada35dc69491771ab135de2bb856d22f9268e378880f00e2019c4d14d599ab236ac1208dba9ab3089c1178dd09a7715dc2b684aa9a23203c6888d43022e043468d80671ab1344608e811b022a34440338d3a9aeb1b845034d6f806e25166b78945084e10c47064d6f9bd637ec2158df8928b25147074d5b8bea17dc0154945884a38c2407c02d1ab6203c7bb8e16901f203c4a281ef1aaa37cc6ad864b1b9a00b40da856d0aca15cc0db8d750c4e010c102802b07c2382411f8de30016456c1ea82fd1c5235fc2928e251ade13c427e84c919b535d66b58dcc9ab7356c407894503de37340da81b71c2e1ae41f0802b008635ae11a80009acf0f842524d5b8aee203c4a2802d0ada186c3228d5b0949359637b865e9ab7111c3314d55836a06dc1ef80450055352e04680369a93113c3314d4783da010c01549459b6e352c4078dcd036a06c42b28573036e08a410e82251c2e00046f181ed22a2010c8f983d5005637cc6b78e2509e213240dd894495f3186c3789178901f203c57c8e17005a35062bb856d1a7b3ddc2524d238c8a197a60cc2331b312be64078e17005a3ddc016861b155619446e6837b0ada0dc42b98d2300c2467c8f2800b055e1e7c28f90f91a52306470f8e131afe38a427d8af90f12197c37b8e2c9a473734694823d1bc5304e13d86a897ef2b6428f4aab9a5237341138db69347203c6e68d2f044e36ea48bc23d1bcd24561b483710795230e89b86a4916f08cc11e8d8e916b115c01b48b3922e14a448a486d88aa00da407cdcd048234a23e4c6010d551ae62bb856d094900ce049810f006501661ef83e108ad015e02d805900ae372c6d580611af5185629284fd148d0fce6c482231b5509460da81b7118507ee2bb856d0c7e190c25241658bf21aaa016cdcd005a386a055c2331a6500e6049810f015500b61b4837b0502268c0168d29007209740d88045008205946b5811b0376022453e41658aca15dc022849504ba094201cc5770aca34440228043092a4dfc0fd402d807200b41f982411a9e18fc6a789a3002a005c1b4837b05020dc41138233047a350469e8615042e18840b243f3844e224c6a040398072090470b4039846600e2128c475183507ee9c18c1a807300e403e8d1704ba268c1b4837b050215dc0da85650ae606dc8a8804d0c42125411e81fb26fa13c41138db31aca370c23a84c9182507ee1138db0807308f4016863f0232268c00a801706d20dec14083711126085c00086210072059630082508073224c31f8017036a06dc8a88621102207ec6ad8ddf08ea059401c41fb86ee15cc00583f2805b268c00a801706d20dec14085770ada0dc42b2857310da2fdc155802d0466090411e81fb0c2b0ddc2b98d3d1a9e351c3108645001618520fdc5650aee268c1bd837117ee00b411981fb092a0abc1b4828102324e0c12e80f7154d185630583f3a6fa1c420fdc051000100b6694837b06e2)) (q (ReplayFast.packedGroup 6 0x132a9ddc38d04ce4ee68f58778a76f0c1c3138a4ca76b028488d41af835e0db49b153b38b3e1a54256474387721d0a9d8c63b091a4ebe02591e0a75b0ee43d89362a757475c00791e0a7530edc87153a78b3212329d2c3a7075e328a9d1c5c521dd4e863278754a73f0edc869539d84723fb29cdc3ad075e2fa204ec575013a11a490b53999ce6397c11c8e78a72f15c42b184ea8e871ec43a153958b8e43f2180c30104e14a5e15e83af0d624a5a9c9d1d7001e46c296ac17311a539867308faf25aa3a1a730ce61045e08ec7cc5391a5b63fd29c7c06700d60aa29c6c6d10fce0aa2982c17926090bde1ba82f704f93a367468ff504423ee2730ce61044639c29c5c3b7079d47ee32091fb0ea94e1615c82c518b14e062b480b322914dfe11e8241044e3fda9bece0f11a54d3e3de83d2a6971b4c004864f1b854d062138e9c8127024c13d532583ae01bc871415b8732056c06181c2a62f239486b8c189a433724690823f1a614bee2ae8561095d372668e8dc90486374a97bc72b060d4bb68c5865f0c821e7a973d17323ae0a0296cc415255716f4252526f86ea09ea930c8f718311e6632f918b0c821e6291ac067011e0044083522f8c821d648fdc5f30cbd47967fe8e7f046e3e9a82ec5c503ae417487151db8c8e14443aa51d387720f3a8d2c06f22e5467e96d93730f3145fe0358fc8a2fb0abc154864b22f701ac3f351798b5e20ba89bd2db226d45de27192db04fe084c9b084e580ea13928a8c8bd0a3944fe9b9827f042601d4290513784fe4d841974d938b8e0f146c950fb85a604cc1824e599cb2328287cc74f0f3d386e70d881aa1bb383c87150cd82ee069282ec16d1c1d3d4e34c809e9e4b10542294f1f921a12423a1c6c50e853c6634a87829cb3082c62e4e5380ce01bc0d14e51832e075a71ac415065d38c60bd841b0a4138b61f4847a9c53157c2b784949ae707cc6b94e2588ea417270fc55d25cd386e1f4884508f505160b981449c2f019c0474e138cf2091c1314e0f8202476a3a1c5c30e8517ae35785ea82d3040c0b44dd58a82069a07fc0ff1ba938360fe8155061d38263d093129c0b07d41824e01a3ae003c8e94dfb8e0605aa6fcc075042d37ce2e390ee9bd71cac1844de78302075a6c9c86f00e2364a6f1c445094d377e12283809bab03e40154dd1829200aa6e5c5870ef105ae0b5803a949b0c1c184804d0405292e5258a4d0c15371e33c8c169ae70b4c015474d8b320fd46b984e88e8f1d343a34dc3855636ec1574dc18096116a6d8d0c71b6207226dfc04922c5002e038800a9b7701c43f34db1808e033a6d5c1c9218e011c8e94da98be617bc3ac4d6787c6359a6d2c04b0811368603582129b330fd42464d978136094a6c7c1fd013d36262e383c50f3d1d1e3a3860a9acb19f46b24465849a11926c1c5471ea535f61fa93109af319dc86e8d6e9ae715bc2464d6f8cee4d3a6b2c0a704cd1af635e86c10c1535862de84aa9ab30ebc9a54d2d93464bda46ecd291a5909ae314826a905f0ebc97647db88c62372318c5a90fb517a631885e8835f0e6c4174131835e04c268ac5b31a2930661d58c189aa316dc91448878b6e221a6a7c5930c7519ce01e86729a8f18ac9be4d438b0e4bea30bc397264900ee01d86169a730e3498b4857873e4982031c06310ad22861db88a0909f06c442746b9872a071a307c6270d710be617c860e89cf18a42734d3780a244fa0fcc39703f134d62d1934098071134601488980f222223f6c0510fd934be3b181b1074612b434d86890af212e43054d2d8b8e03543ec90ef0c8e1d62694c3b726dd347e2dd85450bb1346e003853304f5345e0e48187019d34561d8878e9a270e740ac8729061130662d7926e84d710042d0826a9507193428b842091bb23742474781873e1e024d1c0bd247d245e1b7836304f922de1cd81c690c3118c2cf86a10925216e3db9128907f16ec3dd85da8fc717143eec0f521c51f6e29490fa8fb3171c1e2877e8f87438c01b474985560abc04a92aa8e231c4425547238b420722388d1d700e6129235cc04904ee081a243c483090e15e21aac35506a620fa343c047037e48d43a0460f826a48c2273c04f09cd17a63078748881f1664231915e84a309442078241045e3c62207cf25044e3c7a128ce511ca608a472c405b836a06dc02d41fb8c4648ba097c06f0315038e0338db08157030435140938d320332040c01f2349016e0f680490055015e2b6837106ee15cc388877b0efd00e6016802f83f600e46ac805707e6203c03c81fb0072015c1f9880f1ab201c4017405780ae374411d8d8880af090460c402f807215dc2b6802f095d00e61288d28805f19ac0fd83770ae63564325868722b6015c12082331c1e35846c18d9907b2016c089862707e6203c6a7801f001e00bc0498811040a080c17e82ff04aa35cc388812f09c60a1c07187e323f61f743e1885b0fb200e42f480ab010211b46fd8423000d015e0fd86871afa372c6e88057047618d46c4840f07e621846888d430fb600bc04046878d0e090c1208dc68d0f245c6e841fb83f6186c35c83f3134621520fdc1fb116e0ddc2b986b907e6203c00791630c36081400f825103da197c33186870d32182c3888723244a105c22948b78c3615dc2b68f770cc6110c25243f380920fca35cc61b04a2) (q (ReplayFast.packedGroup 6 0x2f40e1912b06de09ec140804d2595309ea278c27070a0acc123933d0cea4c5466448c9872a4932413c82718f90a5e16086b1052d209e6818b8719fa51a4a3287dd26720e4c1e992c507a20dbc6358c5b193e0b2c9d28343070e1ac415d820b0da233b45f285bd22ee3fbc82985110ff2209c4648fe503ea463c17580b903763b427f2c38704fa09ec34e80a1231639847f28193242531ae8b48c9f18b60aec3588c6aa67333f4a3494650fba2c5c99c8c29072e49d4160946b18b54ce68b4933918513d560fb82c11ea9414e40e883320a551b60e7831aa8d71ac41c38761274a4a3e123928f193d48f6358838b24794cde69b933723de12429b6d36d04c551a61a483d2a67307dc1608fb9267234dc99b91ef09223322a33c82f221235ba3eec5c5076e1f72a32cb3915f9518e8848776a8c30b2ca1e420f82f2083c19e545fa3de495c0e1432387020c8c1545391872a3e7259cd391072a3e7459c545d8c561cb23c2c7850665474e1ca91d2810350cc040860a825f4e340975415a82a3032198c14f038504e61988138a3034604724811b1d054e4659c939101a9463e8c782050c4e14c2a24c19303ad4e461dc9352a71b008400d8106810302040128106a70b1284228531d872e3e7209cc1390f331c3416d40d5a1f24e3459c83b926c603542e3888d03ae224c1e9819311ba17cc3cc82011cc14c2e0b081d096732ce468146d187561cdc36891bd256d49a62cd9122a0ab0e1c7f2c58924d12ce659c8397249a3f949629055270a43e469a93150d72061c13886b50c460f4c8c7819926ee085432f8e60a5f3084c6d0807503413f9659c92f92226028469a827102824c5433a86b50e260f4c1a1938d1fca31f297cd05521f32e1c82bc1db17c92c5e0d581ad162d415659c83970fbd3f9661481f71fc9078e0a081e29fcb0e1498e4c6ba0ae082c9c84b558b42053ca244b399a020f4c7f292c519fa51741a48b3921a20d2c9c28b55071231ac9858c3696ab415462d87a30d62082c44190f917912ce63d18b3916aa1ac415c92f8a8bb3f94a2dc3930fbd4c2e3d186b1041643e45d8930b179131ae3d18c6b187e3244985d23f0b1619dc0509296a5f3082c5f290f981b24d5c85fd0e9053141563d18c3f25f232427f2ccfd20aa0f4c1a591691a024e3461490f90d721ab463e867903ee337438b8fe5266e42fa87cd0f926152d565aa81db17754c2e5d881db168d43e60fb930b170d2ce65d281db1671415667e8d01185219e48b4938d237243e482a5413848e504aa2cc163237d515e0bd8067034d515616583450b660ebc39b8163256e202640481d09bcf17046f3511f876e447aa29c2231d4951461d586d0a89f07dc613544da4c64cdc298544b8d62091c94750f99b8e43e2a24c0c50389511e20f807aa88b0fa483f54438b3a457a96ace0f25aa00aaa20c4bb027e0de42bc518d8c9a4632a1fc3a90762328aa1ec247070a1f12a1dc3950fbd1de61c48778a21f091c61442e191021f1417082629b8f443c335941c999333246668c2b0cf633fa664ccc90cee371a664ccc9184d50e62e281b122061684427846321fe4372a1bc3a1070150d6102809ea427484c66e54338046007408353c186ba0b249e08294a4db0e9c93647098e121cb2a18c365050150be38784bb05b54d1634b93f30a610bb616582ec86430eac9a283208e3b1c7464f542d8042004c066542b8f7a4b128b4d1691a0150a638982f08da316bc36854278d624d0aa12c41508b1508e1c48d6e91cf239c6a15421807e0332a0fc677252d50762f786d49bbf377c01a541b85ae0cea9a9c39307a143e66808c5b19fa45a415e86b120ad0d869a98360877f0efc87c54198c86182a9d8c59f0d2a118c9d8474186ca0cea35fc0470d7e1d02a0bc70526ee1d529d2d3a5187e0eac62f5415848e30fa151c4b7096a0b6a04dc2a30135504e1d386b10b5e49daa08c3670795503e0ba9232a37f0eac39b91bf1831230e31188c2a81b09eca05c627053950261249101280f09f4a02c04928071884102429d8086081214cc29d06b20a62a00c61d0cbe17ec3964dbb8c8a36ea9ffc58f02864c229fdc24927f54ff62f7872ca7f74d2c36988f2a7f34dcc96d879ea7ef05b416d514f80a2453a3fec7fd10560baa9fac24500694fce140827d27e301248c753ef8092011c18253ed873a0c041e753eb993e4fa6681871d8e6e33b238cc3b510b5179638e85e50e314f9e40a8268a7cb006400780cea7c7009400b80ca8e530e74394859b09594f861e083d0a7bf166424a856f09e148ee1cd923aa7bb4f340218304a477054491d923ea4cb11ec9329312999319f466451318b8e0414231913091af093c05a88d6a2a316f48a8535da6ba0ab29edc6010bf21d629ddc67927754f661fa9132a7af193c3ac52af849e4aba9eac1f103de0aaa9bcc16926f11ba63e786e8a7a711a48af53d18b7e1e7a9e7c80906354f3618293bf04051e4e8f582688da31cdc3c946cd8d9a1b4430553cb8bf21a929d0d3a105594f26338807505514de61569379041e00aa9e3c04700920c3a9c6c2bf058a309a338d38d055d0c061808d348137026c338410b9d063c840858ed6a78b12cc27884ed0a7214ca9e1c4bb0af143762e290fd21b94f061048336a4774efc91d8304a77f0c143158308a77b210419384790aae) (ReplayFast.packedGroup 6 0x525c2de817b28f622ec2535497834e4e9403a8e72a92b09fc7395483869606a40a48155034e43c49db809d2905524e1a581a9029205540d390f1276e027437a9483865e0f8403b83910f6e3f4c8299483274937ae2b38deaa92301dc210548f8032003c065548d8ca2182aa45cbdf0a522f5aa44c04b0809521e9f281c8a90b35842104da589163692a41c02b290311ac6b05213866a146a757c23b0442401a74fd2131e793a668398e991d3e3abaa3fc5ef084151f61b68363060d51c66bd8e72a76f027444553b18042004c06752e7843a08cc73a50c38dea224c7394de983da4ec26e4c5a3095902761a5809d0dea48748618e7281f703ec6e4409d869602743e38de89e3f15ac2ba84a4813b282c04e4e65872246a204ec09d273e136c1a5839107960db40ac93cc9bd3027490e939f069637a40ac853b025e06826f4c09d069643c2690c5bd1acd228e7b481bb1ded060621a90768203471439340fb9a4208f41208de8813b228c1cc809d276e03eca3881031cc903ee867869908c6171407d8101076e075c6b384a50302031c78f4e65a19e1a6423184db25ce399403991c4a8f70f9430385fd0eaa146a9dbd39f28e201cc8e280710206228ca3d86f7276d51ee1a5914b21ea4e4aa38c8a328e20d2c3e35471914648741cc92e70dee4d849dbc34b1ce5060644286430302420e2fb866283fb0e640fe8e0d05ee0c12839d073210610a484a53b183e209f28f0d0731d323a7e2138e9ea0e710bc21a9072a2d7189c3554e87a41a1242526c4bb22d5228e04e85c9149a228c9d8834b0722434c8f083b728e139ce7398e86a76715fc2be8ae0949b1edc52653b1869643d40a892b72389293604e834b1499485612d82591df1228e1ce859f27624ecc34a88a2949b0e4452651ff8b46444c04a8d16949b0f2c1b68a4d0df648549db51e1a3fe478290ac623242a1aaa526d3510cc629342fd872aa6a3187431083069ccb1bdc24683f78c3e490a1cdc5830afe15f45b2409d873602749a883f708aa1bec8678e6487ef4d441cc809d0736471437b83f7273e434c1b783c7076a0a049738095019a01bc231848d0892069a17bc39905ed4d4604e83f723c2460486983b726fd43069e681a105a6062a1fbc39b238a43d204ec39b001e02741cc81fd2182115422c804b009e09ec1ba836f07ee45ca860c09d03fa0e641cd800f0dee027c13e804700960dd41b7917308a60fde18285c51ca102761cd809d08aa0fdc1fd804f00a21edc9a886010e560d2c187409d8736196432d8a0b002a005c26d81b30b8a1294860860b05aa0e441db809ca8f351d49bf547783ba2a7aa3ac1df28e7078458d439b8736127c24d90d3076e0ed43889471a3024dfe54f8e8f83ba2a32739d37f1d1e08a411f8e729d1f4dfc73c82251d1d1f262f987c8873701cc1cd81510386434c1db83b523ad4efe2d0848c83b3076428d41778b860f140eb85c3078a36249b790ef277e05daa37c405002a182aa35c08d025102ee05d802a921b118c9d3890d0949513e2fb86050d55512e3139248a2d70b4c8b541658bde0592a0ac04508094fee2c085830afe2dba9e3c5810afe2ba226dc011001e041a26ac4db09a90c2e2e18d89078a0c2c0eb53bf8c1217fc3ac53a58352069c0a4818aa73316042c1857d16f1419e1b1879e9c4b38948334dd1808e37429c1d089213610bc751536da70600b27dec625080136963128da49f3f01046e84f9b80da010c04747478e8e1e7a73bc0431c2d398e73b8f9b1cc6088c11d93989f3739dc121822d2731398e731822f1f3539de73b8f9f043e08dc9cc4f9f9fee08847474e779f7a3e841158e689ccf4db47338223047639da733ce67045e3e7a9b6cfd51d5e08848074e879d0e3f9c7f682431ce13a1e9b68e87045a3a029b6c22f0456408a78fcf1f0df54ce621085fb097d4bde16992f68a2f145c27952f7829204fa972c62115b14ade0d481a10a2a152a947c69115e143de2e490f6a427044c7515011851e0a2c80851ffa7de4f1c8ff86230c3a1bea823c293208d45de2fd85ef0e55414e0f681f320a545a61e193faa2ab2f742948bd48e4702fc39150538c1217dc97b4fef884212927f2c5ad0a9d3f864ba89632626264a7cec3a7256d330e2c0857f0afa330a6f5c56f095d3286184870518d74efc6f54c278b52153a5f1c5a909fd05de0bb905d0c0e17f43ac4bc981ea4dc25d2c01b001e057a464c5b102c60742413c4630182455240bc6070bea1cc240ad31b102a20ba409c0f51119078e63e81e3077244ac0f183b926a6078c8978c5b102e0e5c67e82bb1025205e7ce81e29027078c2e187c10d5e51a4a3287dd162e2f941d68d0118520e243af928e83c7078c63e46e98dd223ea0f1cd03104e0e5459c81e318d62bf20f1cbe31192209c1ca94650fba4c7c93a945f274a0f4c1a18817035a16cc0f182bb1025078e5fe82c103c5205e5cd82c11749204e4098c271851078e61f8bfd189607dc33d881704e2078c889481797fa312c33d8c5d0d521e8c7f04813a82a303464881f7070a19ec1318813102e435c415882f0f46328469a82710e264b925d2cb9b174a2eec5e481f7070a0a5c123867b26d9309e1d582c1070a1d84a254be3876644ac41348c98ec2209c1ca8b3915f61f7498f8be324ea06b41d88c59119232741658c2718d7))))) (q (q (q (ReplayFast.packedGroup 6 0x24346e78241047e08a43728d2b1bca36e410c864b1c56456c0318d808067373c120823f1a560f546f2400b8c42373c005830329564e5ca2e8de5047a08946958db9089e468a005c90d1bc2188451e8dfb1c42373c1f98d4d0066357c3b487630d461bdc20587670ad615c40f689c50c8a182c1e6800b050a38ac30a8d80879b0dac1b983cc938b389c6f08621147a37ec71087690ec61a8c37b8e2f1b9e19d46fb890d06fa0dcc2b187650ae236e4155828d044a37948f98d7109e213246298c43138a1e246934a3d88163c7c70e86210ed20df43b3836b06e607b431f860b002e458c8c586f5050238bc1e68df70ac61d8c2b891f31cde35c42788e2709921db451e4dfb8ed21d8c37886a29bdf0b746fd4d638c7e3c7a693c7690ece1d8c0f686210c16190432c86a3215d22b63b387650c9e0cac3aa4063915a018a68cc04d230d29764558a5d118124362118d63121a001c68c8d2b085237da68ccd191c15243669384230ad6378469b94a3241a18fc3328699121937862ba8563091e0fcc2464d279c32358c68c8de09a4b37bc69384271a4937f63b187650f793786695842f1c15358e6b180670ad634642ba84a69ac70dac1bc8de11bfa358c8a74de19a3252c46f04dfd8846010c0478d1906fa0dac6f08d37000e4a6c3328e151c1610ac70c4de19bee38542128e0a9b6b0df41b581ff040a189c1404d19884652dc6fe8d1929660dcc1bc918d295206540cf93891bc208b46da518d9bfa34641f087690aea0dfc1b5856b0ac60de42b881ed0c5a453ca518523291a463432481591ac613b41ea94a69ac7482c6b14dfda96e52bca5d8dfd295e07b4316948d1b7a089c6e954bba96e08bc6fb81ed0c5a52346dc54b98dc2373a340c6690db21a0268cc1ed296e3494316948d1a3252bc69882291a39358e0cd8d62a96f52cc21a83e708460dcc1bc8d2b295206540cf9389296b37941168db8a96752bc70c54b1833e5292a57c1ed0c4250629c4c7ef27122222a46c7690ece0f84a4654ad8ece1d943278752a8bb1d9c3b182ff28b950663b4876707c25062a55c7670ec61caa26fc62d0ece1d8c26f4e499c92483226fc4df0e5537be21784351bdd52a670a84311bed529e1be837305560de419c8e2b1b9e36e46f28e21062a0a3462054a586d60dcc1e540659b72019470554a38ed21d9c0f683df0c5a182a708ce111bfa10a46985471872e51c2a50d36302bd527ea4f8b050cfa2b92a4fc67b0cf22ba2a4ec39503854fc62c991f08e8f0eec3a351e58b760edc0eb514d88c64532737c2ff27e108ae8f2822b043e39baa4dc21f1fe95266000906b1ec70ba47b1549196722bfa24ac599092952160f08b189ff316d49604ba5974a2b7a73dcff91cd63a4410f8e7a9ff33fe411b822b1f453fe67df82211ff151f603582169bcf0edc6f354718f721782870c5910a6e4382a07c34b21a60f4c9fdc3b90f794fbe1c98fd2a7cf160c54653a5872e1edc78c535b83ee00028e0c761048e4704417532d9a861c5c26752cf8762074295bd485065d48e610a82130bde48e2957c349281d06be1a581ae9b0716746c148c98752232293bc3952715347e2c88d1e81fb03f4957525586f600e433a8369050134be2d18d2ea18716cc92a50878b2a421a3a4d3d50e9143061d59276a1070e149965053873e4b3a823c07726b540462fa86629fd708d410e90069e970ebc4b34f1d8a2a5242517ca2f1e3a3d2c1468f22945f40448238fea813b0d2c04e444386c60cea04ec44321860272502c6f51ce50276094809c940328bc50285291401374600c800f01a528be296852f145d34865b0852d170129360a48a4c977f3a0c1108fe89177082c7f94443813a0e443db834b0fba04ac90e8129012a03c422190f103524e948298d211ba1110e1c8809d02560d2c1e5836d27de04a407880d7074a0dbc04a80a1243a1f7450587b70f621e842e488bb263e118c94d8bbf20a6110c2de85411ace12946e892b68887152c22186f70916115486083e11ba1110e23186fb0892110c8e2848c977f056429d908303420c14184867502c207d438993fb28e22c745d08bbf17be2fd45d4838b1832091c9f354718ee223b440c8b1b071e2e9c5cf824704d14fee9db81d1100e436c3b8947aa6a316042c18b8e91770e4404e812b06960f2c1b693ef117605444d193cc91770e4404e812b06960f2c1b693ef025203c406b83a5012a1f743db87b10f42034c9fd9053117609dc349947d060a1cac3038dd0917751c4a4c90530a4e1bec9a886630a8222eaa4cd0530e26526418448bba76e22ec0b081a129333744a4ac95503ba2632a3dcb8f03ba2fc2a38d0530bf617f46e88c6aa7f70274094839106960f2c1b687b70a4e035c1d287dd0f621e840ac853b03420c240b0871311764ede2d585ad0b522f8245dd3fb0b9e226444d880521b6074458d84a917e1044e3148408813b22ec08986c90dea02741a590f5243a525431c508382b24e9c724c4df061135862d585ad154522ee9db947882270d2c089809d1cca51c41974113a8f602742e494930c861464221834b034205540ac81490a96420c45d410f8216044c0878e4891770f846b0841f1175525e2b585750955524e37a832ea90716f428e547b869606a40a48155034e43c49db809d0f62524ca4186c907221edc7e99053292a) (ReplayFast.packedGroup 6 0x24141d182711b6209241da87c706460e0417a82da89af1d8c2fe86030daa0f841f184a71b6a03dc69390fd0b2a241452944d587c60f7c1f284d709aa37ea692cd251c213e063de927494f33e043b189c2945b226444d90d721b63f849ab8a2d14f141d6001837d06d609f2064c3e307be1684064848e820b0f841f185c5020a129a459c5ab03be4d5c4598d66a0e7180c2fa83e307be4f8c24784910b3e1a92482c6030bfa1b548dc8903920a240c0ef892e920b07744825033872a0f2a808c5fd0bea0f841ef865f08a13f0e1f083df08a93e361dc87ad22510166733805914013e062bd8301036243f279ec97d12f225ac29484b12659261e4c381dd129d24160f089049e47170c1f0801f07c600948c884a49d0b0f841ef8e8526ce109c78fc42f1d2d3a161f083df20e2184c8454d1787c60f7c37893be942b43d40e38816924f078449349ed874214c434b9269102d03960d98f1e80cb039403249d393c607dc4da46958d2a4c524e1c5810afe28a24b8c1b10b4243f2270c3e107c6170c27043018b0615fc4a142fb8f6e34d438993150d2e4e942d183a30bea181c0128271079a345c0a0885b07a650ec07083a507660d0c18082fb0f1a17a44d089c3142a27b44e98971070a091c3b082cb035a4902391c723257a3a12377c6550ddd3c7e3b293949e33168c1d193151e323c7a298c3a10d2e14c252ec59f14b93c7e34b8d169d830f8c1ef85a1017e123a750c5f50c0e1cb4398859b1d371edc34b936a9d0b1a9c98a4e498746072a168c39105a138561e2936e9c1735bc33b88ed108611ea6fdc59b09e137be7da8fa5044e39b26f2c34b07a5378604681a89b83166c2754db58ec606c42d190fc9b03420423a8f0085a30b441a383089ae324fc4ff80a913410c36186819d060d359e8b085ce8bd30f841ef85e894bb0f8c1ef92868c97358c52e864b0bb9358e52e8d5f8bfa17d432f4303860600da693c01f002e46bc4074d0f8f661772621c02d21f928b6516931313791a063408a6294d329a450f867d135d29a633b8679134929763c683e107be11445074445888a40ca52dc5b50a39295e2978a39131a1ae451ec1dd12a927164c681df124524361b783ca919f0ed48cb478d8f1a23361f0878b119a1094218908a919b0f841ef9071085641e2362c6c50ea923062ae90c6915313f4760478d87c2422421185fd0bea198c3c6485382424ada408c39301c11e361ef9077084e426a3c5c4230bfa40423b7d073085a10dc21990748ebb16fc2bc473f884a10ac74d473b8c0617f42fa86070e76292c52b87a314b51cee39d87a70f4a299239dca690f5229e238dc4311d411a0633b8a248cff0f04871464b8dea18ba319c5930e4d18be2db8d668c5716dc2bc46158bfa17d432e4613886a4d02308c58f25c236122f4c08d08a5179e2e985d121f917961f083e30b8a03d425344e18d8a129226fc4d9010111ce01f8dc0888b412427e8f80882717bc2fc86a6879b0e5493a43038b76176217fce9f1e46044474242fd871a19e42c0877685432f742958bd4850b13ac96e84ec81cb08d407242198caa2faa0f5c1dd171507a60f481cf1e7e3cf42158f3683d33e3c7c4842b1f19079e88e85ce825b16442eb40fb87a60f2c1cb87bc81cb019411c902080cb4194118903a80c719aca0e86a280c333f432a8cb2807b0aec953403b807a079a005c59528e1000e0018de51b9e018411f8e188007002c70a8003229e0b74a51862d1a6e24342b1857105fe346471384ed1ae2489426380611c32184403190cf0076373a031c6490c96191c705806500c638aa01dcce30dc208a4710864b1b71002e005803b1c31002e0058003229e0dac1bc844901ca392201dc0fb0076389a07dc4df000500ee329800b0006453c316836b06f21c4c18484e1089603ea005c003294618bc8a7862d07be24343b4876705fe00ec408800b1c4e3884308812d2972195a096c003229e0bfc713800b294600ec3278e2b0c221c0c31682dd1156233438d84c1089634ac1208dce8017000c00594a28077000ca51803b0017002c70c40638e06488c8d6871a80c3000ca51800ba95e358a001c00b03da382ca578e1900063874313948d0077373c019c2291b71000e0058e0b295e3864019800b1c1652bc70c80631c4e00ec12a8df70c26343c486875d043236e43f7807900c20c441958d811c561c0c31980031c42373c3728657115204b439f84f509f6234470a8445048234aa001c6330e06184c1eb86690db217a439d88ab11521e343c584132242230409686810cfe07a400181eb0e7e11bc239876f0542079a10cc00b1c1652bc70c82291b9d018e0058e0b295e38640f6862b291a5174a5a403b9bc200ec6a6821900c6387210cc7690ec645aa031cdf708ea306c12e8dce8077002c70594af1c3237dc6f0890d07e601248f78e1d04060b743158e2704320bf46b884c90076018c42988cf0bca08f633b8679183508660058e0b295e00cc70c40638c2600ec0b591210bce3f0a019cde5047e373a005cdf7001638640198e2700c624341f986271b9e090411f82291a5637946dc8043043234646da8e2b1bde35c2031ce1d001638640318e210db219a46fb80331c4e184c31a83d9121a373c37d8241047e08a46958de51b720864715870314ba17a2031ce1d1bee002c70c86130c6a)) (q (ReplayFast.packedGroup 6 0xedc2e2935303ae17342f284a7060117963d0819707a50c063c68d711de90bee08287970b560b1c35782fb0602240c2e290ef0bca1e4447e88490b9e149c3c684a7127e078448744a7876e02fc1f083df08a2114c37a944907a50bee35782c70f2e02fc2d582fb072a1ae44e184a7076e34a49d1878b017e0f841ef852714021144411c6f507a1129e16380bf05f6270c35c86af0f2e04142d583e1003e0f8c01288cd020e23f425388490b7a173c45991548f17173c44c90d70f2217961d783ab1381128e1db885a820b02fc163810501ae128c41187a109c2005c0128de5024e1f843c583588947270c17d8300820b179416380bf020a128c7a388230f6e270a251c98d0fc228f2082c4a30209208e2f280bf0d921e5c2d586af119a23f442485cf104622aa466d3571e961e42455c5cf119a00da251c2c7094629e46da80bf0f2e1f842f285ab058e138435785f5002e22ac37a86f311ce28b405e89a32869239e1f083df0b9e149c52b8451006d22ae2fa80171bca44ac102836f0002414c4e9485186921f1a411c5270bd11f8627082fb06b11e2e4f680d28e4f0db486946738aba149232bcfb91fba08a47d343f3857e07dc76342f5840a09f2163c2f5017e0f8c1ef82c71a2e16849df848f0de64114854823507e60002163c0bf14ba02fc2708955124e24bc0ee801f002e0f7c39384910f161bd416384231d0a195c04742c7817e1e2c37a8955124e0b1a32bc9050b56239a163c3df0922078423685f5002e0b1c0008203040a03049cf8902858f0f7c1639079046a40aa163c0bf0dae0f8430c867310a2448441188ab058e08d432b863520610b1e850903b04b608cc10e82c71d4a3f44803478b817e255449387010f16411405f81e1124e42c41ef9081092211b436b85f5002e1f840008203040a0304139890306964e2a3f0c25b046619cc10e8ead10a2403441187e1050e0b1a493c0bf0bea005c493493584060002497c0bf0bea005c49789278d321bcc3789045124e42a2497c3e307be4e9a493c2031ad5239e05f84e10aba077448280a10d5e0f8447385e50c7225e44b38121075e1e4447b87fb20aa25ac483c09d1bc919fe079867e91cf0ed45058907132625e44b588e720a9241e07990e2920b1f744cc42f5817e297417a8797817e138453a4495a8c64d5a1acca7505eb1e9453741058fba5252072c19f025502fe08280bf0c0617d424a80e5263a1a92072c0bf092a0ee4894835905ea294c07287dd092a04140b38987120a42c217ac49505ea0d6405f83b9020a180c2fa8029002e0094a5092b50d4a47c42c980d30f2d039624a82f506b2041405f86030bea039448381f91a761a9a483c0bf06b212546938a5281cb4f8c6938a531e460ee400b80292942180c2fa86a501ca164c3cbc4d51df23dac0dd8954892b125408280bf0f5a1d941ac82f50f2e1ecc83986030bea1a942d284d5188512562fa85fd07c20f7c50a8494920b24140ee89350cf2256a482c9630cf2264a24ac2f5017e1ecc3cb87951ac617f42fa83e107ca19742a58525032a241217ac359017e04143b28d630c0617d41f183df1a320bd43d087b30f5a1a9424a87dd120e43f4016848d09a9241e52985270b32241c49a892f12863f944ad49078b32294c48381dd1325241e529852703ba14ec4b18975184e25f224ac1050c0617d43528a530d5e4f8c24a84d514c6249c48381e11269249e1808927071a437c1618922924f249c4ad44d594d229944dc867b14510bd668c80bf0eca358c17a84d50b3600bc9b54dfb924636e60f089549a770f7c9f1914285eb0d6405f8d6305ea349c2a28a52892b0f8c1ef84949a4f181c46e890285eb041430185f50d4a358c2fe87dd1a4e164452981670a8e197417a80369a4f041468c80bf0eca43f41f183df274e34ec9b68a249a33170c05f44f1833a13c250ac08d12e3197c22a4359817e009430181050eca06c41dc839506b20e04369825286b302fc1ca83b912e1059e0b3835914c925c601486071fa6434c16d4105817e0ee408287651ac6180c2fa85c312e236d43518a151e4639448194a15873e02f40e1809f1a3240ca1acc7a914c5041608285e5017e04146b185fd0bea0e4c1dc82670cba0d62482ce85141d0d6601b83cb033e3a12133c5fd0bea023432f8fc282cf1ea45374105817e358c08287b30b860ee43bf83930c0e14fc926921e820b255452981e1124502fe53181670bfa180c36a83e107c602fc2db85930c66129c33a82a7007243f4064c0031b724e1c6e740bf817e059c2fe86030daa04143578a5314ea04243d385ab1206077c1ef83e30b42123c05093bf0cea03244828963118e0b0c440910d06b20d34133490587c60f7c9df80c90cea258c16186ea817f059c2fe86030daa248c08283e107c60f7c07b8639094e123c2db80bf0e77525452941678bfa180c36a8d6307c20f8c0b385b7094e03dc39d8549141e007c00b808f1d091cee2fa85fd0a921972340d1811245135e001827c82cf059c39d86030bea1a8c3de90b106471a0453742f587c20f7c8409093084e42a20b3c6030bfa135c17a86d5094615b43b18323074204a446781670f8d0c8e26b855d05ea0c8c2518017004a034c09343238c0617d41d192bd0d4e285425642f58bfa180c36a84d70aba16dc52984a30ada1d8c0148607004a) (q (ReplayFast.packedGroup 6 0x1c0c7108003000207941eb86690c6e1efc45783ef1a9a08cc9038d2a89d3097469f44e19c5e199437a949689b3000c6d78d8d0442347226ac5ef0ea5129e259853709d111d602d827c87cb0ee49e8426583ee099205dc005016202ea1f1c005016e22c202dc00500b6203a1f0c0f326e90c8e43a886a81cb16ac02ccd67105d007e2cb8a08802f158c2b585da800b129c52980e503ba255400f8059000a180c2fa801681cb03944c64267871e06f200bc0bd263e4af435180050bea005c8a5809f06960812080c6a3013d03963ee801e817f171c1ac401f803e248a040c2bd075e4a9a00fc4a714a636e404080bf000a007c17d84a714a6434435c80590726298c53a89cf01ca16ac1d782bd0d62443433a83230b461ad41334081817e001400f82fb0c0617f42fa83e107c6181c08080810b8612ba163c3b3058d0f7e2d5882e803f001405f85fd003e0ed412488511b85007e00285fd003e4fbc89d42fb876a23ca02cc005094e294c2fe85f5003e005c30384e109aa01641ef83e50eaa44ec23a83b71a52434c17d8ea1040a17a426c815d1bf511d62538a5300b227121f2d3ef00090f7e0028393017e17f400f83b511e63f4c3f34059800a0e4c05f85fd1fa601641da82491b8501662538a5309c217f4303800507263f4c3aa84d50bea007c00b83df07ca44ec23a83b71a520f2c86982fb040a3a8402c855d0bd2136427884e88bd340747f1821d20b101662fe85f507be075ca248e51031e17a4277866300b111d600280bf07c211d48e2885689ab001405f86970f6e1bf21acc7ad0f810c363d29312858f0d1c8f642af912a0abc1188235043a3fda157c2c7043e4e72133c817095905de1d791c0820302fc00b817681cb298c3d38a74805303dc1564025a53a0bf2002c5fd0bea0f84014801f002e181c1ef802501ca04041ac931f011a114c2a0854704ce4e94270872b0ea6080c1868475055e001495782fb09aa136653789e30e2e28e226ad01d1fc6088475c430d87221c9c1864475894e1cea133c10104ce0d6608080e50bfa17d41f083df06b241cc2d08395218e40440cd897086b302fc1ef80e507c20d649f190ca86b304042538a5301ca4e941ef83e50b420e546c190f5218e248c2708359028202fc1f083e314de160496c84d903be3cf2157c3b7017e17f407982af11a60ab41b3915b07950406507810108ea185474244758f1a0394080847520e6066c7ab447581ca02fc2fe83e1003e0f8c1ef88532195040607280bf07c20404072862f141e135405f85fd003e0f8c95b812108ea1bdc742464b87661d047e9462f817e0f841ef90ca89ab135407280bf07c2005c1ef80250196432a26ac0e5141e0f8c76083950b421e3405f85fd07c2007c01290c709b24adc083819d235111d605f85fd0bea198c37f41678d72034a072c0e50bfa17d433186030bea059c32586a682cf059c07280bf07c20f7c84690ab20f64284213864b1aea40f20b3c47501ca02fc33a84d50c5e059c742878d0bea005c10186338002067c032462f8f6e1be226ac4750c96135223ac67501ca129c52980bf08ea1bf43d087b70c661e3429387e088eb039430a4167934227fc33d8a0681cb17d400b89350d02180c2fa80e50d4e02fc00b802502ce11d498a862f01a61b6485590a11df21b7c50f89af0152253a36cc47502ce180c2fa80e50d4e18bc34086d90dc6298a36cc0bf214622ac36d89ae88eb059c1f083df0d02039405f8017004a1eb443686d920f2428c45589af137a2694358847513363bdc19780f7019d22ae12d903a8db321b407280bf0db240fc12d86e5135d1b6643683e107be1a0422a80e5017e1b644d7825f04b63b5c903832e90db1a0430185f501ca1a9c05f90ab2142298c370903c82cf0f7c1f0868108a2149c07284a714a6059c3d087e1817e0f841f18a6f144a26d42a785a709491e5e12f8259207918be00b83df004a4c5485880d31b0218bc78041678c0617d4353816714a51e2e33d8d588d0303946af416789aa059c85840e5802e009407280d30f16192c34085e88f17039400b802501a626d44918a25014e0afc76b40e5804a03941ca80bf07c247146d840e5802e17d41018001017e0f84014801f004a471419780f72232001490380e48d5702340954681889e04aa325c0bf0c0617d437f86fb0f6e1aaa319c9ff134219f4508462f84be26922f3c0030002096c6e744d786fa135a253c0bf0c5d0bee4fb8a750e6e291a082c00101cb4b9c5df40bf817e0414529864b0a92283a05fc2fb01ca041452985970362192c05f83e107be1bd42f3836b1a4a066c86342fb820a294c99880e5820a294c0728593017e18cc37991f081cb129c17d80e48bcb08cc10e82351cf10bee00f8025017e041452987bb258a4d4c1db85fd05f6041c09085f50bca108c3318e848bcb007c01280bf020a294c3dd92c526a60edc2fe82fb020e048432585f50bca152433145e587c20f7c43640e5803e009405f810514a61eec9629353076e0bec08383d301ca192a253c4a70c0617d400b802501a61aac2f280bf020a294c3dd864b07a6067c34045e5817e041452987bb0c9617f42fa812b1a921c02253c0bf020a037452943018f424ad217dc3e107c64682163cfe70446408a082c0bf0d9202fc17d87e1020a240c1638105004a005c06682fb0f42) (ReplayFast.packedGroup 6 0x158c00a802304b236640b3425b8ec618140f68da31bb2096c71e85f5046a38da12ec7a514e107a606a836b079607a42ff85f70cc6197c06a856b0eca15c40f78609068e1d5412e89b114e227cc39b8a4304be367426c425f86d607bc0f882b31396208c155425d83de07b46ee8da7043a37120f4c0d5023307bc0f6803309e2374a019c1ef03da00cc1f78d9a81ab03544b18015004600740f881f3072e0e0440780d312fa07bc0f68bf700720e5c33a87830f5a4e9400e880f0aee15b430285ff03de07c409082a90daa12aa06ac4df0bce12341ca839103320f244d881190cea18142ff85f70c12067c396825d048213bc42f81e9112a023448f85dd0e02035412f81e112ad09762fb86090e5a19d42ff801503da008c12e80cb011a198c38085650cf210144ee456593ca10160fb899a83d312341c885f70bce0f2426f839506d226c408c85ff080a17fc42f85f7033e19d400a87010bba07a42cc9243011a297c527891f03c224c20f4c5f70c121cb41a4819f0326066433a81e90926297c5278569126219e40ee9449131d07a62ff885f0bee005430481ed0046032c090808d11a6490c276856709661d64000825b11c211143e181e90a5a25fa246c5e709be046433a85f7002a07c400e860903e6008c1c085730aca06c42bb880f12fa034c246834b03321cb40cf808d041a490a2f3c9b109be0f2c1ca811914d619f40f681ef055e17fc42f85f70cc619d400a8023011a032c2488a2084bf19f433c8a1c84bb179c12f825d1f69179e766825b1db9137e0f681ef0209090653584df13bd046601c9103023209041e486050bee07bc0f682af0bce39ea120c39113be0f4c1a489b10c0a17dc0f781f103da07dc4f982411f6239847cc86a50de2082c4c6424183de07c40f682c10566297c4e582ab048239ac72f86f1045239a2120c1ef03da089c1208fa10de23e8a4bacdef12ea3fc41108e8a91c703cc1544119823217fc2fb891f132600e4881811913320f244d088e3136126967ad8f5f04523dc2471c19f03de07b40fb86570bba293c2e688e2933707bc0f6899b1f69195e0f781ed0cad26861c889de93373f6c1148fa49333247c0f781ed055e17fc2fb8993811a198a4c6c2ab1395137e38b8a34823300e408c903d22060e5400a80230212032c8c080150046042406591b3289e18142fb86a509be44940f6800103de261e4c38fe889bf07b400081ef1fd218142ff85f70c12264c4c684de932707bc7f481ed000207c4155898d8de2261e111903a926f088c76c41198072440c1ca8119002a008c08480cb0c0a17dc08d898d0d4a24dc3788ef703de08a4769493783de046c76981f105563bec14689c703c224da08cc0150046042406589870232263608d8ef8930f18142fb86a5289e1eec9f84119802a008c08480cb02323b6a4bec015003a008c0d880cb101d00be0f881f3072637a4017838092f30edc1cb910292eb08cc10e8e7c81270e4c00a81f103da008c0498de892e3164c958496b82c246fa4b3c6050bee43441cf86a31bd124c64ab867912610c7e28d851d0e6a058418f496383621d8c1d191028233254405189b0821f1b1c3cf410b8216043c72b81191d75256ea4f8aa7155e19dc55949558d421ef24a7c7ef05f5135e39f8e9486fb000c1be84d704f61bcc3a440cd8032003c06649438b7a1054399493f876e4da22abc4790aae133249ac0f511a524be1e080f303a5249e2e383c5111a1efc23190fe8eff1b4c8e446198c321dfa487c3950b2e493c48790c692471d2c3a2860a921f479400288a0920b0edca1c4903882a520a479c5b90f660ee43bf46cf87d211da365c59726a909d636786cb0c1509be13782750701239e18b83131fe50c567c183151ef123864d481f713ad233604580870055001604a8047000922ce87186db86c60722323cd372896124230cc647224619ac36d403b8c32131401d46498cd6192430548b1896216a428048af8b26176a456c16f02f202ea234c5c308d21b2c25546298096369420486290959001600290e48e8f00143a348ab800a379a44ac00528dd21b60028d7290af00147cf4853800a4b520a2c0050289205e002937c8fc300149bc46cd800a1b3235ec0050d791f06002905c82d300140b447bf800a383a07fc00501fd1d2600287488f0300143c0478d800a4c023a0c0051a5d1cee00291388d0b00143424721800a1c820a6c00502991cae00292ea8e4b00146964703800a238237cc00523551b7e00287248db700148b2460b800a182a015c00500551b663de8b38880b011403684410842148c20784048d03076c5634669800a06540228fc48c6f12c4317c5872659185602284028c1b3f2419d82128c0f442468a46038d5a477427545fd8bfa180c6008677180d180e33e867918e117f663a8c0b0cf63202064c0c9294917d630d85e684b3000c12c8d8d1a8a097c6eb45e98c8a45ea2f3c6f70d4913c66d782231b1903260648dce87df08d41f744e98bce387212cc00304b213a46cf425984b609646a944e180060df41b5827b0a66135a1f7c21d1b7903260648e19000635aa0f2c00306fa15d41b585630ec6123c60940c9800a38bc001876906fa1d9c1b580c903de191430586651a7a480430f86f504fa13846e78df7000a158c2ba848d0ece1da40f7860b0c1a22b470e8e271c56)))) (q (q (ReplayFast.packedGroup 6 0x15740eb40238b2e175a00ac09100460052048c01509be007201dc2331cfd00562fb81ef0c1207b400e83931bd219d401c87c3002a0f4c1a5825d0e5a00ec4ba8891048100ee0cf85dc802b007412a81ef03da00541528e8d03323d840f781ed1d1a0a941808ff51f7217fc2fb866310be108c2278447205e412c81b803b0c7a21348c2809103263e124cdc3af21d91f962a2812c83e307c40f687e5003908ae1158ffd1f8208847494999a1ae0f7a4cac581253a350a4c9c2cb0f89263e3eb85788a6f12cc29b851e931b013427749898fde484a4c1c59f095910f632a807f0879230646081d683f71dec0fd497f85ae30ea4bec041031a00ac09b851e92f31804353421b88d6086a25ac4b52299259e33e926492cb0e8c6e4496386921d5a36dc1d503a6157436d495d836a1cac92a4957a29e124248fc1410379019603280008f2f1e5c76b46bf875e247a0dfc1bf0d7d1f861dd87e092a3268c829494b804e259a458c529116109be001826e8e7f10b439f4895856e22521efc7a707bd043e1e1810e929316cc967429d8c420a72232c68d08c90bf63d482fc85c30e14170435786ae4f02498c1b321b924ae1cb9086923f0adc91e4909870a504a3f0d3d50fc123fe1e1934a91cf16bc86041fd82aa07f214bc3a7052d23861c68d64912b0e347094823811a151c22d4619881e3eec0db81b5083e02ec01583ff230517d62df837d872e0ee40554359896614e4481431982c2240a055c7ad0c320d62019c3a10d424a6200ac9b1002a009e26f8022802b00cc4d880ab0726005401389cb24ea0ed41be85f4815700cc4d8839301560c644e482c5121100ce01989b089bf0e8426f41f381823d4a019c3931bd219d401c889510461bdc0f781f103e607b401984d989b20e02411c39310460f441d989f30bfe17dc0f781ed04160c047d386630466023473f48958726008c05588238572247a3e1c1f103e61d941dc83808f071d8ca1b475987860e02391c3b9236d02ae30285f703e207b413d80ab1bd11ba62a491748caf0b2ca2c45e791a21cca2b4c5490bb90c060f7865706023fd411190508603087411a9018804717fc2fb81ef03da008c32f830109b30f1c15743018ec600be017801c80470e5c1e8856925160ee41cb802309b20c042f3899512ba077495a8a588bcf0ee41d986050bfe1b544f981ef13961ac4105901a8ad30e5c01184d91306252c30285ff0bee18240ee85688603297c18087a10f4e4c745384569a56a292a180c301149d008e01186050bee1c8a011c023123d137e34b8de8804715a4084802309b2137c37485e712911ba63db8f1889bf15a426c84df12c61ba41da83b9074a168c1cb85f70c12077c4ca8965130616ac35887a7057a071c35a910d0cea1cc425646e982120ed4a1986050bfe0ee436a85f70c12271c4bf8a4b14b2036415e86b11e4d17d61da802e8bcf07840ef892a8aef16ac040456d8a7a45d22b4c7b909be15962ca92a124e113c629f90cc89bf25440ed898909b306cc3b18978894f064c0cf851e891b1ba49ab41199bd234f408c44058f4a306218cc39303de0bec1da8de9005e3ddc08c429382c21402144c293051e3fa206dc5ab0f2103562d18e48803b00741a5860901aa0ee41d985ff0eaa036c00e83b506c607cc0f683050512101218ac48d06320c547be43198632239c7f3448da04e239c7c1440583de07b44e5820b1f323fcc7f38317046e3de40c68e70851303541da828913950976535825d149d036e06d80d4854b07bc0f68fb9293640a206dc3b313e5007606a83b5076617dc30481ed01b600743b5872d054a26744e889bf05660fbe0fb8fb4854b007406a80db076a272c2fb86090ed61cb40f7820b1fe20a2615989b084bf435c01a82890f2107a63d1882e803b035400e83b7131100760f4891f01aa07a412f83b5003a008c1db810701b6036415c85f70c123ca40ed87310d72254212fc0d5076a272a12dc1f705663ee20f4c0d506c607a49a38a6a83d3293c0ee85f70c1229ac4a885a30d721cc40f484ac84b3091c8c44167854a49aa06dc71301b6002c06a83b706c6059c25685a31b6d059e38980db001603541db8989149e077c48f816703d318142fb8d35263e1edc35340db81aa26c406d944f14d6036c1dc83b3076a0edc4c481ad13e60e343af82410c1217fc3aa8713074a07bc00e802713be29c44e582cb048e50f412c880704ba293c0f4818b1486058c39b88c91ef60a2c7c141e98b320dcc1b884b3094e16d424340db87720ecc1da83b701b6297c535838d131227cc0d689df14e2272c16587a30b6605da06dc3b707720ecc1da81e904820e941b9837101b629ac4c4825f149e27cc12d8a7084bf1eec4438d4f262216dc269848884b70ee412e838d04820ed40d689df1396091c12cc75f074a0dcc1b882cb108e23fc60c840f1485036e0f480db04821c4c30285ff0bee182444a8259149e129c53586090bfe1d54510867d215e29c44f987371485096612086b91a8107a612085910b3a36da0b3c1dd12a1036e1208d7d048218242ff875514d61d7c1c68a210b1619f485789df14e226244f989cb035a0b2c39b8247006a290c47285390eee0c343d080db149d035606a876306d60f4430281670bea04620b3c0d50ec607a42fb86090e5a26c41b583d104b609043d080c90aea) (ReplayFast.packedGroup 6 0x5840a0814303420d2c4f0400b919a4fc44bd89d30b5e2334018818900160c0c14989fd128214ac2cb86df13b90a4e4bd89d30b5e00c40c483d707ba26cc0d6893310ce21ac43d88750526165c36f8a9712de050429584cc852700c40c483dd07b224f4496852b05264792499c8cd07ae0f6c23b84790cfa0284928893328b624b24d9c97b13a623341eb83db139e219c23b84790cea19f4050925112660e4c4ced14526a50c0e1eb83db144e256492886df0142264423c81ad139e219a005c9d3119a00c40c485950016149c29583028017002c38981f90cea16bc01883d707ba0f641ed84cb10e221dc43d89cf108614040d6847702c247944b9497b919a00c42c293f1144523363088a45119a254c4bd85af0ec21eec3dc87a1006206ac2c4899d139e22ac4fa88e511ee29b453081e91096273442889b2919b1ecc0dc85970dbe2a5c0a08a7313a6233401889df0b0e1d7c0c483d707ba0f6c506898b0a5606b44d749df8f7229b24eec03107ae0f741ec8a97072a050492684cd10e221ec4e784ff035a1cdc4b649d78ebe1cd44dc49d38c2229124e7c3dd07b61d842d7883c806300c451b89cf14e527469f88a2a939f164414f49b987ba0f644dc497b8f6629ca018c03112631ae451b40318062254a466c6110b5e16cc4a386df12f520062db85d88063273c3c38a37119a16442a2803103561d841ee83db0f421ee43dd8a6d0b1e0e3c40088ef239624c24e7c61123ca4a4c0b08a37148a27d468f85af0a0e1e843e688f91831272e3b085af129527262c2832388f20c8c26649c787ae0f6c052858d08f1184629f8610921f1ae450b46118b6a008c30848cd919a262a480c3d707b6162c97093128c23243c48085b5239617644a981db0536271c3088d291321248e69489728c231e8c6948610921f2404687895f03b634a44cb49018b6a472c480890f1a1e28ac4af89230bb229da491d2ef1245243e2ee87bb0f66299a480c9010bba1eec53049018b6a472c48789c9139624022ecc5950f7217624e5d1cb139624843ee93470bba25cc4c887a11245272e3b085b3115623dc40383b10b6616d48ba85dd0abe1e843c793570e6a1abc28f928100b924064e4876107ae0f741ed894112021f749a3892d12b216cc33b9202939306ac0d689010fba24b2487c57b0bb21ee448789590b1a289a4e3c1db1a5226124a5c3dd07b2252a4e2c52723950c2e44684a10615270e3d093f08a6f16d429b49c188c6457c25981b7036a27040bd841f258127060f8802707fe13aa4dfc3d707ba350c38b9194937b14ac52249b9915648b24dac27114d926c62018401001e51fa4d7d19b099926a61eb83dd07b6161429584770646132a4d0c1470c1526763b083dd07b616bc93d8c188c230f5c1ed89730c2224b24aec4150bc5169e2af89028313062449087dd0b4d252e455887d0a01246e476884308fd1d3638987770cea1d320c4c91b031124e619384cc83134d1c5368109127206ac1c785a70b7626742a485dd25ea46d43d087bb0abe15844a5895d0b5e29844918a19031247d496c91b923b526762d385bb0a8628da4bec7bb26a5169e2d3898a9273169c4c586df12a5248e1eb83db0c21169e2d385950dd1141e1ee83d90e6e141a412c415104a4b62466c5b314e5169e2a4829b14da15248e585b7124623342d3891b0ebe15240d683dd07b6175c2a1857b0b2e20f43fb897d11ca23dc4ce8389071e24ec4a6895f141620bc49c499d929635bc519491b8a92343a2d3c5490bba1ecc2a485a70bae15842af85b10b661774524841523ea4b642f1851d01ee05f490c48cd924615242db91750a8617742bd8597123616cc46687b312bb28ac1c783d714ce2574494491b8ebe06b41eb83dd07b620f443388e512fa246c8fb894c92370e3c0ed8d6f123525f650b8941071e252a4aec0a51c15252e3af83dd07b6161c41e88e5126329846b78a22924f1d3c2904125811a0492491c54925dd243e2c7858b1281241633b8d84919b1ecc4af46118cee1842462c7b30bb1156e93c855a915b1c4c0054295874e082c15c829491570f6c1ee87f690bf1bb4462935690af32bc2978cda90a701cc4424797a42a1e5a426c14707c5205e63e8cdd0e2e34023e1c39512091f061d191fe81570ee41cb859f01551efe1cf81c88f1b161c1a2878185964c223a3c5b707e1005600a897c8e8300544ae40ab802a02aa1bec01506f917d600a85f48c33005430c4005802a001239ec01511991cee00a88ac8c9300543244275802a09d2395c01512451c8600a89268dbf00544874669802a19a21f1c01507c502ee00a80ba8d9b00543a346bd802a22aa342c015283118f600a88568c1700544294145802a0512304c015102d181600a86cc8bff005435e45f7802a1f0226fc015126105a600a8168889f00543df40ff802a03fa180c0150f190a9600a874084bb00546aa41f1802a1cea0f7c0150d0907b600a8720829b00540a64119802a1caa049c0150f0100be00a86de805700543054027802a00aa00ec73d0bc100560f781ed02320abc00a86050bee024c017801d03e237a406080270dee1a8a017c36306d600ba049c09303de07b408c82af002a00741c9894b0dee37a2049c119003a07bc0f682af0bfe17dc049865e823300542ff801d0726046400a83c7005d090632a8fae8123)) (q (ReplayFast.packedGroup 6 0x6b42d688ab1136173c3d48a6103930ee43d8912a835f34a44c540918b860df2018c953031200c41498091035e09c449085a907ae0f741ec8141029e054c0a3847f142e1334438887b0a02058430481df12e506be0188293012209c40a08153222602841688a36812306240e4949d0d720244291875f05de148c51185a9293a02843af83d707ba0f641ed847910ce21ac420887b107a21d444d88b1035a132c2e781610e261c5c3d0832d035e25a2177c5a901420f5c1ee83d907b6285c23c886710f620f428081ad02c216220e4c0910a461d7c1eb83dd07b605040a98151039202842ad85a905de285c23c8867108220f444d81ad0b9e141c4bb42ef8ab616a41ca85230ebe0f5c1ee83d9099a18a4438832706a60d7c43d889b17c622c42e783d70a460f7426688790fa61e8492682d113de275418b82ee8ab7002c51882d1143507260a88153028202443af800b1242072450d8a1713aa16a42ad86290f4206b4a1d897283930e540a881530282148c00583d707ba072451889db099a156c38b88750f4223ac69c8779135a19d44ce41c98392077c4c541c9829e1eaa048c00b07ae0f741ec8925144e29542d4857f0d9605040a98a3b099a0b4443880a1014e21ec4db8501073e05840ef81c901222642365d49d001629542bf85a907ae0f741ec83db014211e4433887b0a0205840ef832d13210a4e35c82928a47002c2c0858b14350d6e0b7817907c50a4e018829306b6444c1388187015a051c29186db12ed148e13891130282028429182d112e5148e1389113015a061c4d0447f8016244c518858514350d6e005835b0af615342a88cc321ea22b452a435b80160f5c1ee83d9119a05040a7814706b6264452a8a3b0d96218c266888d13f221c453b887b0e6e2f8a1adc8cd028e053c0a083d707ba0f6c3af835b099a21c443b887b1086148c05080bd121625cc23f8960921702b436dc6cb028a234a291c151028e053c00586db1302276c291855b031e1e8493b46db828e053c1ec88b102c2262c291c6cb0db50d6e0058a3112ee1b2c431888d13e2148c51f873706b52336a4e80b7015a262c0a2832c852700c4149890f14da242c48983d707ba444c138843b0282213426688cd10e1243e018890b12260a4c1eb83db1476243c88982710876028442688cd10ce11e2466c5b1035a0f741ec83db10f620f44668500922715f42bf8a16919b0f5c1ec88cc92170a4c2d881ad00160f5c1ee83d907b629545188a1b222609c421d8585109a0504266887110f620f428088cd9bda073c0398d5c852716c40d683dd07b61d7c14990f5134615ec41e89b91296239439a816102c60b1c6f289ef1c12267a149c76b0ebe16c40d688ad1986252c0b188cd05262782466cb6313e122b60058a310526276a018d31f00611b2e07686ca90c74dd40c286cb81ce009a018c0310d721b2c43187ff12ed218e0c486cb10c644145aa88ad0b520a4c38b86ad1c4522b63d5896890c726443ffcb550f570edc2fb46cb831229b40d685a9220a077c489829312151a561e080ff03a5156e2c389be85271d7c1eb83dd07b6161c38b855a8063002c14987a10d2a00c42d487a1262a0f5c35c8271222605042458df11bea1b2a149c3d707ba1ae41388141031216a41498a368d9728dc314c3d707ba0f6c2be89ae852715f41494611828a48820c2c0ed03090d6e2d483dd07b22f8c4dc87cd06b61eaa282c50522991626196897681230edc048452394761e9451f45078f4250ea23fc67d08fd141625b844e89ff166c1be44c18b8e02aa21dc3a30b4618a406a804f09ce10243128964887301b4a3f8522865b0edc0488a96860715f41eb83dd222652744c881410f4a0a4e266832d0b9d06260058a5080fb48848898271000a2232018cb391231002e308800b00fa00c4524934d128d00c6149807d00162334018818912be165c9288a97014205044e882d187ae0f741ed89c883134d34167807d119a00c40c4893d12b24fc43a18941129a19dc4d48717059a24ea149c07d0016233401881890a4e0a4c2958a130d9624f2149c07d001623343088a490d96251a03ec0310c22062403e8a03137a01f4005861114920b44018858907ae0f7449c829285a300c43088143059a2762149c07d0c22002c524818914060f5c1ec886508721d0c32a8a4080fb002c03e829305a216c4181816313f60ecc0b080310b1206ac4668349249a2b241b28a7713ae0cea181c0310b1206ac1eb83dd07b214044a5887d0ebe0c9c53b88ad09950b462d880310b1206ac1eb83dd07b20b3c479873509fe26e443e875f064e1334166814313cd0a4e01881890a56283203ec8cd03120a4c4b7807d0a4e1772149c03100162334295807d132e0b3c4c893f10e8625cc4c2867713521c5c166896880fb002c4668031076e01f49f887dd26c628ac49489e9014a271c3ff905480fb00c41ec91e502c216ec2c4818907ae0f74479830b0e6a141443e8327099a233401884c103120f5c1ec85db20e2164c0dd92271dd9002e01883d707ba1d844e985af001606ac2c489cf10e201f4149852b139626e426684cb02c21cdc0a081430e2647944b682d112d10a4e2d78761115621f40c4896f23ca0584283929313d501f60c481cd006e002c4e980310b1206ac4e7887110c60f5c1ee83d90a5610ec4e584cd00fa) (q (ReplayFast.packedGroup 6 0x7e0e082cd003d07068dc81c08c1339441e94589a4b64fca0e0c5890382164c94a801f0c120b361668af68c1316240e08593036616ec1db91e5264a18a40b686090bea032423191cb0af2151425f93390a221d1a2fac54925e9070600f8af703820b342c487bb003e06e457b83b728b6347c9b180d10f861c2c3568efc8383007c57b81c1059b076c5ee41c199e62bdc2c488a101ae007c0dc81c10c1233e4663835118ad07061db85bb15ee1ecc47982cd11ba347c382870b0bba39449c5839301a21f0c77e401f8b12007c0e08b81016b1ed4928927106622d5486880b523de051c01385930b6e472c37481690e6606740cd866500f2398a0e0cb810b12007c8dc934d0d721ed419886090e1649c40a3814f072a0cc492887b50b2e1ae40d883b50b6e05a43749227019219940e080cf049e02641c085790e1e12fa0e0c6b90d5a1f1c467904f205a06740cc8889006e10c48f0401f8b12007c4318629170249c40a392510f6a1ae42c985b7253e118c37486090e22032428881c0803f162442c88631702162400f8af724a2028494f85f519f233cc2d98cc70cee020462b48638dbe2e0242cd34d1701134638984d08b1333b457b81df17ba46e42c442838eca171c25a82828fa70e543e945898b1233b241ec84b0fe747ac42c458995ee07845c08af703be2f7457b81df107a218c3f987ff0b122bda3e9d0ef0fa64dd2431c3b710c61ef48954863876e171c910932502da218c433c0c52235218e57b85070b13315c2c48cc6907b17dc5ee4825a212350a390c5a10eca1c82385cc7b0e2e336a006c76508c600242e1870b0af1002e006800a8fe71d0c2ad47d983be2f723e9c55d1b551f0e3e180a7014a2c9a3e1cc1501462d9a2fbc3b70e9a17da3c8c15103491d360a780c32939032e06586ca8bdb04fc01345e78bce3542005c00b0bd90036005800c8db7134c8a64325876a0e4c12483250f8d1b2e6a792e322851af61c8927488fb19dc23e46298f664fc21a8c6b1069b19dc15e88830dd60d441a690e68c230ad412388e08c1333cc3d18cf88beb2f845ed8bc717461e8c2c5941e8b8303fc46b459d85963e722c4c8731849156e3d28cf88a471d343ba45078f5233ca282c7a519ed132e15f8c24898f0ae415f8bfa817f0f143b181b3072e02fc3d688dd013647e43ec447fa6c2084c03a88d288f33ea41c043dd8b463a6a1edc593107d0f661db87630b8a1f0c3e090e286ab1ecc89743318f760f320c4c3e30661002e005818903c207744c587dd12410bbe1cb87ad0bc100c629d803085070ff41ff82750a0a48a2018c5991381002e005803114a1054e259894308c64f64002916c8063254c01882830a46054c1aa8a6d03be0bbc4c5435582a629b4141803106aa28da1ebc64106a70d4c32f43558a46168c88c8a970a4e14bc5068921011a4c7c426843b054b106c229426b8ec606c42d184630af212ec25c83a3082a107420f82a504d6031406a911702a2188c39840c5816a031401343538c3a186c4b24303883e520a141c153261e29b20a9c03107b21ae426585cd0b9616043af83d707ba0f6c0a9847f0cee156c141883d10ce11e4050850685070c0c2e585cd0ab6160423f867502a611b40d686b906aa29cc0d686b90b9a0a0c02580b306a618444bb43538b0217341a987751a86131c4f081511ad90d564d389bb12c214a470a89aa8607172c2e6855b0b0211fc33b875f0a4e0f5c1ee83db0b12028423c8867108620f41aa87750e26449c53983d71c0e0c0c0a88d69098e1ec45194303860628da2c4c5cb0b9a156c2c0847f0cee054c283c7f3247e141c18187f3134e2044519455b8b0211fc33a815308da1d7c1eb83dd07b62394476883d108606b423c80a10fe648fc28382830b12156c4bb458987ae1dac4f087170d5a380a141c7f3244a0a0a283ca3f13d2141c4dd4283a47e1fcc0d685810506156c4b089690a0f0e7c99485068ab70f149b7852285071fcc4d38977073e0a0c91081c30496053c0a2450787ae0f7438b8d4323261342265c52314e6385426585ad1315132e70a8a370b021d7c1eb83dd07b6262c51181ad0b42441441e8a9713c221c426543d980620f642834523948a14a451b4507948a14a449844cb82821c5c268447f87ae0f741ed8477108623b41aa877687b31ae40188a371a521e942d585810ebe149c1eb83dd07b611fc1ec8151149a441491f80a1069606940d4817b007e009c05984cb035a20f40ef886708f22442265c3d71246259c4b0447f8a4e132c1ecc47f0f4a16ac2c0875f07ba0f6c41e83d889970544526923f07c605ec04181a288ff06b44c543d991ca0c0e6a189e085271e3c3c887350d5e20920d7c2471335054e33e8900806300c44a982930312054c5228303035e077c49043038f4a0c0c2c083db07ba16ac3b081ad107a22642e743038b020f5c1ed931f0606527405080bd016e0f62181d31f0b020f5c1ed83030142011c05e83d9815a1af44b989610cfa246c1864303a23216742d587dd060625da0a9c953136a00c452282930ec206242d5814112a6054c6948a37131606b4314437d82c22522168c0d50b464f144b242938062254c14982d114da29cc1afc5a30be90c5e050932a85df17049b883b7222609c400281d685a300c452240918b460242149ca4514e606242c0875f035e) (ReplayFast.packedGroup 6 0x42aa4a1c6dd0dca428a4a0d25f013d139613f936125b6084c9b984e484533a0c73a82291d4924f6140862704f515c62b8942f070115d62ba92d90191240e2a089028ef34ccc3bc493b886e10c474b441988320c0249cc451008a1162499c92102d124c65b0852f16ed24b6003800083eb07d45f84929a41a027a492c42720ed22fe02288be924712642874921836a4f0a48dc045009e068a3acc76504921d62489c39f004e030c4894919873e030c37c8913829e072a488c0070c3e398a487c8bd0a4924060bd817112011a2e345920f12c907d60fa8bd49217106c22b49018186444a470c55f22dd1a365788b090e2e2b1a015c69f0d1a00aa46dd403229e115a309d3670c263c7c83848c189e6520a458c56122911d2e27985248d8f37aca41469d816611f60bd847c818702cc06146518afa15fc66043bf8afa15fc5e2410f8a8238c2049c3bf03ba043c0498a8c87cb4b6c9b983e4877f34a454f810f83be07846948b1b0127024c08787a12589043e04985c9021e4b1442883bf10a2282c3e383b50e9a09240d8827122261e0c0a3818f033a4d2405980270787107c29043bfa2d21ef20fac7171769043e0fa83dd1612024c0fa810f1616024c505839f03ea071c694810f15e2358454f83bf11ca350c56343bf876221443e383b50492201486b8d1526ae1cd435791c905f6370c06b865103a20584290819d238a2a5a0facd290126043c12481df141621441ee8bf1119a077c1cf81c717aa16ac0ef8bb5177a1c5c6a18389132a239447585270a5e435c41581f5006d043e12485bf07861b1c08783bf0e96370a0fac74d073e0eac165878f0e6a38c40fa90c70386157c2ae80b30a3e11f60b8802683eb0e7c0a0814705e2009c0fa815b816609ea049c0930b9a1e841cf8d290d721d34926847d02b622b42d182710d6a178498a918f26ee0f4c34e8215033a066432f8e66915b2c243d48b0282b734a4049847d073e1e84926874d0d7217340ef815b0f7e168c138911316be17840a380b3282e0f4c013819d0332063c290807305fd1efe5f887a917d512be2578bef0f522fd2257c7a50f4e2fb223ec3dd10220c5c0ef831996161e94584431797e61e945f84093873e1ae43a684af062e2b0435c831715e211f45af8317161634a418b8a9f075a1d3423e8271028e444c059802702f61ae4868843b16be0f742d693b316060f7c47e841f1092173c293928f0632520c290873d069212e4049875488fb0c5c56083170d722bc418b8b09062e2b1c18b87bf115a2c2c6a188ef11ca20cc1c48d29062e2a7c1d685ad21a226545738b030a4e0aec18c888306860d243578ad308fa0f92456cac71612350c472899916051efe35c831715e22b046948317153e0eb440887be9017150414947bf96162b1c4568b0886331d143a68d29101621248b88037063202cc2e5474582e2051c0d243198e9a52743df81470abe15842e5824b2292035c18c81d0862f0c5c0adc15b116e0e7c257d0f50d6a05441a58a4d247e157c2ae80b3004e05ec0d0806d0a4a1c9c650431783be434469486b90e9a0c5c889843b07ba2d7c0598bcd0d72077c5ea81df17d609c40a3802703be12bc5d345cb8a8222c2257c271028e0af42bf81df17e616ac35883df11f623f43e78849083e1bb42e791710ca6149c01b873d08ad0c5e0ef8d29062e2fc223ec7350b390c5e0ef90d11a522f3435c81df1a522f540ef8d29174e077c6948bb51182204486886b91986077c69483891a8623b44218beb057a220c6bc86af0ca612bc2aa85530b9611f418b862e895f34a40ef90d10d72330c460881117d6350c477884911da210c1c485bf132a45c42938037082a1d1405080b31c1611f41f3845d08ae12bc9c6873c8e8b0f943a285bf077e0ee43b2839f036252743df92470abe4bec1c091a52905235e37c83809183077c6948bf103be34a446688c1174d23360ef8bf291831ae40ef8d2917aa077c6948bb51a520ebc45648b1804e1cf446d48ad8b56350c4ca88e50a4e14bc86b8293006d22ae4558b0d0f522c1a455c7a50f4e2c1243cc3b7206521de105886385761ac485f83de8fb3007c3dc8af70e0a1fd46764705803e0e5c57b85a30e0a43d488c827101420504431936b249a19d43ec87191d3647c4263887703be31e4611930d193121de5dc8b99261a2eba3ecc01f15ee1c1443185650fb121d61e985b7033a17623ecc7d9167121c66d88097070221ae17c924712ca17cc4bc4863803e1ee43828af70fb233b23e1ccf30f4e33e2382c01f0b461d8c1db84df952e061c2e291e709bd13469d79310899713444b240f980361082061c0c3004d024e3208456803f33dc00f8af709961c1400f8af707264aec7e987c3076a25f4049886b0236047407c886303b60b145ed40f9876a25f41c987c71416092495d8fd30eae16ec45091e51ca2512407c818f1c9e0514063804b0b1213bc3858eb890d70b1442c40938f8e282c35c927101261c2c3568199022a04740818e5a90b333d49428c9a8e0b2bdc00f84cb19da1c1457b87c323722162431c2c516fd1f0e00f87c315ed21660ef81e116291fd60f08b808f870ae462b470599da1d343d587d915ed0cce199870d27ad03fe1e08249073e1d34314869501fe05149c090e28c5305b40a388c0803f007c67b42cd8be61fd20e0c0690315)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x316c1c28c9f059628ec4168819257d05fe1de818503a605fc093429799fa30a414b928b0f420e5c8d48fd314160b044c18c7d03ee327c1d58a0b18fa0b2c1c2876106860ed43ee80f717ca207c78981ad039e51647ba8ced032605c40bd81230ce202ec1228ccb0cf64cf24c1cf8d1a05207e8f7913d02450a5e6148c5b103e0d2c1e987a1072e0f2c1db921d0c2e340c64f8be5052e43a49ac481f9852316c63e87dd070a29141a48f8d048e0adc1a18397148e0b2c105881f052e2fa43f58a3309ca36b240fc1f7070a207c440882904c60bb433a867b0e26260c6654a47948a0d2464f4a45872e185c7e983cb07a60edc3d08c2918b6091c68186b118fa0e145204a43811a151c0d44a418ec22f9464f81ad26ae0ec499f4a3f937a23da51ec38b26bd28e662f820b194502fe05f888c82ff05fc05d475d84a63f3c434472b87fe123a234c463124216f489687330c92107c51c40578b7e167c3b1846324521ccc4908469083e02ec24987db04ea1cac25c80570eb928ee0fb82ea947302ec31d404d8746168c990804c944f1504229467f944e022433f4a37811a37523fed26b02861ff251ac1f1034528ce9f487571bb528c6124895087c309241f04a2d8246092c078802694570924880827b2816048a190c5b3075e058c39b9451064223ec1ae928c945303dca354a278fc624d41b7816d02e6051408c92e88cff24d407a816d02e6046409143e187c20f0433f4a25873e288e392874d017a070c1258147004e28860788122943f020c0134a1d814248fa50dc0f1288d286650a8b86942f05240aa8026942b444c138884d1427020c8d34a118b4643d498793151d6e34d2125c24b25d1217e35882bd10bd239e12388e6941f0e3c24a4415882a47142b64a0d983243644644a098232455c0954a07a62e4c4a501c511097d162e3588494851f0b2ca2a828f0da104362c5867706a2043494b4a0190a612aa4ffc7bb28b527f637e86ff1b22471240acfbd0f361c022a6c0a70cf6153440a4081810215362a692968a7b14f479249fb8a3a148425c91bb27411ca61d084ad0e524fca17bc2f727e527e683c909b08663a9226bce990ede135a4fbc45b0c86114a1a6c6af0699264e1c4899293eb19e417e91eb13d927ce127802693e32a443d38a8a93a327445c845598ab2140a32cc3970b364dac2f0868f0d061c7c32c802e8ab72e3c3d28b908a0b156c2828cfa868f0d1c7e544ff8b8613fa119c2331fad27be5f583df174d137e3b185a309bd04c665283df156d002e098800a93db0b0413246c38d821bfa33fc0f3279224ba042c0f101090c96497867f0ad603cc1e081b3119e44d419280750d861f9a4f5cc19177927a60fb82c10cf23ec24f3c5c92855279616081f71f610216042812893832a8c3d38a9c937f26fc4e049e398661e9461849e1973a19f45f649df81d203bc01349dd99064c4c60449db83ee2e7a4ecc0f70d924d72170c82911020b04170908293af049c094803f01a52756422881b2635274e15b899a908b15fc4248845265d27463d38b8a85270eac1494973841607dc7d346978a5e26520f6c7630b7a25cc383857903da17fc20e8dea8a631edc1cb85310d2e0a04737827c939f16f420a92d91c6a47142b780d726161d2a4e6c67b24fd272e33e8d0a9393077c54849c78fba2faa4e0cd090f5234324dfc7a70f4a341a4dec3af0ec251824ddc0a7014a2cb232cc5ff0cb126e61b7885a936f1d0c5f949b58e862e424d6cb0d26262ad2146c7dd174d0a2e1c789ac85130a2c1448f21051a3c6a4d9d03b135f401c1129064935b0e24588490f9ba2048a3b4c6770cf62e820a6c763121e11ac2cd81b10ed2107420f802f0299196632c86fe9357035c9d4428ba07e40241458f4292f71e8ca334539836a51020a9c53902a50d463d183508313004c0c446498a221922487c1b128850a0e0d982828f230d2c3c843d98fba0f6225ac767096915de3d385768dd3165c3744439888210e21f6c10912f50c7e1d5831e807b0ebc01e43eb81262a9a1cec5bd121d0b463b089aa83db0e740f685e0829b0534168400b87da0fac005498d8172027c003898c9357091c0b348b38cf622ca0b3c38b03560b2c0b348b3856e1baa458cc2f0cee30d2103cae515d61ac455c40d5a1c60dbc45888b2809b081c026804901a925ce2de8973251119268e7864893530ed412483032906251c33846f384921bcc6e14979807225e492a41d984fe0764a4149978756265a4d3d04b202608747eb49a18a3605f48fd499f89ca16f46bd84e3065214924cecb0b0f4e2c0a4c0c981000126660228408932f0ebc55b48d78f32235a0ecc27f03b11da63b493d29323001c68d827c89d716641fe84ea93171b94858498797d61e9c5f9498598ca1e9463149538ece0c0483a490392a61482335c47d120518fe335863f0de21b524c0cfeb130d25fe1728f628de70814379827c92ab1a644aa497b807234444bcc6751a6525de0f881a892e71d8c2cd915e924f05f4493475d8eca1d724b7c2c5057231824b6c4b31b8125a62ae921a92cf0dd409f86f892c308b47f4495f88b2114c30f918a8ccf17cc3334959869650124a9c4b90ea900c62de80308307060c4bf494fa80e0a024a6c24907264b3488a494b8bde3eaa2b8c5730ae1251e250894e928747444a190a10dc2) (ReplayFast.packedGroup 6 0xdde1bb834b07220fac183cfd307a60c1c1e543eb973e0d2c30b898717e60ebc1fe8bea86ef0d2c04984af15d60ddc30b87bf143e0fac48281e111da2a4c40c8a3c86ef2bac1bb89c10f4e078458f437795d60ddc0f08d6115261e2c55144afa47e028425786b501262fc45cf87f310e62a72306c60d26251b0e58689ad0ebe18361c6867d059114960ef8a8c813b293404e808901061832183c36d06de0c1c29286c3050112be3d0834b0d6a474c25743eb94f62c3c4398b1c86ef2c3c58f8b19075e0ff202bca6506ee07740ef805707d62db41a58b1115cd0fae0ef81dd149a0fac6f28b27013a03c40758a7087d74414546405783be07748fe805716da0d2c35a8b1107d5015e02b834b0b924d3a02bc057220a077c74743eb95ca2ba454283eb143a1fca593c129024e020c05d4b1399c614bc65c4b11949a054491f80ad016e0f8c23e808303411e9665487a5194d0dde3e98b11179a0d2c526839106ee2c4a52cc53b02b22962589c34b0b9247f49a7805787220d2c3b180568f971f2c17e4b11979a441452b4aeba90a2a7252bd473153d287e55081e1163914360448a1e86ef37941e5836f013a0224041802701764ba2182c54114ad015e2318a4d0b3e015c07880eb0176009c50b848f011201440d081a9060a0ddc2864a5794ae0234355812914f300140d347f3848e0adc3f982fc85932394476803510320b2470282688c1b1b0c30640f5998214bc65540318b7a03d41bf803094ef339c2978cbc94eb030435581f294e7160c2be8b1294e302240134a6f8cf20e342c54a6d8182027a535c38b0cf602a44ea41af8d6206ba234c5830afa2dd202bc5bd0ec6167c02b846894d316f45a84a6781821aaa532ca611871298e3d4854e94c31f4c5d381dd03be2cf456089a314b9297e2c0802494bb434c1b6834b247529669ee90f094af15046f04a55974e077459e4a538b0615f459b4a51983230f2527cb3d03c22b02525c0bb025527762fd93fc93a71ea464149358d62091c4e947e393ba31ca3e9c7dd273e2b1c9cf87e30bee1f4a427c73718d91f4e3e9939f158d1c3e38782da8fa74e7c3e987e383c22d2a3e9d39f0ffe1f4c1ca887928be11fc082832d832606641964721872a213c39046ed990a1e9c63f46c1990a1e94641460b855e44f4739409b911a171c1e28d97013643246c441bb83763daa2ffc2bb0caa1bb22bbc28327bd15d615a82bd18590ff615b83fc881f14a45bb43f1876e4fb21acc6790aed07be0f783f083131cdc5694153881e03240a9835881eb103c0f7857481ab03d42e287e3126a0d8c0b6817307c6062406a860a87fb16ac358867b221907ce06086991d0e07ca0f7c6c108c612d42ff81ef07fa4e9a524c3df194a30645bf4125979203d42e2893502da05cc39980bb245204944684a47983e14bc6084a458b0615f45bb4a4183c22e3a43fc737183221fc3184a3b95ea3064566495781821a644ab81f292ef4c7c51086a91f611e4e29d897685bf163c3af838501521e4c98988e511de00d43e882de94671cec0c280ba8f2719f40548793262528ae29d894494430e54a2f45ed811206642f64263a772098a50dc7bd03c50bce6a1871702860bca50cc387048e212c0fb8679252126e641384b500550b3616684be93072064476884a9277058c9e788c890c305bca0d44cf87121c5c2c38861096214ac26748618e2e372a110c2211cda3f6c1178fa4905b1e24751424386ca04fa111c013001e062a110c221044608ec73e4221a02e088475a4237848620b411b82391d6520b6748823b20dd090e7df8fd9048639aa3c4c93b13f11ca6752938308563a7238fcb9b03ee2ec2306c24b004d149605c8d8e807b183419b402f805e14c401e432181060a962a082a483fb16f423e8524807b00f41e9834b03c500f64c1803d069600bc869836d076e282c1d08fd3060e452c0fe86c3193e33f462d8be519da1ac415d820b06411b0e52686c301060462361c0af149a11f42728a1b02310c1e1d0877b1c1a0c1c18482770292092c01380831441123603a81a6807b00bc1d08fd3007a0f5612483b501ee233c338806b025100f601e80a10f42260c1ea8cfd0fba00bc1d08fd31306286463e8c5b17ca0e1c3589359148223dc12287fb091a415466e448d8b361ca21eac7dd0f4200bc1d08fd319fa09dc33a8c9f18fa316c5f282cb0d620aec1a29459091a33b4329806109ca0234730403d805e0e84361803d005e452c04f83a1050204ac1d0808901060f540c98199095a157c4b3403d8f4219d467e87dd1306316c5f285b3007914c63db83d3137214c2361c0f714550a5e0608860805f00bc14b86598f6e37921ded3dd0341059e3648028805f30a463e81670b364c3c14b838509461edc1cb83d3274a216c93a8f8d26d63f4c58b932306860e9433a8b87077a1d8401782cb18b6332c12380a903ee3f32017c7b70b364dac34183970bc200bc38f868f187e07dc1598fb90cb217fc3618fb315b21e247db43bd870a328c5f48c5f14720b2c12381f70566362c3f5418585ae052c96b4167852e06143db839707a64e9442d92751f1a3f4c1a183a518fa2e1c1de8c5b0ec2091c64f8cdd02ce332a1dec3851946338466782cb03ee1ff20e9c9210175061614b85a3074609c4889814101421edc1e9936b24ea3f4c1a1867518fa)) (q (ReplayFast.packedGroup 6 0xe6c4ca8d0c87370f64012434f8ffe009206ac0d50049017e05f801e804b00943ee839b1be6017c1a791b90fa6119c0d581e115c22b3455d8247074e02fc16f8af288cf46e43ee805f069e0e6c0128b65150e2cdc43980bf16f1017e1cd8e150fba00948dc87d308ce07840a18af70a5212c431780bf15862ba402f8a6b0e862c12233c39b1c2a1f744d180bf0ab10e6e01287dd01a20564234834f073606ac0f08ac51a522bdc8dc846687370e6c5b28b7b150e029c694863716e22dd48dc8b3710e62de49d187b708be1d5c78644698fba11a49d181e11a522bdc1db8b0b0b8a075c0b0887f15a511a6260802507364e8c1db85a90b8a075c0b08468898334a45c044698a52173c44c887b0c62118622f8b90804b056401285510b0615f49cc8b43164a34a405f93a516e22dec23491b914a624249d18b52804b049401281e115e2049401281e108c2385457b84b10a5202fc8dc87d3028618bc5844461804a0784092846115e207842948d2915ed118601281e1024a1184578446795764e8c57a8acd147e28ea230c461004a07840d58125274a34a457b84b123721f4c0a1862f00be2c3456193a3039a2b52230c02503c206ac092815908c20d3c5628af515de34a457b91b927462aec4848acc88c300940f081ab024a11846948af7096246e49d187d3028618bc02f8b05161a2b0c484846688c34e8c280402588c238542608b710b5202fc5bc840f164a00943a18b748983118470a8125134638542608559803e16a40ac8b4b132a2e3a230c46116f634a45b8840f164a34a45b883b70b5605645a185c523724e8c0eb8b3716a6058460c873711ee23e44de87cd0ab118de6948b71081e34a45b8840d23722cda230c1251a52268c31b93a308c1196639e854a88c334a49d2801f076e2e448dc87d30b8a075c0b0845f0c6221f43e690db11f2350c2308b588c6f34a45c093a30b5234a428091b90fa618dc32c8d4311ca435c5248c19166519665c6840d167d18de4ca8b928a0334a41db81b302b21d8c2cf8397237217143d5846321fe15e400884bf0e1e180490b44cd828623dc3fd832726f64154266845d01420f9c247447b8a5218da0e6c9bd24c1056616e8a0b0fa607341c8834b21a63f4c1b68158839b07342bd90f5148911865c18c191725117e39b8b56839b0b740b581cc869f2c940f08aa8839b0b74505805709ea29841c881cd069e4eb47e98757173e0acc5f98bbd04161cdc89b8ff2869f07345f581cd08be0d3c5cf834b05ba282c02b84610b52297a1a7c34f02a2527487a85610aba441445b834b05ba172450580571c0213d45b188ab0f2206846f1854a88bf0b740b5845f039a1ad45f8445f85ba05ac0e6845f0cb22fc222fc1cd08be273c5f8445f839a0d2c1a782dd1416015c22f846189ea149c29691551a9643c222fc2dd1416015c2d48a61039a2fcc02c8bea869f073452b416ba3721f4a02fcb2f03c22aca005c16309621d7c2d681ad0cee173c42292051132226c477846108be201443d88411ade1dc446486310a0238b423d834f0e2a05ac39c805f001507368fe81cc948307745964a3d81622c9c0778a1d81764bfc01341cd94ba0e440e6834b1416434c7e9836d147a28740acc2dd00ae13d40ac83bd04464f3251ec2dd00ae07744f94a1d83ba2dda4f9cb9113922d5a4f8c1b5096e0c1a4e7c34b0c2d27260b1887e938314b45b049ad95ae07845ad48b1916230724d1c40f170124ce6128529183d247e293852d081e4d445c78b610a462db2481c7ef0fce191422c464f8fde193c3f348aba47e44149d893e503151fce5208b088f4f0654910476f9fe23a2c117904e88cf078456a425784ae3612074cb8b0f522e3a058c24f01d2119c05891488c9f193c290473fa2fa04a238dc5bd08c624ca26bce9909ae1dbc39f871a846708cc825472b80ea1f9a119c2331d611b0e4f986708c1b240c28e440d8b52359c8bc43eb8b32118c07880eb01761cac01343078eca170c206409d97a60bf45cb40578fa6015c04e83eb0cb2007c4d1830687d72974183cbdd03ba2e0204ec0570fa62f740ee809d170217246f293fb069640ca04ecbdd03ba1ad45c04057872229943e9805706960c1c9d6837707d619646f2921d07960db41b88373013a1e8458881dd075a29645c884af165a07742d6857f071a4c4c33e88e5092a201486b86af1a2a1cd44e789310a9d12be0ee8b8e87d7077c9d683eb0632077429283eb02a248fc050839106964eb40ee81df012612bc3b083ad035a1b0c3068ab08d87077c58444af875a06b44e48ab502a248fc12380a10d850fae0ee86b50a490dde9d6834b072229943e983770cb2379490e83cb074a027418b834b16222c6c5f98b9f0ec206ac1a5857f0722091c054838b17e24c4c1f588ee86ef1f4c0498b9f14ca1f4c9d68377062e2fc44398a9e86ef1ad452b4307869617248fe934f095e0d2c1c8830706ee077425791fd06962c444e88b8b03ba2cb40ee83ad07fa2e42257c37703be07741d681ad06960e4404987a70fe61ad40a8923f115602842578b07160a2abc3b0860c895f077c25747f393e22a2c53e83fd15211e9e292834b0c2e22b404983ad035a0e440a8923f014212bc5828aaf0ebe1836123860c895f024c58487f315610dde1a583910b920ddc1e993fb07950fae3e8891f0c19) (q (ReplayFast.packedGroup 6 0x1a5404893b7041e19bc67980911a12338c4e48b631949083e63f82712226213405080910cf6211447e8c7b190a31dc4e48d151ab231b439a8a650692083a34acbb517d619be88980a10c6319ec422881b13d9185e0ac8631099a07ac17781dd072e056433783b90c2e1eb41a4928b289a467c2b3466f8aae2e441a483b107fa46a459e463185de00940ac8bb517ba16a423dc57f16362f540f3c1e724d50bbe01282ef263e11ec0e48b63179a331c3378cc088f70bbc98f8631198e056434a931f19824c7c66a8cd108f60504a4e8715814227d234ad31f18e518c61778025263e18c45b187150d2a330238ad31f198d1a56048931f0cdf335c4e48c928c634c7c5e642ef804a056417786310b8218dc25781dd0b5a2db45bb8d4311ca201486b866f069251a41d98fd30f620d945c890c307621e3c06b873510c22c9a337c5570f0e26d231bc159099918c6177802502b217040ee82ef02b200942e084af0b5a18a652f8b8a8b832ed45ea8bdd16362fc42acc14308f50bbe01282ef274a2db40ee8bcc85df0e5c0ac82ef099a15641dc86170f5a0d24945944d233e07742b3cb5712e62cf22acc1dd1fa6155e5bb89f3170113360ee8b4a85df29141cb802502b22f345da8bd517ba2fac58d859f099a2fcc1dc86170f5a0bbc1a48d4725162ef44ed919f174e082c7d344cd896213348bc8c19174e4ae45de4551969e2d0c5a289c91681153636492aa8a470004280c7ed227a494c3c444c1848e0acc15142ed870a07dc1764469804a2fc2233c57f07d245c42aa8476889f31dc1918c6e87eb2f541918bc2854b09c4889884d01064c3c21d82a4864715fc1f4852f07ea226c2e785550aa60c8a1fac841064e155a1ecc67919b10d6660c871324f90bb61a282ec862306747d6409d82b20bf43ba809d0e2e2eca186c0eb01e20fac0f883f50a8e12dc8994307834e06842a3815e85470b2c1a292d0850714ec81c4275947a06160b78184840f07dc5a741bb8252049c0418a3313b105d67e38649117904e60ac8c08813700940ac8bb480bf2c6c012c159004a1f7404d86b90f560344103805f02ae022c029405f8fba026c09c8743004a1ae43d581571a52017c0ac80d1040e02fc0dd8df3061609d46d48175230109d606881cd1dda3bfc27b8ef4840f04e43ee8743004a1eac0ab809b0d72034405f87a7230206ea029c3f909de498c02941bb8d520344546895b03763be20e6d1531aed05d68ef941509dd026e09c83c50b8e1d9401281b302b2166405f8df322620a0c18384b50e861eac04d82a302ae23741c083c902ea13bc0d488c3007e38a20bac1390366171c01284b5226223741e2876502b237cc2cc83070546026c1c083c91b26118c1418547061612942cc815904ea4c4430d860a82d705d49fb41398fba009409c86b91a521fd457b413982721ae40124139827205ac3ee81e1156105ae3ee831101a2081c09c81e1161605ac0e68ae716120c3447290d706b107360d587190f6e0e5c92681cd01523c0209cc7dd0622081c5c883d908ce23dc86d81390fe50f6627a87b7072e493422f8757216d073656581cd15710c4618881e1165a0c440f083d9004a081c0ac8b4b070a113c2c084c116c2151c291846911c913062d4852d0b9e2264234d0d708cf30649d18b56889f4e945c743d9862207845c8431186221f7455843118fba2c2c0b587dd151a0c440d587dd183223dc4de83c1a3722b021accc1906234e8c5694207804a1ae410381e123721f4c2e290ef040e0c443ee80d109ea2e443b0835916d62cac59d8ca5228e0e141d38a49048e1cdc16588f70f8a1d5c6ab435997220c4410391b90fa617141ac8b2d070a153459e43598b522c8c59a82c30d62091c4d5899a840f171418885a90fba46e487787d306b206ac1c38b0b040e0f045578abf039a2b421e0d1b90fba1714877899715820ff45584207954e081c55c88e715950d665488a8b14fa2a143c58a7e86231ffc18885a90fba0d641db85c523724e8c87189ad01ae07845528ad1126a2ada1acc3110b521f741db85c523724e8c8718a8116b62c846528b3301ae06be16181ae86230c440d587dd23721f4c1c381e1059616a45858ac1160605dc5584311862200942cc87dd036605642e291b9096a0edc3d5801100260ffc16d83590ec60e5c1c082530cde43121acca8d17222e2c5968b8f06b22cf21cdc15916950d3e12382df83560b7a09ccb6d26262cb206ac3450da10096012834f00fa38543ff81391986035438285a923723394660839b11de212462785cf126621cc87b439ba626307a09cc025069e1ffc910816d111a035c6f983c51c2a01f43b281b302b246e43e9809b01aa1c142d485290736113c0a783950e8652741c080a10272362435789950a5216a42be83c119aa173c44c889d103a1f3c61882b523d222cc1d38ca487832ba4559895b160a0e144ea439b8a5216a43e9899518c50d3e06a83c1069e0e6c57883d919ca33044398c1e87b30f048dc834f0736009406a8af107b2119c5fc8c4918a24c4c47293a321ae29421eccce9184233144398c528783035401283d923720e6c1e084679a521c121e0c7d3274614a42d5857d0b9e265444c90d71832329a121cb55048605b42e0814484870f0434a81d7028e18a42b3824287b334a406a80250e0a16a429491b90fa6) (ReplayFast.packedGroup 6 0x9c40ac804d018a14bc0128bb5004a199410c89db00fe3f540cd8e68818b017c56e805f004a05640628a9f158e16b434889951611039620f81fc818b0b4402f802502b2013413891130282028419180c5274a2b9a062ca9f158e1a4407a85ad04e2050488980a10646051c0c3857d0b9e226486b85c915ce2c0c58580c501ca4d5c56086af02d2118c33282b103ee19542a58fd481eb17241af854b01e90b46131802528e9098e02f802526fd03d63d6909e81572a8458689c915a9027650f81df03ba2a3a02fc159013a149c02f8b6305de0b44055805f16c6072498f809d0a4e00940ac8c7704c603d453b88570afe2f5417983b1035a1d841c28ce5192e4c4c33e82cb11ca125440280350d5e09141238c4f076a49cc15580d701de0df432742f3813a02ac168826310ae056402f8b630a4e013413891130e32213489f808302090bbe046946b144208cc08242e194f206a2168c09d0a4e00940ac852f006e0234a35812b04760d2411991ef020908ee0468a791bc108ae0ee8bb4815b0234a35812b012a034c023804b03463c9411140ab813a149c0ac805f263e02ac03d8cc3015a0d0c1a4822b194a338c6688c7f1a0e0e1416587170cfa07dc3bc422b80be056404e8527015601ec356822b18ee4c7c11d8cc084570564510931f0d52023411582d10cf21ce2168d31f19aa08ee33d861684571aa40ac85fd19060b043e58e8904763ec2056c05f072a321c05641eb85c22fc2056c09d0a4e02ac04681a700be0e548d4815900f617243de924d14424cec115407b811a0e5498f81b10ec609c40c39113087628440a380ad07c607ac1a4818f078e21ac1c0875d13be105c22b807b0c8a0d4a0f5c271028e444c1f1843b011a069c03b84528157017c98f809d004a056407a8b130cf602ac0f5861718ed02ae04e8b1300be4c7c0128159012201341388187222628440a383e30cca020c0558349031e29dc2d580f50a4e19ec6ac81eb04c6215c62789df0b7a107c4fd42638a5a32b20f5c52f006d02ae1ca85272352069c1ad933b1cc5017e02f81dd01562dda0f3c36705dd02ae0128263013a14bc01b81f7000205648f786aa80bf00945ea805f0156098c04e802502b214bc01b8305070a0d0c1a48bbd13b60b2c3fe8bcd266e0002055c0ab013a07744d140ab813a00948aa409d83ce1d0c0f580ab02b21ab4012809d263e1aa451082d105c216b4179877119a10bce33c8a630e723302170cbeb13b62f5433c87171fbd0b460ac802518fe2ed463985ad0aad098e012815902ed02760ac802503d605dc04e85ad03ba18a204ec38d0b022fac58d89db013a2f5433c814311d61c5c160882b266a098a0f5c1590156320c1688025015651ea05bc08d0a8251ac0958095016e11f40d1884d0642106c204865b08b1079e0f381eb05a30564510935a846701c448141e783ce02ac0f5931f02b2320c2d681590a9e31ca0f3c1eb16c64c7c05581e7004a2fc45e693130cfa239447688ef21ae210c4248bf317aa2ef42d584670756202c5e141eb81564e640f3802503d60d240be83b31fa60d941c1833b0e6a08cc16884af03ba1cbc5c886070ee90b4601280ab0c6e08ce0ac8bb517e22fcc5ea85ab132907ae055802503d608cc257939903ba0e143978b5705da442c3ba4233804a02ac31b81eb82b22c6c5da838b17e207dc46a82f317a902ae0128159072e02ac9d287190f6e038442d8fd307a651341d28343046605dc0f581dd041f0e142b38b57167a2e4410482cb048e0acc3b087ea83d70b445e64177899a2ed2055cf8d02b202ac0bb82710282444c05081e7263e0a940f585ad035a194410783b105c218c4671832319710b863b0838504e2056498f81b1072e1d8c6688b6301ca324c43585cf189a0b2c44c83b51bbd083e6738cd7064632f20f5d31f089e31ca0bbc0ab03d6079c05581770b5a06b41cb8a4503ba2e443b083b1041e2db433d83fd0b9e2cf444c889b2352435c1a1935705c21abc12282ef81ee49ca107c1590b3e0e5c99181f705823eb42a08b610cca09020bbc6370157079c01280ab263e09c4889814101420a941fa8bcc8157079c01281770b7e1eb4055928b179a2c6c5f58a6b174d05de012839702b22ed4107817717e616ac23d420f94e60d248d48bf317d603945d3417782b200945da8385072e2f345f98b1b17aa2fac5de859f0b5606ac0a182cb02ee2e9c8d4932313b60b041888f5483cf0bbc10781e70cde16b43c581c916c6153c67b8ce51a1a2724653478b841e0bbc33781dd0b5a153c5c7466f83ce083c177802502b217040e48b6317e24c4c47290d70aa32fcc4f58bdc83cf083c177846d02b21aa40f385510d5a28843378d070ee3338c33e87398e2e1a560fb8fde8cdf083c0f3855105de19ec0ac861783ee0b044bb4551841e0bbc01281590aa216b463f855794c6320a0f3c20f05de00940ac855703ce16b40ee861714c62e3a30bc54f1719079e0f385a9162a2f444068bde83cf079c58c8a631639079e2bf861703ce2f5a30bc80d14c62f4a2abc5510b5a07745a68a63169115465d785a9176e298c5d9420f85de00940ac8397041e1c643db80e110b63f4c1e9944d074a1544119c271033a0664119455182b2154416881dd0aad0b4658d8bd517e62e9c1688bbc8aa32ed40ee8550841f056401282ef0c2e)))) (q (q (ReplayFast.packedGroup 6 0x16ac2e7889921ae097c1418550863f14b402b8bb485d314c40124123804a289409141f38d32209c0f94123804a048c40882e9004a048c046812b017202bc17b8323061a19fca3580d717222c6c59e8b8127de241c5ab945516950c762a38a3485d30094091881116c20094091831105d22db2188c699104e29d2174cb910b5615fc236802502460c3433f814d167a2c6c9f781ad226e2d5c105900d1fd21edc5c783110a4e27044988d2100ae12cc2de8b4b05960d141c4831f083e07c47ac825f11ca1dd438982e9125a13ba12fc3af0ec2097a188c5ab0afe173c802889921ae30645c080570a762d2c34b8b7685270b2c1a28292861b092436480f726060eec9ae4123804a0e4c5118b8b004a0e4c5118122852f44ac1b7895082470c441868297004a4fbc1c98123171e2d5c59e838928460b2c47290d710660f7c5c883b907960d0c15d8f9d11061cd42f54123861a00949f78b5716da2cf406086ab16c2199415d820b0caa3fb49b08da102450c4614b85c9281e2d2a17ec2cb06390a5e01292bd17160bf41868297004a4af47c693ef167a2d5c5c8935911f220dc16583ad068a082ca368862852f0094186829705fa16b495e8a6516da15fc188935911fa21242e7832116950c8e25d866a8643434c1a5805706da344c2074311804a4af47c68b90861b0094182d3ef07a90bf601292bd0cfe2c6a17bc6ab010a0462179c6b101ab0b2c06a42d18cfe0092151c7a314dd0a4e1d4893a84d70dd417b410d8f460432131c5870f0100eea56803a84b71ea48b3424b8b3227c211dc395235108ce0788a68841f299461b405785ba015a0ddc13d0e1d0536057824a815b16f43a5409b829a09aa00ac19b0029014e1d0934480770dd4199401d8ece0072018c3e10fa5009601d8031004a07745cf403b806200ec35c8b2c806300c40ee803b013600ec02985470d720094046946b025608ec1a4830d0159026e04d803080a700c40ee805282b31e5c000405380a600c401d809b8d721492029c03103ba00ec35c8b6104b6056402985270a024d6a029c053041e096c119803100761ae43af83850b5a153c5b681bb167a091c159809b054606145ab41bb81ee06ea12dc03b0d720e6a107c053006200ec35c8159072e1edc38c8f8d1fa60f4ca268343041e2d2a120c5270f11014e01881dd00a600ec35c8b8b00761ae416082330cf20bf44768b610f9e1bba119c03b0d722e3a03dc6552221014e018803b02b20e5c2cd932303ba199435c8b4b0d7207dc5c58b6105820902018c03100761ae4188403180760564018808d0a8e51ac095823b069208cc0298104806301ec3a1803083d70d245154031804a2f0c0128bf30b5607ac5f88159176a00ec35c8b1b0356276c0188bcd0a9e149c291403180f600940ac8bb5007600c412d8bf30aa22ef44ec88f7137a2e9a12dc185013507ae03d803b004a05641cb87b70b361c641e985e11a8e2ed412d8ba680a707fc8f7925700a504e610c8bc280f700ec35c802500f6295a05bc73d21d6009a04dc3eb164d01ee0128beb00f602dc04d803b0d7200945f882c1163628645d3407b80f613fc01d407b804a2fac05b807a818b135c01b40b782b202dc07b881e816f026c012830480f701ec04d803b0d72009405b8bf116361afc5d340b7963e2eac5fa82b7143101ee01d859b072e026c012815926460c1202fc67b13c900ee02f8c1f027201ec062805f0076291c4998a41263e02da01dc05f018a00ec0ac85ad18122654618403b80f6017c01283970f6e4e94926803b0a4e291c49982a5015900ee03d805f072e05643db944d07a6493438c8bff181e082c89b8ff5134e3e9c0cf803a80f701ec09cc0c500be077c558407b80be30b40f5931f00f61aa409c805f02b21ab46188c1b0e2e19dc856407b80be30b40ac805f03d6098c293807b148d098e13181eb222602841388141263e0e5406285ad0afa017c0ac8c1b0646173c608889900f6435c0ce882f23522ffa131c1eb0122017c619413980be04e20f5c0c503ba017c59641e783ce46a2062c025173e017e01280c517aa077c02f8af1018b00940ac80c504c607ac1a982d106420bcc1ad8d4311ca435c0ef8395004a2d8c5de829301c22fca149c5ab0a820a4a190c2d102b2017c0128ac706420e1438b8a9f035a350c475882b11ca1d7c1be8ac1048e0eb401a82cb01e90df61c2839523522d8c1a1931915a50d4e131805f004a056400f85a90a520d4c1ad899505e50d6e0ef8bf086a7098c02f801f0a5216a40ac8b09132a2b1a0f5c1eb03be017c581835306b61c5c0ac826305a21ab433c837d0d5242b21bec71522350d6e0ac805f158d0d4e0f581df064100360a3800c8643098c02f8b0883d700945f5802505a20c840ac8bb504c61ab41ca945f03d627d49da86a88643098c2344311804a295a177cac1258e2b4a131c26303be098c0ac802505de0bcc0128159009a0c164ed800084c3098433a835d28522592179c1df17690bbe13181df04c60094a39426384c6056402f8ac7009a4d6a07acb6315a503160128037018a077c0ac80f50a5e00941778bf1176a26542d589b685df056407a82d1004a14bc2be8bf117d62ed46a18a5f0cf223b42aa8553108618bc36781411eae2f3207ac0c503be0b44138814122260284191802501ea4e945e640f585a2) (ReplayFast.packedGroup 6 0x28400541c5803a00c458140bf86b602fa0bbc01d006251e2076c1df14ad03a600e8031151902fe00e80311611015e00e802480a700c400ec0bf00ae03a4029801d01da1e844c383f103b102fe07480ed038d015e07480ed00ae077c4ce405381da014a00ec7a1017e0e4c0bb801d176a4f843e940bf838a05dc076801d176a02fc37641c581da007410c40ed81da0954141801d03961f4c35a947303890a0e12a80ed003a2ed438c87d284ab077c0bb80ed0d6a0774141417783be007402b8ac681db1d0c00e80ed02ee072c3e9831683970e443d0927482ef077c3a1817681db1d0c360801d81da1e840e58397003a03a41e883b703be261a0ecc1e113a1072e00e80e9038f015c4ce40ed803a014e07489be803b014c1ca87a1249a071c07681df079a06c416e805704aa168c69a93151e32444c1ee81cb0c464ddc3988fcf00321f9c00e83b703b22e9a12ac0530f4203b40ef80e928760c5a076c053072a1e8492683cd01d2015c18c931504e2444c1ee867502820284177828c80a70a5c16e87a101da014c18f81e11659014e9a9836f00a503b618f82d1052e0e5c3d0924d03c2077c02b825501a2173407482dd16da029c0768a57076e34a49c585c517021d5c728845f1e0903b61cb8b1f1a522e143ab8461289a03b4767431f852e0a0c0ee84a303890b469d2829781d2015c18c81e10ab50a3602b8ab08507015c546422b88c22e020e5d1ef24ae072a0c4c1891615071602b8a9e82ef015c18c41459e8a3c3c27e8f3681d31d0c3d0814528763e3402b88ad03c203a20a2cf8d0e86015c45681df0f7d048e1a2859c812347bc92b81c480af1e84091805702ee051404886ec83931d843af8d0c81230ee40bb81450f424d8c10c809125162d2c3e9822a82ef1e841e981450246015c3a181770d82128c5da85cd03ba0a0c5a54177824631ea02bc6bd00ad051664687a1028a05dc0e4828d1a523e344c381dd13a10a3609187c30122204c18f832082ef05143d089bf077244ac07481771a520a320bbc1230a0e048c67b41458b9a05dc1cb87a105ba1c64298944d274a0514694946906860a0c152829714a90a966d09361121e084a14bc1d903ba0b420ecc9db177a07645cf4283872e1c64298944d274a51a435c8d35262a0a9413893770d1e06640ce82150cc6399a0bbc1450e861e84a348d29062e06b43d287a103ba156c14b83cd13c60e144c2817705061d8468642d185a20acc59641458e86048c28284a30642051418fc1dd063d0516889814504e10c860918bdc863f048c5c0431d88fa31a401342918596091c0fb820b068a361c1b04283870a130210cc9d318fd05de159821882470a440bb812313a21f741414291824605dc4098f8d05210b4658d8b57165a082c1658385048e07dc6c387ea852303a4146c1dd0f7d0a0e0ee8986843307dc123875f074e0b2c1a2933d0eda0d82103c365088505de0bb8719043105de0bb853102ee048c3d0945b1022081c2ad41778f4237943d094690432128c1cb87a11f1a5134091817709ea1d5c09191370002276c0ee84612086087480542198e86048c2ad87dd040f077418b41d98566082c7cc41c98d664af450841238f42048c2d19119152e0f4c0a2c84d0332469a091c123137e1e849c841238f4207241e9834b052e1b04510935b13c503ee0b380f70d920cbca35888881db081c59840e78fba00da06dc1a5034e020c0f84033a1b61fec1c78d85037a19d4050914a806300c4514803280a30284095403382460774018808d004a19fc5d393ef28d62ef406b803321a6241c1dc8beb10ee2fca019c031004a053417b801306461aac050867f14ce2f3404293ef174e0234091858301b600cc40883b90b863e345f5886f17e219dc08282bb259640f2019cbbd05960e1c5ee808d17e6154447b87fb20aa06f45ea814114860c741a1896a8063048c0ee80310066204c5e14031806600949798033024600941dc90d300a200c41154051824607740198025102219949f7828d138e014429680e680a300cc012881127de271c146866500a2039e3ee8bbd043203ec5ee4051806600949f78f8d07720e4c1e588110cca0a344e381d921a6048c2c181b909ea16a42e7889b21b6508c6c2867500a217044138bcc80a32234910830b01da039c0b68145032e064c08c84d700a2027a0eccbf1194e48846c986550416065c80740fb8576082c1f28fec81b700c45da40338066009406d83e1006d036e0198cbd004a00cc06d8c47006e32e435893ef191617240188d29076e0b2c65780fb06861b42019c123004a07641f08283004a07641f0824901b6048c2e4839327de1f1c50583b51f0200cc4c881dd177a0a44293852d0a5e2f745ea857112da063c4d442918756048c01285ab0b06173c44c80f721ae4c1c8e441d9824607643ee828383ba2fca0ecc12303ba048c06d87dd03b22fac1ef86b111f6097e3e785fe83b307745d340db81b60b4401b40db804a0c34174812303ba00942c1867f0622036c18f93ef176a2f345f983770b56359c2a840db804a19fc0a6812303ba160c0d5838727de2e9c5f88bf3177a1d7c2d582cb0d2e2f5414185270a5a2f742de84b303b2036c47287750eee1c4c33a898d08fa4b049088303083a1d540f880270e1a30ea06dc5ab075e435c01a825f01b60a447f4428397e6)) (q (ReplayFast.packedGroup 6 0x24c66581411af24a0c11c82f081271ae4a4e81a5034202cc32c40598016316a00ec01d00b2024c94f802481270e5488982710f6e0f740508141262a493433a8093253e002c55e8bfd187e0afc986409384e20e543db924d1a6a0be43b181b122264c547e78381074a4e941ee93e504264a7c0058271028e0e543db924d09ea444c9d283dd27ca062c98a8675028202840498a9b17362eec15c930c81271edc69a8713274a0f742d183951b560b740c381ff249a06b404980d900161e1c27a871d0eae3c4478b816303ee3032049c00b155a2b3c1c2829080b3007402c80d50126318c02c80d527e2007402c80d501262fc406a87a1003a016404990d10b5e2c2406c8d07035e30c2049c5a1152e051c88d86b90f0e13d40d887630125035602c801d00160b7402b8c5b001643443d08be5001616bc05f80d919fa06bc614405980b20204631805901022fc406a801d00b202041ca80d901d249346839427194d03a600e805901021e840558d0681ab016458480818f72159202cc00b0d7200742d7876100b2333457f8cff17ce317466f858516721ac415e81ad0762036425887a126ae217c88688f711f61fdc3f4882108e2047c117829880b3002c35c80bf18b6002c5f2800b1996002c0d68b390f4209c40a09113014216bc3b080cf0962161467e9359010223dc33a832700b21fda067c00b19b902fe0058afc81571ba404ed3590d6223ec12f803680b311bc265401d803a0164686911b0b422a5c0a386b909ea06c43b193a50126014a02cc39515b60162049c4630b6e15e4501871080b3002c9a68d0080af002c0f1403196be016200ec00b003a015c04987430061024e1ca81b10ec6444c13881870f6e033c69a924d012e0be41c083b9253e002c5808be918be28e465180d90525015e005881107ba00c694f8d04803b0b7401886b9003a015c049809d19d1024e00586b900b224ac670401d80161ae416e80930d52007404e8d0517ea30d46338cd91a16494433d80d90dd23804913803707d23cd204ec00b0d521ae49a68cc9199a2f9c62e8c2b0d5a205c06c80a71e1238047a740938d720b7402c892b00a501663d68a1080af002c5768af3059e2bd2018c03104e22d7c02987b910e9014e0058d02806300949a68d0c804b002c680401d80162c349a68afe8017002c8dc80528017002c0f0801d006200940498af700b20e4c7e980530fa60edc1e5834300ae265c5608ad30416101439b82fc80af007402b800a80a7014c00540598016016404e801d006207740dc87d314ad01660058059013b46e402940598016078400e8031004a014c02c945b0f6e2c2202cc05303c2016400e803116060074012803101262bdc9d18ac105e62b4a02cc01d00af00c40f080be80a7078400e803128ed00ee1a286568017014c02b91b9003a009401d805300ae0e4c018876b0126007c3e981571fa6002c59e8b5700b246f4202405988c2048c5ab4057803a00c407680e880a7015c01d805303be0074012815d17aa077c00e858100621dac0128093003e16a429485cf1132435c0058b630aa1014e00e802502ba00c401d876b0126007c2d4858121e6173c44c90d7003a0094018876b0126007c00580f5080a2c2a01dc053007601645c780ab0075016612a805706b500ee0298177001600742e4803b00b20094a158109013a34a400f8b8d167e1f4c35880d527462d6202cc109003a00940ae90d10126330c38281b500ae077c00e8bed1752522c206403b80a605dc01d947523722e2c3e9801d004a04240498b3d17020f7c47c93a3106e2d5c22f81228077014c0bb82712226077c084801d004a1ae40a38093018600ec1da80ff04921f1c8aa938f033a040c17f403b80761ae40c387ab02120074012809303be16ac0e291550b9e226486b89ee80a7007402c805303a60164055c01d05d1014e12a805700a6002c00e80250d72024c579870516c602aa12ac01d07ba00920e9c031151d01660bb805901d104c607b85bd0466118c0e9812680b304c40298b050b560074012803b0d7206d404993c715e62b0c382852900b104c602b801d004a444c1388147018600ec35c843b0d6a061c0d88b6302620ed412487c70f061d249c7819d246225947bb8169119e1fbc10cc4d7116904c6029801d004a024c38290f3276616ac6b3801d183204c20bbc15702ee015c00588cc83b3030488a41cb88c647520e3c7371779071635c83be836b0074012800b13cd05de00e8031017d054e0a981b506fe0fac30c415780162e4205fc00b1615015e00e85f7004900ee00e90d1004900261c980090da6015c17d897900761d62005c00b003a0094428916880af09241c987650b861dfc00486d302060bec23288ff0d9a1e1434f847480173e3400580570bee00740188a4f00161d0c02b87d3003a00c46f987ab24420584694801f0b52055c05f81e1171e16041c48b5705960e9c1058345063620d441d90db1092508c48f85ce817f007401893e716120e245468ad30ab20b2c1d3820b068a2bc418d883521b6508c3ba8d8515ce1c4c33a80c7017d055e58181e1171502fe0ab85768017015c0bb86b9077200740188093003e16a43a180bf0016077c8aa8bd5132a434c5da400b803a00c40e28a9f003a00c404986b921ee4344661801f0b522b9c48e8af1132a2b1c5b1923f15a6) (q (ReplayFast.packedGroup 6 0x1d341cf81b1016a235c07fc021064502d605a808712e9035600580190e9a002438286b90a82038406a83dd16c61ab440b93730cce081456c82af033e088206ac00b00121c1435c854101aa002438285410cca00641389113033a03fc4b28b630c1e4dcc15740ff8d72002438280190a8203845b1941681c3002c1af881101ab1ab440b80d480f7047408a8e5a80331d340048705073e006403d814701c2030c37c911911c2063c966914a81c3006400492a50e090066005801901c21ae4356881700121c142a080d516c61d34694839f0426023c07f819d032e431c0e1855f0166475c061896703fa0c7416c841d0602253c005876f04a2045457e40ff801600643a680090e0a150404780e10d721ab440b80d516c6084c1cf903307a60dbc07ac0e51ce5006600580e10d721ab440b80090e0a150406a874d003103b60bd819b00da431c2af867281cb1bdc4a7401980322d8c2de841f09ca03942af856f152e06740cd83d3140a1292070c0090e0a24041389113028e030c1e180090e0a444c13881470186043c1ee80e1033a2404076866501661d342de841f09ca03942b784a5239e081415740ed80121c1419e8d7b00e20e72070c00b00121c1435c835f07722044356881716c603542a0810f007647d206ac00b00c2199485240b58836021c46d4091904a345203dc74d073e431c0e1869d11c100ee1cf855f097624642b8401d8b2e00249548704801b107c0438a2680130024505801c8013007400480b5003a00241ca800d24e2051c0a79251066200ec2cb807b1b5602449f286a90bfa1ba41da8665011e08dc1a486c280f7007400492710f8e06748e1403b80761e84998800880f3341c65d807b186100ee004801d0dbe1ae4938934d028200345b1803b00f223545de826317a901e635c801d00122d8c36f934d001a00ec938814101aa1ab40a3814f24a20284198859701c2024403c80ed19c6325c57882c30cf24c32076c1f7071213d43ab87170b0e350c7f180ab11da06246528819057e19e413240e1871200741da824921a21f1c1a187490cae1abc6528ad319260b1444140d599521e34673403b97e2329c01d8d0c80f3307c258862f0a561ba4608400da4e20ed43dc92c3264d00260058c7d0016007400487190d721ab440b84f516c60e540708757013a42d2004c00b001a1dac35c86ad102e0e54004945f012602fc15f83ee801b002c00687a128c90036005800916c600741da800d00f2090c2d0911b152e02840a080bf0126020436c80bf070a13d404e80531a2a23dc4408829057e07dc130826480f3002c0188a11292100c66fe87bd01aa09c2006c009003a1ae427a81b1006216840068a968063002c1ca945f0d7200c461586a91992205c356869480132d8c00e8395076a1ae427a81b1049243443a680ff0f8e4b144a68dfd0702002405980ff04921ef42d182710876051c17c819d03321d2448989651eee05a41548079043103a60058c9e8127002c614408180162f9200ec01d01261ed461c80930f6a007436f934d01022b1c5da8c8501d24a7c63f40e98d7231dc2c380d906a20a8c63990d11811020604987b5003a320c040809281574c5c3ba40938016316c00e80ab076e024a055c01d16c601f405580bf00160d2c1e987a117ca002c06c8c9f141a340a055c01d0772024e869807d801631f200ec01d0dbe002c62d800b00fa024c05f876b003a0b7427a86b90d5a205c9d18757013a21e482c832d023a3ae2049c743001601f43b582dd1436002c03e83890ed61d7c00e82dd1be602fc59c87a10e421ae43568817012617dc66486a90ee638ec472910f24d9024e0058b390f42324443985f7181901f603e86df003901f600e807d001634042fb87ff04e20e8c2d18dab076e1edc469818f079d01f60058093003a0edc03e80aa81ab444c1d185a3036221c2055c4df0db101f6005807d1a01024e00e86df017d007600e929f01250076049800b0d720b7400e876b0d5a205c1ca84f5017e2d8c06a80e10eae027405540d589ea1d0c3ab809d20b102ae08a811b023a3d4478580ed1d71027600593ea81270274049801d18c21ae4627934d24e2050463287a3096218bc29586e9188d027606a8093013a2fac055925101424d3435c801d057a2fcc2d780e917a902ae5f590d1003a0e2405585af12f62f32055d34d17e5027606a80930d72007404e8ce324e2050425880f513862714317409d803a027492880a1269a1ae42d882bd01d2339c3d180aa81d31c5c2c3810301d230ca081c2472775027635c90d1013a338c07ad27102824944050839501b212c438b858719a21ba465c852b07d218bc9de87a1100e49344648ca4813b494405990d124e2051c0a78141269a1ae406c85b1071203d408186b112f61e8c9a1809d191e15241a480b682074d3435c8ce681eb16c40748cd70cee133c374803681db019c8eb40d58126007406a8a95153a1ae49a68a99154616bc074c1e90f46209206acac1012600749a686b90b6203548688b0316162bc45588587054503561c48b03161625ec573409380162f940058c5b0d7202fc00e800b075a03642d881ad16721e841c4876b0ebe0b7427a81b119fa337436c8dfd102e0e5415e85871a860ee447288eb11e2201440e882b1192074464f816106920d5c4238245048e0e0461482d721a2) (ReplayFast.packedGroup 6 0x6742d288c083c312ec61d896706ca09f20e9c0e5025203dc0958fcf04f209dc05c814d01e2009c1918533097629345e4802b005e267c3328037018a14ec2c48155864e0882072c5bd029a023404180890a1a06640cf8a4d097630ec0c189672906147c1b282d90c9e1074072866502aa502c4c04155811a05342868a4d010606640c180890976259c2de819f0a3e30ec1b282d929061074072866500562644327836d0e4a00bc135828109de04842d282a902aa14e2080c061064e413a072c301129e1b1437d4003829a1434044847d02020534286808908fa00bc015872501b6169400184bb01061d040cd948303a641d42bc84990dfa1bec1c9890d01c9074e18683330d26502c33182ae824b502c1404003829a1434044847d0006066c080cc3b06ca0492001c14d011211f428684bb2906000c9f787ee800700bc015814d011211f406d850d0976520c0d287250b4a19940418741055e000c1028579002a17c424c82ad0201036e29d80da82030ccc3328101055e04840a6850d0976022423e80830e821c94015802f00065014a058273024a30ec0a5819b0b4a520c2bc8155893205520e2c1c50576074a0aac289128607b2092c36d079504060a6850d0976022423e80830e821c94015802f024e030408080032816005461d89672861005625d80148203053428684bb011211f404187410e4a00ac017809f03fa189461d81e5002b052c00a819b0b4a145ca4140c1840a0402015c14d0182049453381f325be020c044850d005617cc2fd82d9097a081433081d102aa078423e8c3b002a1aec7e482ae83c3118c0a692df0a1a00ac25e87670182495453381f3011204942f9820502aa15e404182d903a218042fd8421238a0e4c39183ca82ab143425e808305b207442fd85f30cc202242ae9141248606143f382ae8057299c06081e10056387c0aa41e1829a4b7c28680890106299c09280c1005e17bc10281e12282490c0a584b703fa19a439684ec83fb0d9493741e1a5be022409285ef040a020c060814d0abe0e4c13d837506de0f2c0e8c1930bd905560609255137200ac060835309210496060812b029a030409380f101ee05541cc9255263e0494231802f011a0224286831106ae21b452686750522092c971848f2196157c2bd86af15f24bdc0ca816f032643ec184826f0e2637941dc87a103fa08dc177909b03a2249484441d183c209441468a0f03a1092e0a6850d06ae092c4aa8de485230534286808d0182049c92a849f0522166425b914109c24532148c14d0182049c078808d0a1a293421085fb02aa0224436839908c600bc21c848f0abe4bdc0c98c6a846f0b6c11b82e906be0b5a0fec2d1059e0a4414981fd052e0e3c2c542ef8a56078412881d105de0d7e1c780aa82ab05340aa81490a1a28b21adc08d0106143452688d086af030424888270d560d4e9068a6c8667020c10b432d889a0114921400b801628e2017c00b005d0c9e005881680c3002c030432180162ce218fc00b162d0c76005943e8633002c664431780164e6a181c00b1cb10bfe0058afa85fb002c66542f380162b8a178c00b0a690bbe0058c8885d3002c64a42db8016337a16bc00b19c10b460058bd8859f002c5be4299801633b214bc00b19d50a4e0058cee8523002c678428d80162f02141c00b176109960058c0484c7002c55642618016305a12fc00b165109560058b8884a3002c5ae424380162da2120c00b168d08de0058b72845f002c54442198016312a0fec00b18a907b60058c5883d3002c64e41e3801633f20f0c00b1969077e0058cce83bb002c62f41d3801632c20e8c00b196d07160058c44838715240d341b5a4e21ef20d7c095024250820c0c36322890386036842080f701ec0704177801643e20b4c00b20ad058e0058b8682bb126c287415ba2ea03dc31c805d28d604a404188d080a302340284157811a19920a7c0c11a9d047e0448103823204aa070ce8b02223ca206acf190f8202640f640c5905a09040c089f88187002ca3240b580161c7a01dc00b196500363a680090e0a0e7c0068249076a2d8c2b8894d016611f44d4800d258a1e843e38b63073e0ed4124874d00121c1435c81b10a7e15040ce80e1019209c486387bd0702158401d82db003619c44a3854c807717cc2fd86f2801b00243828cbf0019006684b9085084a42e2006c74d21a2002438286b900320354081800d08062d8c3338205016a00ec06283d2816b0024382808f0186051c0b881a28077003435c80090e0a00ec08190d102462d8c00c866701aa44fc3a68403016a031656c817b1a52107c181855f152e066406240b58e9a2d8c3338205073e40cc1b780e5055d00ee08180d500321d3400487050d720e7c0d8876307ba240413891130d160f5c0a380b3004e00eca0b913f0cce4d244b28d35040a3f3c26c403b86921d440d394570daa01b4363400d8016040c06a80190e9a434400487050d720e7c5b19417227e199c2048205023e205c091803b26a60db41b7827b0166003418e403b829e1d341cf83c7016a00ec061814702e213744b3841904f9030e1cf86f9018609ea0a7c74d073e1d1481985cb06de056a091c00b1435047e1ee827122260f5c0a380b301861cf448541038016035400c80090e0a1ae41af80e10d5a205c00487050e9e16fc1dc93f90eca))))) (q (q (q (ReplayFast.packedGroup 6 0x48c01483b526d2499c90e8bf116360a2c2c78103051a05040a181eb17a9040e1da802926d2499c5f886d7109636145cf867503b2040a146c8ef0fa206f405086ba84d300a4091926704861cd43f8809186920f4c45382271a122fac0488ce282cf00a412180f70b6e48ac8e5833f0e65017e0149251014249c40a083b520660d0c518931f06624da490e805f04d2341a02fca31076a00a49b48331263e1aa41ca921d28be048c93382430e6a017c16781010c0e0b42091c029076a4da493382430e6a48740918167051a31fc5a58bb5263e0e54518945f269a1f8c16cc60702010a360918029243a0cc45a5416782460ed490e87a122562d2a091c34900520ed49b49267048648743e383d3114e1e843d98bb51812321463f87351a2a229464140f38a921aac04681f3025100a6a34921d00fa03cc04082430e6a4874091816712ae00a414682d90125059e17e828d0f420bac9f7825a81e7059c0918243076a03cca0882e885d7239486b87a10052090c39a83b51fa60d9c17480531a2a0202174c92f066a238a0b3c12304860ed4819832b02cd096e9898092824700a490e802f0245079e12d81e2805351a4121879503ce0cac01441e784861e540f342db812619e40f142d98f42014c68a88f721b6350c98980cf04ea0bf202fcc830dae4c7c1ca8a3128be3354354805f186105fe3dd889081e703cc16c832502fe093c4eb42d9877603cc469832911c50b46a1189e9183504063548c850202279461942cf976a2e7c07289e484d30b3c63f8cd1185a19f498981f711d623b4415881905d60d7413442cf87120e3460442ada846350c66041ff83fe47bc021812a84870d2412181e685534c4c51e8cd083ef31fc0fb8c2c854f164c231862a848746a41b283bb06720a9c121833b025205f40ca815a846b08d41548fb1047e3f62154c23904624132121d1a9072648741dd836506720a9c40f822e846b409483782351f7d08be0e98000814f029c17980a9045d029e05380a304850a862c8915e852f47148f84293805e02fa148c3870356091c05180350ff24152147c0a70cfa386c308428d805e0092144c33511261e7a141c65f13ee1992140c0011d5e514c73a42798e524e0c21b842d211509de2af915884df1fc42b6924284d713dc27c8f9684c716cc4bd425f8a1e4ce2128c95f238909362b088de8497076c5c542418b72231211bc5b50a7e1762113c7b91a0d08660258bac83fb4f740d441719f7a24a20a5c171029630ea0f9c12105c107b66168c330f4630c20f4d17b091a1f9a0f2c24103b60a0a05ac0b503b6097c0fb824083c303a41a2807c83a7024c0fb807c838b02040158162830746e40bb41558b2613446a74125a91e2344447411f8bde4f2a089c5932621040e5f58bf10cee2f32080c8b1020219ec1ec41019396334a07acb230cf22dba072c769172a19e45e740db93c22f2a06acb2b139a2daa05cc95b03f20bcc131867b05fd016e407805b06f60da401c86751afd02b617c920f08f102161ca85a30f6e448c34185e10c4602149d281b10012444c06a8704810b168c0178a97033a4b4a019c7dd017d00ae69487dd003300243824015864e1ab485a4003829a00cc001817b08fa05c408f400380660e4c00c83cb06da05340018c3b0a1a0682001c02f005628940a680330032036c2d2839307960dbc1dc83d30f7a0dcc1b891a927de000c094812b01e2046450b84bb015a473407a4003803200cc51b8393079600bc2de837306e22894015814d0106143400a819b0c7a454420e800280670e4c00c83cb07720db41e987a1144a46a49f787dd005600bc04e8757226e058c040802500b20bf414c80e900a616341c7820b1a2a02ac7fd88f70e260d1401992a300f9006605c80190cfe02149f7834b0e86258c89b8343013a020402c829901d201f4029820b051e3fca05ed17724010216186801986960214017801909c64fbc02b92db01c9021601792f3024500661a5867f017200ac0a6802f020602141c9808d0106022428681990326067c05e81210032049413d401980c219941268967018212dc2f786ad064e040420184210032071205ec0610cca044c4b384b70d5a02f2089c0610cca16244c884ef017b0c9c08090b91f2a3d3405e81c4820703dc467408586960214081811303c60aec02c411382aa060c08992450409060e411914f1cc1055601786ad064e1dba081c085069602e4015802f27de015c6d487bd078e170c3cf810300c2044c313903b02aa39e4759830303060aec10581e8830707b433b821882ab089c803411380c239842f28fa1044e39a2081c02b005e51ac17b84a1002611546d9914f02260552042c34b029a00bc33281030c3e1874310808503060c9c4ba41838a8e07c42774103869600bc8c5885500ae03963de85c3092d02f60e782a0817302e40bd819302e2040a05cc0e50b7a00ac017812b0252074c05c80bd01ee03c40818741149a12ec0f2819d0a7630ec0c186ad064e16941bc8539015a12748e681f30df6500c0f041f384ee25d20f2c0e5025203c40e9810309761d0409580bd005600bc0d1948303ca10744a941d381ca00ac0a6802f025604a405c80bd01ee03c40138741149a0c8c25d81d320ea079461d8967034607841b2853b030609ac4a79239064e04040308eb5044e405a0f2c4bb0296) (ReplayFast.packedGroup 6 0x5c69138170844f1eec113428b8c3e0cb204dc5bd013509661c7875f04b2212a144c7d926d6007a0aac15503c50a0e22284f909ee3e0a135c26b1f2613f485d42798a8a1e6a13acf7f088a13ec81a426f84920e4c1da838081cb3e2c84a84fb2131036e07280da84d3297413441c583720712134d39f02ed098e09480be84c3177c137425593062252127c0ed09421bfa121c64302bb0574210420f826e04ec0d141e7850603120efc02f0f720f4a062c0c508b600da0eec4f302ba4ce20c4d0210dc241a20bac1750c0a3f1a0adc4c91685039e01780e682ab05543d086d700ae0ee49b141558dae1e8419080bf005e079c012414f99ce1c5c642412583122bda081c45904f200da076c4550c2600da073d39f017e1ad40bb40c787d200da059c0810686029405981db02c502ce00187272475029600181d280c3055431d81251aa100ee9a3802e806f00ec0308cb9006e4a7c5b0403780c232e401d80a5182227fc01b40a580c232e401d80a519560f6c01b40a5816632ec01d806119721eec0528bc3076e20fc2c88cad101a4d8c63740a583b60292059c0611972037401d40618076018465d893f006d01860308cbd00761e8c01b85bb005647945b0816121de34a46458caf0b5e1cdc60c88f711f2436c3e6890519564bd429385450a0612c465640a581ce2b72030c03b0b7200dc1e287b30c12177200acec309f63c1a005c003012500261c994091eee186c08140058d62014a001c0ed2746018407680b301da46e4002820f00c2053c00180ed1a521f641db81b3001202fc0ad87a107261eac2e2801303ae438c0b080d701d20b2c1a280c7237e077c0ee8255001602942c683a7070e0c6c41a88390ff620840de9055052a050416b82450a8e0fe42779397246d001607691b901da223406b814f0f62078c91085c70f5a018400183b7001202fc0ad87a10f56022c0638015000a1cd43cf802500b20d3417e401582da171c3b281b303761e640b5879f0be6128424e92ed0af236cc2d2400580c203b43d5808b000602fc0a787b103c60b141db9221111a171c14487ad0eca34a40d9815b07260e04108826d000a012c1e58e611ca248bca0084ef002908463d5808b2301031e0639180841f056c03e420ba372083a030c0ed000634a405f93a3237211fc02c82b900c2078c4088757013a22ec074406185721b5c332806101d2082c7f6415ba73e03b6004800302ee02fa059c08b0f550026001874d0d72053c1c9800d00121ad40a8923f21ea2d8c1a5870501661584526847d004e1e440d080ed00ce328416a91bb0561053e0a7815a82cf4b340c0414f8212053ca2d817682b7000c05f414f9bca0032091c391068d03ee10881f5064e320c07d8ac7029e1c2c0048122829f4aa42cb812383b62d2a07dc327029e048c1da922b01ee03ec0b3917c829f08440fa8c83064e30e40a7815b253e090a0a7cc770b0e4b2495d8b4b190a0e3c1278c7f0d62098c3d18c73092a19d40a7424fa57632149f78c7705361eec4ab88a70a7e152463989630e1631bc40a884f2889090e61c832702b60a6c3dd946927e20f4c15281ff033e04120adcc09064e320c63b858718fe0a8c33c8c851a1e1ecc2a493f118de1aa43328655214103ee07d922b060a03dc046815b103e19943194211a3720c9c6418c391a521c2c1088c730b7617d41ed8c7f08c6164c8f2816d1a5230e494981b327e21e843d980c9190a1d5c2bc86b1109e12fc28890b2842300ac5a58327190634a438588a101ae31dc3ee8ac7014a084463783e90a560a3c60489ff18fe10f433b8865108238b2108c5490536343c63f8351190907463dd8568816b31fc683871719c50216012817f03c60744298809304220214053810901a21edc1cb944d057e3b1c3ef80b4810b1edc04283d284231ad43db9363076e05da0e8c025274a078a0c2c059056a024a053c109014d05fe1498024814f26ec053826082cf020c1da837506ce093c1e5850d09760742081cd2305f5040668492851949024685790b30dba410a03cc3b507a20d9c02fc029076a03dc39f4029876a090c01487a107a60f44195817e80a31cbc5c7402980520d540918029076a4da493382430e6a4874080805f03b202445f88d0d1a2a23dc3fd946910a23f4c3dd8367030a4bf467282011a4641540288078812300a4080812300be0e1c933858f0122059c081828d02862f542a2815a83b317cc26a416782ce0616956802882ff0d9c97e41678122487412183b500524da408081230e6a0d243e383cb06ce4bf410887530be608040b386d705b20ab2048c123048600a49338735012200a493382430e6a05fc47290d703d6342468a8bea82ff05fc4288185055230b20bfc17f0051017e02f802903b22e2c0f5c349114d0766014805f02460ed49b48b8f04861cd49338b1b1722345447b90db1a862ddc1c48d6f04ea2db2080c05f024600a41da936904861cd40f58101171e2e4468a88f721b6350c3f88b76820307ac1348029076a4da412187350202343468a88f70ff64fbc36b812300520ed49b4921d1862076466a8593266e15b4332807883b349ac3f88ce4820307ac13486d7005216d41da936904861cd490e81d911ee345442883490a7e05f40d392f5227a04020ecc02921b6212c6c286750fe2048c6a182ad03b2307a0f5c26900be)) (q (ReplayFast.packedGroup 6 0x90a051c0a3048e0adc41e4145a2821f6c225812a823b0324490411b8eae027476f40ff85c63db2038d4931d91015602a8f311e720a3c7a4405580aa3cb41588f3a80ab0a341518f32801300241728115023a002c0a781090536472c72b91b3014a0724068400980aa0b9408d811d0016053c07f81090b6e0a6c8e583ed001219941258ef71ca606bc8d8939305c20344a168d310346088c1da834b072645cc13789470ae21e6428d40098016053c8e5829b05ca03fc0848071035e46c49c982e101a211cc1a5800880e3002c2db8543029e09dc2b487b30bb20a6c02a811b01fe04248c0821d014a01c486983911cca0db40978ca123e901c6356818523310156172811b023a002c0a780ff02120154038814505122b7c14d866504963932144c109029e002c1728071028a046c8c080a5031a0f4c3d9821d85e23bd475f87570fb213ec77f4145808e472c8d84071822a047472b8071022a02940a241c98f8e25ba0a2cf2b047e3cfa038c11500e202942f48f2b044a3c6a038c115023a395a02ac2e50016006c007805500e2057c1a58e65114e25ba038c115023a01c40368e5680e3053c005859104820b9408d8115023a07243ab8071028a01a474f8e5509ee39720e4c17b1ff101c60058109003e0a243ec936907a60ed405284c71c7e1a84066405580aa0b9408d811d0016053c084806700e201bc03981a705d20aec7228e411c8e13e40e491f3043a390a0e4ce471c9a072415142e9a3960332172c00b003b042400e42cf945e318215fc2bf1e063bc41468eea857f0afc774828f1ddd0afe15182b11dc9061616280b480170afc005414f81fe053c2a48541021200640bb414f829e061416281e2830b053c167811d0dae02143b582e500060612172c3950d720ed48d490d3033e0c9c3568ea8859f03fc0bb414f821214fc00c811b022a03fc0a7819f114e199429f8109033e0f4c3ec87b3114e06542a282cf05a2092c79f42d1807e385a167cee11dee3afc1678eed051e13f47738eff03b2112a167c889045a3b4a0a7c115023a03fc16887bb029e460472b87010a66093a0a7c5451cae053c16742d1823a03fc332824b1d490b3e08484db07ee46049c993ab0b261a6498842c38df209f2160c5b703ee234447a41f78b6e1ccc47491a0835b0cfc0d640ff83ee0b0407f85bb076e39420fbc1f701fe1eec2ee80fe858303fc45381f68577047408d8e4a855b15d463082c317fd07de8dc896e81ff000c8dc8184812b025407f8026839318d4168885d059d06b6444833c8327371c31d414f8f7647c414d86c913f904e617280fa814b06640c980a523ca49c4072808d03a204e417d8b02827302940cf85dd029e0394046834b03320294938819323ca0d240cf83430f421ee43d987d912c604e45a58681176904e693891e5035a2c6c54f8bf3177a2fc4162873705964ffc8248f8317aa13e409c9034835b49c40d686571722076c58541ad96ae076c569414f814a0bcc072413988824572072c0a505ee199400a80c1057208dc1a58199033e064c15d86ad1a1e16d493891e502720ab40728b91029e339c0a18f7082731ab463b80fb21723dc42629085008a07da072c19f0326343c11b81c90696066415d86ad0b6a49c48f28349055a0e243d1813916362ddc5ab872f035a0ec42d98d43059642f407288e5078e0f249fa8570855b2fc41568b8e8577164487084b30c0614da156c6ad19ca050c7b78f7103b6130c3468f65011207de97a8402827308dc1a5834903321fc43568139192e050c38b8f708273067c0c987a30fe20e1c0d58d0f046e07241a591e506920d0c1d582cb27fe2f542d980e50abe4acc1e383c90ae2091401a88e523960ab2072c19f0f461fc42da84a70e6a1e3c8e588f721b60ab2060c0a5002a08dc2da82f70cca0d2c0cc92710692064c0cf834318fe2e2c6528d070596030407292c114b6338c2af93ff0f424aca072cc7f00da2a0c8e582e919a2365435680b519c6050c0638f66818349c45c5834b18fe08dc2da83492422148435680b519c61fbc0a189a4802b02940cf91cb05ee19941a58199014a064c1a4819f002a0b0447981390182039415d90a68183067c0c980a506920d2c17b8015058204e404180890cca234421085b7007601742f785f9129627743f28121040a03044a180b503ee3f6a09cc8f323ca0d0c09c82ff057231fc6848ca50bba1e8432b42ff857233ca160cd0f12c50aee332927123ca08ac42c8bdd05760bfc7ae42bb85760b0462b830518490bfe0d78f8f039e3cfa00ac2f703320294938819323ca067c40082ff07921ecc4b180150607092c180c2b91605005600f866501ca01b47cd808f084200fc2f78941039a0054781424b82720ae412542ff833e177405242fb84962faa17cc36f281a060217bc0a5033e0a6a179c193033e0bc62d3917485df16d422082770a390bae27d8ebc85d3011420182858b220a1216cc28f20f90b5e46880eb00b90b5676889371d8d059e1b7836302cd02961a58003227a00041a580a485a3108c17842cf8846104201bc433006d0ae632a8036856b10d401b42b1886200da03fc07f006d0aa62178036854b10b401b42a3885600da14ac429006d0a3e2138036851b109401b426b886e00da072c26b01c906260c49064817319d405c4279889209e20f0c2dd03c1) (q (ReplayFast.packedGroup 6 0xc18e80930136028c03e82cb014e23dc68a9357013a1abc05081bd0ff2200c01a88f1048a091c2548059064e02c451e927301de07c402640a1800a02fc050812b0c8e08ba053c58f03561d7c3fd90db1326095c13340a3803a00cc01e82fd01d2014c36b80850b1e0e3c00280bf07220d2c869836d014629340a4829906b20c22051ca13164e03ac50e409b803a00cc001803d05fa03a402986d7010a163c1c78005017e050404d83910696434c1b683bd03fa0c240ca8713142602ac5258a4d0531026e0058081000a02fc03e8143019e026c0a9829881370b2c2c7838f01560b9ca2c404d896e14ec0a5820d09d61c2201ec6d7003a0214019858f071e06ac3af800b0102014c0748003063a16cc04980a90cfa4c4c503849511de0a6435787d104ce050401e807d0596203416f834f019e091402c853b076a49cc72982ab0412193c0f0831a807b000c049839114160d2c02c8247059100ce0b1801d0d7200141498033064e000c05f931f0dae0214074809300fa0bf412d88eb10560bb2019c00314b9007690e801d0f4251a200ec7430016001405f802900b20c5c001803302c601f401e801d05fa0d3c049403d8766001405f80290692284c1e58365009a03ac50e816f00790136093873b007900ce001839528be08ba018c7010dfe04a409584a1049e040c6d285470a6500ae442800f17590076002817e80230114192400b80660016008800b0e8600149d18d29013a1d5c8214005800a05da008c00d02c600449d1816880230c8400e87ad0006042400880d1014e058c00581db010234a408d401d8006042400880d1014e002c35483191db500460158011003a058c00180930062033c02980e90ec20b2c1d5829103060162015c16300060c840aa81e30f5a00ac0bb4031a74605da008c32102aa058c001801d05ba078c0ed80110f5a0204015c0250056024a008c599000637f43de8081072e06cc1db91b90f5617140eb84b500220ffc0b5838104a61a24862402ba372028c02c401d803a00ac0aa81e300060994006816303ca028c105402b849601f200ec00304d1003600e8005800a1ae4005800304d20c9c3569040800b168c002876b021247c406186d70109001608480050f720872002c109001a00142d18763072a061c6d5871b003100363dc87b703c60424015800d0ef6090c15e80e70062013400080050f5a168c3b18395036209c48898dab023a1ae400c8b630136475c2318707282e02b43988067021e0f1c30e80b3047d003608487b901ce168c1ca84ad001a00ac08480050f5a168c1ca91131b56475c231848b00e6019c076863f25560062018c7b901ce0722002c7b90f6e078c084803104860af4143896501ce1eb435c81c510d24ddc06c86d5000a3c9a018c7b901ce1eb43db85a3021206c400c800302ea2d8c01841758ec61a6c0e584b902e900c61ca84131b6200c4a4083b523c50726084800c823b16f400c40bb8b2647c43d084630b6e08cc2b6811d0175070e31289988373489404f86250d6d04d620080ec822f045c1a4802f02fa070c9b2917f2465045e017854102fa045c3a7892706920a2208bc7bd28d100be01787f1243a00bc29f91cb022e05f41a481a7128a2e9456f8597061a0e54a434117805e14fc2de817d0fca09dc8e5936514b60adc0148d7b022e029406292e50209045e2de802f0a7e05f4014921d1426008c3f281a7128a02240af8135076600f2017c02f014a05f41d981b9017e2d8c6948176805f0d241d981c9243a0ca429d83270d5a00bc05f800b06920ecc0be8e8b03420c9c35680bf0016000c1e581bf022e3b72017c00306920ca429d85bd02fa00bc90e89151fa60684356832706d6081c289850b02560bcc2448686865305f41a481a685ff0ae405a41b9810600a417f8fd282c3035c3a18b0a81af02fc3c380d716061eec0b088a70696177429f8545033a04943ab868d0d5a3dcc563814315e1058606b8b0303d602fa06bc38f15ce163433b87a31ade239486b80d7092a0584573858d071e1e8c33b84951a522a7a0b0c7a315ee45e40b040d781ae1ac40b0c3c1153d035e35886af15ce0e3c3d18d6f11da206447290d7100a19dc3c381b91a2a035c092921d06922b0456387c7156207344f640d79a2a1cd405f853f065205844a480d700b90ca69b280be864b012c0954323813e2ac218dc16127920c6c06b8808862340ac158903a861b1ed400642e5839e0b945ea42ff86ca00f205cc0b90d5242ba141c95d270a105213ac28304e908fe80f8e810552408a07ac4a10df6250c8508121207a124466880c1047e03d206dd07b21420a3c84640d581b60352161c3930585036e0ed80da85b70b6c0124295852a41dc74b82a520e10a5617f8037052a422217fce9d051a3a8a17bc2f720f507b63b28763019241d427481ec85ef423414a8ea68327164c0c98d4f0d96047c00784210e8d0bce8478ea9052a41f2178c3bb1112411c8ec42bb9e82073c15d42e9856a3a9a172c0c717990b8e2da87ef1312296a170c1a90faa031207ace251dc1035606a8b2d0cf603d215dd09d211a3c747c842b7a44e185409542899af60cf2125c0e70049090e02c821d12ca4c541da87ad01ce1ae45b18019206609c4a0b8031033a063c0a383c310cd0876073800c83930e5c1e540cb8042004c065418580e6) (ReplayFast.packedGroup 6 0x14cc45f818d02ce030c1e489410d51059e37b8166831b497445f81a882fb0f24061894082cf031406f8fbc82a30d8c17c41178dee199207fc6f70175028e05181ea81d32364429812881bf043c00e40d583a202c4045800b081604740a0820b03fe14740be81410166082c22881450cce146a058c00b081604740a0820b03fe268428e40af836e037a017c0d512b5008e08e8092801700bc07480230ca6002a011c02f023a08d40528141004634a402ac163060500be08e814101d202ec105802f0016111c28d851d02fa01540ff91fa80ab1bd40fc402f823a01541058141014a008c017808f049a010c057800120ca087c80340af814a0542035c97f01fd015607480a5023a0504034945700da021c035948326e200bc2af80b1022e02bc02a90031f16073c83183131779045e08b8167056208b47ff4167845a400208bd05b05624182074c149008a03a4316820c81d3000408b8141023a008c07480a520bd045e1458141023a008c07480450472059c047806b022d059e11c828b0282047401180e90496082c0be8989022f087c80140e9808a01b4220808e815f19942908641028203a430640a3814602bc83c40f5822a40aa057c28d2115028e0f582a3056241c204bc11d017605ac05480a7009a05ac0a48097011a0474062811d0416050404b818d0a3a085c326819902d6029c054816303fe1aa43e381170cce49643aa400b823a002a050c9612075025e08e8097014a06ac0b580a70292070c0a08023017602a4026816303fe1aa43e38063001648d402e404d8dee013204bc11d02d6029c0a480971f7a509404b814902d618940538fbd023a02ec1058141087e1bdc42a851a812f047405d816b014e02a406286f70c36252c792865c811b013c3ce40898446062c201820f048d017e08d8023814206f4052808d0112020c0b181cb07a602fc1058023013a1aa42109107060a053423e86490a1a4bdc02e812102cd008e10480a507a602fc0b180a10112008c8a59107060a07cc05789170956473c1ad8204804706f40468203056e008c05283d302a2058c05080890106028c0f980d3047e025c046802f0fde02941e980bf01ea017c4a19273059d017e046802f0fde02941e980bf00bd03d618880f500bf017c8e79249130103d64a19273185a0acc63040a3856e049c07a84a112863344616867d040d028605181bd011a080c15b80a103d741dc844828f2135028e0de808d01460a8c1468203056e028483c400383d6000a089c11300050936171800284970bbc00141d183a2000a123c2850005032e0658002848b0b0400141f783ee000a038c0710005090e400800284830904001423f85ae000a11bc279000501860308002846b32fc0014233a342000a117c2a10005089e153800281e703cc001421d852e000a10bd3650005085611b80028047008c001420d84c2000a105c277000508261268002840f089c00142038fca000a0ffcd0f000507f62b4800283f3105400141f18a7a000a0f2c6e90005078e4be800283c30d5400141d38536000a0e5c5d9000507263a38002838b223c00141bda5ea000a0d8c9710005037606e8002835713c4001419391e6000a0c3d3f10005060e457800282ff4aec001412d825a000a0bbd271000505d6443800282df1ed4001416ba552000a0b4cac90005058e453800282af07e40014155853e000a0a9c92b0005054645c800280bb0174001414b8bc6000a0a4c7f1000505162ef80028287120400141418b6a000a098c5d10005047e2a28002823b14fc001411b8b6e000a087c591000503be2a4800281d31ebc00140e78b72000a06cc5bb0005033e3dd800281871ee400140bf8f66000a05dc5dd000502e62ed80028167175c00140b18baa000a056c5d3000502ae2cb80028153165400140a78b26000a051c00325ea02343f280a30562028484540a3856e41c2050c0030bba227c8e3409d8076252a04dd045131642a2049d1cb00050046001846301760042042c003002e16dc2c980f70262179a008c0030fe2164c2b688310926004497140818006164c2db8081111e048407186db0289020600185b700da10e412e86da80fb41fc75582b5214d01661548eaa80af343439b8ca6807b000c23185930b6e064c030948f1b8e047c7f740359a9e000a019c1250171009602880fa802f000c06487a1002d00768ba800280170a0c0014005a3e2000e0018005003a0a4c01990d302a20ee40da8de48007058c005831f000600740aa81e3000a02fc1498025012600d4014921d00b2074c12a4035803a000c002829305b600d41a58a0b007900d6005808101d20ea400e81550006024c0f180050526009442588e5071e1d7c03e82cb04b200d402c8245003a001414980bf00ae4bc43de4057803a015a01ec03d003a00141498085042a084c2f7811f001e080c11a4085807a00740f18005017e0abc739808d28960ae480a904d044a41ba01ec01d000a02fc04d86650052021404d803d0c8a48745b18349042e37e400d800f060d026e01e85e91b760014131403d807a021600e800502ae02fa029c3b321aa3f4a01ec03d020901364a58f14807b001405f812b000636fa00ec01d0f423794019c005017e01f4001809303fe4d6a00ec743007a1b5c00e80850066163c1c781ab0ebe001405f800b0526020402980e905fa)))) (q (q (ReplayFast.packedGroup 6 0x3a44428019001e0334a4783f7013900c6033805b019e00c202dc05b007e031c067811b017227f407588d080cf019c01f405b807e016c0768067833e058a02dc533019e1c0201fc0c700ca006406b8081007e01c40fb806700b606ba038c0d700e2028c049922680e3020401f807107ee038c05380ff12d202ca071c081007e031c032801901c501c6040803f018e019400c807101c703340d7824480e3019404080d700e2019c02dc05b023607ba040c0c701ae038c08180810175038e14a82190205035e06380650032024c03280cd084222142f79489018a06bc01f8244818f04740e9409d8d32044a016c03b0059020644f808080db0c3c036924b05a6046204dc187113e072204cc2350031004e05380e3090e4b8c04c8013001e097a040c463023628040e4406b80d6526203ac1c9038a00d4449833680e701cc5854035823e020401a819100de06540cb809b241a058c0b48123230201d204dc017006a05e408f8081012e489c08d804b090a490c6ad85f3131d016602c90a6806b047401a409989063ef203ac6ad0d1a0c0485240358132020408f807508064b8c01a4075823e02040cb809b00ea06540078463241a10042f787e71cc5026e0408195023e029c2018401001e17bc0cb87e7122101d60408017032e065408f920d0eb6398c03a87e70bf617bc3eb92430af2036411140998102065408f920d0096490c2f781970e56398a037c081032a047c095804b248617cc3eb92270252005c0378d5b044d02060ca819701da14540634073951a035c584406d86120c3c1cc924a806f047c07782b70252047433280ed00e612842108143013a1934008810100f900b6378821c8023004404c89430252128407680ef241a02644a180110252224c08240118dae03bc01b80110cca00b406d8943010201b446890b10f4202b4064892281331b5c0778664802300dc14580110136020681e86e72141004607786150f420324008403781de00dc30a80810ad603243d08182810300dc077861500230044040403781de055c356889712861b5c0f680370dca42940cf81950fba3e3c0fa81cf135e224c79f4037928640ec04c8dcd0dc601b4468809b015a248a015c03700560bdc078879b07ee012c01a40f181e23a9c152811f213903c6015908c806f00ac75390a105524232015c03700560ba485040eb8156029c06640379d4e00ac07580ab01520f9c0898643081600dc84e8519023a214c07486651e82234c15d811114f6058455040eb800a033c332402b805a03c407b802b014e046c23180350226012c075817521420fdc8af889f140103ae0758112805703c401580f79c6637fc30f8684805741ec078802d01ee00ac117879b214100ae01590a081ef126c07880d3214201940038bad0096027c08580f582b22ac2078cea720f609ac84e802d01a638740788509044d03c601680d31c3a038c269822681d7047c08e80e3806a089c02592430be617bc07c84be81a7047c08e89b080b301648484099822a40ea032c11b00ca04b40de82b6812f043c053922680cb01940e9866480cb017c0624047808e0cbc094806d026212ac0938099007e009c7e3803b00ca034c08e819b032a108409f92f712ce17bc1b282f480cb011c1978129067e066c08b4047826203ac07b8097008e0194252856f01c614340cf81950cca232c97b92f90c15038e08f82b701c1019605687a10192019427980e3023a22245554065808e025c07580f1015a1e840648573150606140ae85ef01ea004c08b80d30256067c9248064822f04c405681b520ce431a07ac0ad0f4203242b980f10936047c12f4047812e066c07580f10256011c013814701a5025e07580f1015a00ec3d080c90e8203d40138117012e482409b84f301c1025e01d80f101ea025c07580270076045c07a8741026202b43d080c9023a047c0d084030242245c332894301da22242798a83027a01f43cf834102010486332812b04e609b405687a1019203b4279813d078e0e0208bc1210302067c88340f58026282204bc0f10e8203ac05687a10192009c09d84f3032a1994076811f02e100ee04b803b02ce04c4061894b0cca3c740ca80ed0c4a101c35140e18cca03b204bc6f70076059c04b811f032a065c7de80ed018f2224739403b819e059c01d811f1f7900ee07081670262101c063815100761a8c313814d022e03b407a8127065e22f401f80ed1426067c0cd8703055d03d607081670262101c063803b0d46189c08b80f482a303840b380c7022e03b409884070d521a9c31380f50466049c235803f142a034a08ad031051e40aa07ac0ed013a03dc0cf8333055d031e0c681670f4203840a8813103aa08cc22e832f0d5e227c08f8675018e056c7978f87039e2f545e6858508ee2104463811501ea2c0a08ac6eb022a2a7a0adc28f1f120b9479b40c79f1e3cfc83c81cf17aa031c573811520750546070816702621994076806715be39dc168811d023e00640cf800103f60c3c0a8819905fe25fc7b490791146056a0ccd0a505b2423a0a8c77d04f605440eb919c81c30384061894a81c303840c6c0c30d510576039815c81c3102c0708167023a030c05f866502ce04c4444842100e6233c32484ab0cda1a8c313828081c3002c0704167819e19940b380c50146025c03684210486252a0b3c0070c4a) (ReplayFast.packedGroup 6 0x1f402c830301a638e408d80128023002400180ef000200441a5834901ca00dc332812925be4cdc9b08280802300441e980bf000603bc00580010cca01bc00a92330eae006408082b913650066836900b044a410a00ac1a100124be48bf864a8023077c1e98009000603bc000819b025219947398d7b11260724023400d8006002c000801902de05dc1ca931f03363f4c01b4009800600240bb819d047500261da8003023e000400480c3258a4d8c0c381528013003400180ef002e004400480a7076a047c0058001030e434c00a83c9003601840898249241a09f200dc6750072089c0dd826f01960b3200ac0a70f8e24540658061059a089a006cfd3000603bc005800d069200241da836505e201d2006c00301de0032008c009000603bc51e801b0109002600180ef023e002c0008009005201e450580bf00761ab43ab8011020202d485a400983c246e40018073029e002c00080090f8e21444b1803f2085002606881cd004d000e00a805f0006002c05283d3017e030c00c809300e5000e04980090236000a004c00b002a017c05283d30fb202fc0618019000250b406881af07261f1c4458fd30eae00240e0827504fe0c546548ca7194a324c0868c408007000c005801500be02941e980190002007404580430082199401d809f034a0734005801500be02941e987d9004a0afc1d98fd306ca411a00ec00b002a017c05283d30fb2030c00c8001003a00ec8a58021004a4e8c7e98365004e0ab4982808e8043002c00a805f0032073200ec0df003a008c00a800b00be02941e987d901860064000802124921aa401293a3243a1ab4013802d1dc63c2409c8eca805b17f41f98032804f1aa40178eda804b030c00086a9017e002c3ab80091dbe3b6c080823d00ad008600a80870016017c05283d30fb202fc06187a1003200041c987c71fa6084c4b787570041008e00a8087014a0f4c05f80c30016017c00c8001039a0e4c3e3914b1fa60f2c031821312de01341db82fb0142062200ec0150016017c05283d30fb202fc06187a1003200042f781d9003a00240f48021039a0e4c486893c80433b7c76a8ed1020208ac02b822d006100760058015014a0f4c05f81d90bde0ecc4308053016e03f4a3e40038016005402f80a507a61f6405f8019008a300c05982030f3a05142019225087217bc0ec8087003a027c8d981cd000600841b1802310c2014ca3e88930fc1008e00a80a5001207a416a402187a6002c7e983cb076a008200ed42d0586034200ac051023600541a48fd3243a2d8c0d481a7122a0dac027813302f2009c10d815e802b00b400e80150fde040a00ec09300a2002c3ab8da9017e09040fe810f08010056016810300a2024c01181a309ce246c016805b0696453c0c9811b0396002c000801d002a080c055808d004a057a011c05100b60d2c8a78093001600040c7817700ba1f743d5804b0176005401183fb02f9017602d818f02ee01dc028802d0696453c0c9811b0396024c00580010316088c044801d04061e74356802580ba12844a181010049017608d820303fa072c049805100160004a35805d285a06e4011405b80a2002c0d481a7009e04cc03b87ab0315014601680c480670b14616402d800200b401986648093460407a403384a20072018c38f1af20122016c00b0002003421f81e503fe00b40ec81e6805b003401681a700ee046c1018093035204cc05d80310326090c0198fd3243a0e4c0df918100e500ce005818b23720082016c00d087e00041a481e70fde18840824025812202d44ba4023805a03448c0400d80021992005c00b00020034332400f80a21a32006c001001602c400781f8801700cc0068023001a002c205811d01aa028a011c02301aa1852006c00d00b60d2c034914f0692085408e81410406082c356824d004a1a341104025823a019c032400d80d2008c02d834b042a0504084800d040605ac04c91810d5a033404b804b012a01ea006c05b06960854694814903ea076c006802480a307d402880fa80d30474062405183b6014202dc11d004601a408e81a702f6016c0a0810f096602bc3c9406985c2019e08e80d52849016e2b1816a8093324c39b8cd6807f08ac09281db17ba071c5f94033821e047c00e403181e60192010c0ef01e60064010812f01b20edc0de83cb07260344108802d8186033c0c98032804300b4077888b004206a4099818b00ee052a016c0ef01e6006401680770062222c0c580930186064ca1691b300e500c6016827f01e604bc9cf83b707960e4c305402d81e603bc49c814b0f5604ba010c0f301de01a40e08021020e111c0a5400f8cca462c30f81f0800f05943e487528007000c00388a91ddd001e27b82ea80073b1478284f91de500060e881630006000436b80bb005a030414a81030dee06c48c08007001d00b60018163018e1b5c01880c1005900c605d8853113e0172016c0c700060314049801581be26c2007c06502b20c8a001c001018e000c095801502c5000e0678005018e000c00c8a8d0152029c0b08b08800700040b1819f2301000601f811f0062003c001819f0336020c06e80bd00da0a74000806b01f64104118906a8007003c094803102c6000c4ac8dbb0209003e0638019001e00c404d80d1005a016c024891703c5016e8d881f6801f00c401f811f018e)) (q (ReplayFast.packedGroup 3 0xcf4356800f1af63e5427e9096800f0014008800d0012000c077811f0016000400c803d0032000c00581d901de00043328015000a004c008800d023e001c0178401005606540d680da80334fbc00a40178022003400180ef0002199418190a6802b000c0068011002a03bc0098054802b000c07780010cca002c3ab800d002200fc85340058152030c00240138692002400a91370025005600180ef01ca0d241a58011001a002c000896327b636a47c6815502fe1a9410080a701a20122009c003000203bc33280e50692004400581930026049403f82288027000c0778017032e447c000866501ca0044006811f0016) (q (ReplayFast.packedGroup 2 0x654077800101c1003e06c81b308c615e43eb825f0a220722006c01307a5001e05f81930cca0c2c6d4818702690016002801300220034001811f0002001c07380bf23fa321c356800f072602e405386a9005e42b2003c0110016001400f8013001a002400180ef023e000400a8007002e19941818035058e) (ReplayFast.packedGroup 1 0x2400180ef023e002c000800503664e8c88f888b02e605b40ca8007001a1e8405680c9001e07740088237006900460018005223e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34650 : (runProg 6 (evenMask 217) (s34650,get4 s34650 0) p34650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h76 h80 h88 h96 h103 h104 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34650 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,Z7598,(R u1 Z5 1)⟩,⟨(R Z931 u84 84),Z4564,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1759,Z5434,Z1759,Z1759⟩,⟨(R u113 Z2515 113),Z6554,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3722,(R (R Z7747 u40 40) u104 104),(R Z163 u12 12)⟩,⟨(R Z1145 u88 88),Z4756,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1950 u40 40),Z5648,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2757,(R Z6818 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u103 Z344 103),Z3979,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1349,Z4897,Z1349,Z1349⟩,⟨Z2211,(R (R Z5866 u60 60) u124 124),Z2211,Z2211⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7015 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z551,Z4235,Z551,Z551⟩,⟨(R u93 Z1499 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),(R (R Z6264 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3207,(R Z7336 u88 88),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R (R (R Z7635 u40 40) u88 88) u104 104),(R u65 Z28 65)⟩,⟨(R u20 Z992 20),(R (R Z4610 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1815,Z5493,Z1815,Z1815⟩,⟨(R u113 Z2552 113),(R (R Z6616 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3763,(R (R Z7803 u40 40) u104 104),Z247⟩,⟨Z1187,Z4782,Z1187,Z1187⟩,⟨(R u103 Z2022 103),Z5700,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2780,Z6850,Z2780,Z2780⟩⟩,⟨⟨Z380,(R (R Z4039 u60 60) u124 124),Z380,Z380⟩,⟨Z1386,Z5090,Z1386,Z1386⟩,⟨Z2239,Z5988,Z2239,Z2239⟩,⟨Z2979,(R (R (R Z7110 u40 40) u88 88) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4332,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1535 93),Z5220,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),Z6386,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3264,Z7495,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R (R (R Z7664 u40 40) u88 88) u104 104),(R u65 Z63 65)⟩,⟨(R u20 Z1008 20),Z4679,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1848,(R (R Z5529 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2603 113),Z6715,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z289,Z3824,Z289,Z289⟩,⟨(R u20 Z1214 20),(R (R Z4823 u60 60) u124 124),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2136,(R (R Z5799 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u103 Z2819 103),Z6925,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z459,Z4155,Z459,Z459⟩,⟨Z1412,Z5115,Z1412,Z1412⟩,⟨(R u76 Z2277 76),Z6050,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3024 u60 60),(R (R Z7147 u40 40) u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z715,Z4376,Z715,Z715⟩,⟨(R u93 Z1593 93),Z5272,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z6434,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3319,Z7521,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,Z7698,(R u1 Z102 1)⟩,⟨Z1116,(R (R Z4711 u60 60) u124 124),Z1116,Z1116⟩,⟨(R u45 Z1880 45),(R (R Z5581 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2677 u84 84),(R Z6794 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z322 u39 39),Z3866,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1316,Z4869,Z1316,Z1316⟩,⟨Z2177,Z5846,Z2177,Z2177⟩,⟨Z2847,(R (R Z6984 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z512,Z4195,Z512,Z512⟩,⟨(R u29 Z1483 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z6146,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7237 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4459 u60 60) u124 124),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5302,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z6496,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,Z7560,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3463,(R (R Z7608 u40 40) u104 104),(R u1 Z13 1)⟩,⟨Z936,(R (R Z4577 u60 60) u124 124),Z936,Z936⟩,⟨Z1763,(R (R Z5440 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2519 113),(R (R Z6570 u40 40) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3730,(R (R Z7769 u40 40) u104 104),(R u76 Z178 76)⟩,⟨Z1152,Z4763,Z1152,Z1152⟩,⟨Z1968,Z5667,Z1968,Z1968⟩,⟨Z2768,(R Z6824 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z353,Z3994,Z353,Z353⟩,⟨Z1356,(R (R Z4901 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2217,(R (R Z5870 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u113 Z2928 113),Z7028,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,(R (R Z4242 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1507 29),Z5186,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),(R Z6354 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3216,(R (R Z7362 u40 40) u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R Z7642 u88 88),(R u65 Z32 65)⟩,⟨(R u20 Z996 20),Z4616,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1822,(R (R Z5500 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R (R Z6622 u40 40) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z3793,(R (R Z7807 u40 40) u104 104),Z267⟩,⟨(R Z1195 u88 88),Z4806,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5706 u60 60) u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2784,(R (R Z6860 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4047,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1394,Z5097,Z1394,Z1394⟩,⟨Z2243,(R (R Z5998 u40 40) u104 104),Z2243,Z2243⟩,⟨Z2991,(R Z7115 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4346,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1565 29),Z5233,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z6398,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3278,(R Z7501 u88 88),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R Z7671 u88 88),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z4691,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z5552,Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R (R Z6723 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z3829,Z293,Z293⟩,⟨Z1254,Z4839,Z1254,Z1254⟩,⟨Z2156,Z5807,Z2156,Z2156⟩,⟨(R u103 Z2823 103),(R (R Z6951 u40 40) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u76 Z488 76),Z4170,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u96 (R u76 Z1445 76) 96),Z5123,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u76 Z2286 76),Z6062,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3041,Z7152,Z3041,Z3041⟩⟩,⟨⟨(R Z721 u80 80),Z4406,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u96 Z1645 96),Z5280,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2435,(R Z6452 u88 88),Z2435,Z2435⟩,⟨Z3328,(R (R Z7540 u40 40) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R (R Z7708 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z1120,Z4720,Z1120,Z1120⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5588,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),Z6800,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,Z3875,Z329,Z329⟩,⟨Z1327,Z4874,Z1327,Z1327⟩,⟨Z2183,Z5852,Z2183,Z2183⟩,⟨Z2862,Z6994,Z2862,Z2862⟩⟩,⟨⟨(R Z536 u12 12),Z4203,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1487 93),Z5160,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6193,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7266 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4467,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1723,Z5306,Z1723,Z1723⟩,⟨(R u49 Z2498 49),Z6512,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3395,(R (R (R Z7570 u40 40) u88 88) u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7614,(R u65 Z20 65)⟩,⟨Z980,Z4584,Z980,Z980⟩,⟨Z1789,(R (R Z5470 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3737,(R (R Z7774 u40 40) u104 104),Z194⟩,⟨Z1161,Z4767,Z1161,Z1161⟩,⟨(R Z1973 u104 104),Z5675,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2772,Z6834,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z358 16),Z4015,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1360,Z5060,Z1360,Z1360⟩,⟨Z2222,Z5954,Z2222,Z2222⟩,⟨Z2942,Z7066,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z595 76),Z4247,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5191 u60 60) u124 124),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2356 109),Z6362,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3235,(R (R Z7372 u40 40) u104 104),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,(R (R (R Z7652 u40 40) u88 88) u104 104),(R u1 Z37 1)⟩,⟨(R u20 Z1000 20),Z4655,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1832,(R (R Z5506 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2576 49),Z6630,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z277,Z3811,(R (R Z7811 u40 40) u104 104),Z277⟩,⟨(R Z1199 u88 88),(R (R Z4810 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z5779,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2796,Z6868,Z2796,Z2796⟩⟩,⟨⟨Z429,Z4130,Z429,Z429⟩,⟨Z1402,Z5101,Z1402,Z1402⟩,⟨(R Z2264 u12 12),Z6008,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z2996 u124 124),Z7130,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4358 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),Z5242,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),Z6406,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u96 Z3299 96),(R Z7507 u88 88),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R Z7677 u88 88),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R Z4699 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u104 104),Z5570,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2617 113),Z6735,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z297,Z3848,Z297,Z297⟩,⟨(R u93 Z1281 93),Z4845,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2161,(R (R Z5811 u60 60) u124 124),Z2161,Z2161⟩,⟨(R u103 Z2832 103),(R Z6959 u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4178 u60 60) u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1470 29),Z5128,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),Z6082,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3045,Z7170,Z3045,Z3045⟩⟩,⟨⟨Z750,Z4422,Z750,Z750⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),Z5292,(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨Z2467,(R Z6470 u88 88),Z2467,Z2467⟩,⟨Z3337,(R (R Z7544 u40 40) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R (R Z7733 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1131,(R (R Z4726 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1934,Z5621,Z1934,Z1934⟩,⟨(R u113 Z2720 113),(R Z6806 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3879,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1332,(R (R Z4886 u60 60) u124 124),Z1332,Z1332⟩,⟨Z2187,Z5856,Z2187,Z2187⟩,⟨Z2867,Z7003,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z542 76),Z4216,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1491 93),Z5172,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R (R Z6204 u40 40) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3179,Z7280,Z3179,Z3179⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4487,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R (R Z5310 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R (R Z6537 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3422,(R Z7575 u88 88),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,Z7622,(R u65 Z24 65)⟩,⟨(R Z986 u84 84),Z4599,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1799,Z5477,Z1799,Z1799⟩,⟨(R u49 Z2532 49),(R (R Z6608 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,Z7785,(R u65 Z227 65)⟩,⟨Z1171,Z4777,Z1171,Z1171⟩,⟨(R u103 Z2015 103),Z5693,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2776,Z6841,Z2776,Z2776⟩⟩,⟨⟨Z365,Z4031,Z365,Z365⟩,⟨Z1380,Z5069,Z1380,Z1380⟩,⟨Z2235,Z5980,Z2235,Z2235⟩,⟨(R Z2969 u60 60),(R Z7095 u88 88),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u76 Z605 76),Z4252,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1531 93),Z5216,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z6378,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3259,(R Z7489 u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,(R (R (R Z7660 u40 40) u88 88) u104 104),(R u1 Z42 1)⟩,⟨(R u20 Z1004 20),(R (R Z4664 u60 60) u124 124),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1839 u40 40),(R (R Z5518 u60 60) u124 124),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2587 49),Z6666,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,Z3820,Z7820,Z285⟩,⟨(R u20 Z1207 20),Z4817,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 Z2121 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2810 u39 39),Z6881,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z446 65),Z4135,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5110,Z1408,Z1408⟩,⟨Z2270,Z6026,Z2270,Z2270⟩,⟨Z3019,Z7138,Z3019,Z3019⟩⟩,⟨⟨Z671,Z4364,Z671,Z671⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5252,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 Z2411 109),(R (R Z6420 u40 40) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u96 Z3306 96),(R Z7511 u88 88),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R Z7685 u88 88),(R u1 Z91 1)⟩,⟨Z1107,Z4706,Z1107,Z1107⟩,⟨(R Z1869 u104 104),Z5577,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2660,Z6742,Z2660,Z2660⟩⟩,⟨⟨Z308,Z3854,Z308,Z308⟩,⟨(R u93 Z1299 93),Z4861,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,Z5816,Z2171,Z2171⟩,⟨Z2841,(R Z6976 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z501 76),Z4183,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1474 29),Z5136,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2308 45),(R Z6122 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3049 u124 124),(R (R Z7219 u40 40) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4447,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5298,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2484 u80 80),(R Z6484 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3353,Z7552,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R (R Z7742 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1141,Z4732,Z1141,Z1141⟩,⟨(R Z1946 u40 40),Z5638,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2749,Z6812,Z2749,Z2749⟩⟩,⟨⟨Z340,Z3883,Z340,Z340⟩,⟨Z1343,Z4893,Z1343,Z1343⟩,⟨Z2198,(R (R Z5861 u60 60) u124 124),Z2198,Z2198⟩,⟨(R Z2887 u104 104),(R (R Z7011 u40 40) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u76 Z546 76),Z4228,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1495 93),Z5176,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z6238,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,(R Z7320 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u20 Z896 20),Z4507,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1753,Z5424,Z1753,Z1753⟩,⟨(R u113 Z2511 113),Z6542,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,Z7583,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,Z7599,(R u1 Z6 1)⟩,⟨(R Z932 u84 84),Z4567,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1760,Z5436,Z1760,Z1760⟩,⟨(R u113 Z2516 113),Z6557,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3725,Z7748,(R u76 Z172 76)⟩,⟨Z1146,Z4758,Z1146,Z1146⟩,⟨Z1956,(R (R Z5650 u60 60) u124 124),Z1956,Z1956⟩,⟨Z2762,(R (R (R Z6821 u40 40) u88 88) u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u103 Z345 103),Z3980,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1353,(R (R Z4898 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2212,(R (R Z5867 u60 60) u124 124),Z2212,Z2212⟩,⟨(R u49 Z2895 49),Z7016,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,Z4238,Z554,Z554⟩,⟨Z1500,Z5181,Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z6270,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3208,(R Z7341 u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R Z7637 u88 88),(R u65 Z29 65)⟩,⟨(R u20 Z993 20),(R (R Z4611 u60 60) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,⟨(R u113 Z2553 113),(R (R Z6617 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z261,Z3765,(R (R Z7804 u40 40) u104 104),Z261⟩,⟨Z1190,Z4783,Z1190,Z1190⟩,⟨(R u103 Z2023 103),Z5701,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2781,(R (R Z6856 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4040 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1388,Z5093,Z1388,Z1388⟩,⟨Z2240,Z5990,Z2240,Z2240⟩,⟨Z2982,(R Z7111 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4334,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1536 93),Z5229,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),Z6392,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3266,Z7496,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,(R (R (R Z7665 u40 40) u88 88) u104 104),(R u65 Z64 65)⟩,⟨(R u20 Z1009 20),(R (R Z4682 u60 60) u124 124),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1852,Z5544,Z1852,Z1852⟩,⟨(R u113 Z2604 113),Z6717,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z3825,Z290,Z290⟩,⟨Z1217,Z4824,Z1217,Z1217⟩,⟨Z2150,Z5800,Z2150,Z2150⟩,⟨Z2820,Z6926,Z2820,Z2820⟩⟩,⟨⟨Z478,Z4156,Z478,Z478⟩,⟨Z1413,Z5120,Z1413,Z1413⟩,⟨Z2279,(R Z6054 u88 88),Z2279,Z2279⟩,⟨Z3025,(R (R Z7148 u40 40) u104 104),Z3025,Z3025⟩⟩,⟨⟨(R Z718 u80 80),Z4384,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6438,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3320,(R (R Z7523 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3652,Z7699,(R u1 Z103 1)⟩,⟨Z1117,(R (R Z4712 u60 60) u124 124),Z1117,Z1117⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5584 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6795,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z323 u39 39),Z3868,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1321,Z4871,Z1321,Z1321⟩,⟨Z2178,(R (R Z5847 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2851,Z6987,Z2851,Z2851⟩⟩,⟨⟨Z531,Z4196,Z531,Z531⟩,⟨(R u93 Z1484 93),Z5155,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6150,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7240 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u16 (R Z803 u12 12) 16) u32 32),(R (R Z4460 u60 60) u124 124),(R (R u16 (R Z803 u12 12) 16) u32 32),(R (R u16 (R Z803 u12 12) 16) u32 32)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5303,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z6502 u40 40) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3384,Z7564,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,(R (R Z7610 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R u20 Z941 20),(R (R Z4578 u60 60) u124 124),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R u113 Z2521 113),(R (R Z6572 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3732,(R (R Z7770 u40 40) u104 104),(R u76 Z182 76)⟩,⟨Z1154,Z4764,Z1154,Z1154⟩,⟨Z1969,(R (R Z5669 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2769,(R Z6826 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z354,Z3999,Z354,Z354⟩,⟨Z1357,(R (R Z4902 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2218,Z5871,Z2218,Z2218⟩,⟨(R u113 Z2933 113),Z7034,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z564,(R (R Z4243 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1508 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),(R Z6355 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3228,Z7364,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R (R (R Z7644 u40 40) u88 88) u104 104),(R u65 Z34 65)⟩,⟨(R u20 Z997 20),Z4619,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1826,Z5501,Z1826,Z1826⟩,⟨(R u113 Z2557 113),(R (R Z6624 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z270,Z3794,(R (R Z7808 u40 40) u104 104),Z270⟩,⟨(R Z1196 u88 88),Z4807,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5758 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2785,(R (R Z6861 u40 40) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4122,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1395,Z5098,Z1395,Z1395⟩,⟨Z2244,(R (R Z6000 u40 40) u104 104),Z2244,Z2244⟩,⟨(R Z2993 u124 124),(R (R Z7120 u40 40) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4347,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),Z5234,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),(R Z6402 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3293,(R (R (R Z7504 u40 40) u88 88) u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7672 u88 88),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z4694,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z5554,Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z6724,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z294,Z3830,Z294,Z294⟩,⟨(R u29 Z1255 29),Z4840,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,(R (R Z5808 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u103 Z2827 103),Z6954,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u76 Z489 76),Z4174,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u96 (R u76 Z1451 76) 96),(R (R Z5124 u60 60) u124 124),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R Z2289 u124 124),(R (R Z6070 u40 40) u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3042,Z7154,Z3042,Z3042⟩⟩,⟨⟨Z722,(R (R Z4410 u60 60) u124 124),Z722,Z722⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z5281,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u16 Z2442 16),(R Z6458 u88 88),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3331,(R (R Z7541 u40 40) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3674,(R (R Z7709 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z1121,(R (R Z4722 u60 60) u124 124),Z1121,Z1121⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5593,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2708 113),Z6801,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3876,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1328,Z4875,Z1328,Z1328⟩,⟨Z2184,Z5853,Z2184,Z2184⟩,⟨(R Z2864 u40 40),Z6995,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R Z537 u12 12),Z4204,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1488 93),Z5161,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z6194,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R (R Z7267 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4475,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1729,(R (R Z5307 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u49 Z2499 49),Z6534,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3403,(R Z7571 u88 88),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,Z7617,(R u65 Z21 65)⟩,⟨(R Z983 u84 84),Z4587,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1791 u39 39),Z5474,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2525 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3738,(R (R Z7775 u40 40) u104 104),(R u1 Z195 1)⟩,⟨Z1167,Z4769,Z1167,Z1167⟩,⟨(R Z1974 u104 104),(R (R Z5677 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2773,Z6838,Z2773,Z2773⟩⟩,⟨⟨Z359,Z4023,Z359,Z359⟩,⟨Z1368,Z5066,Z1368,Z1368⟩,⟨Z2223,Z5966,Z2223,Z2223⟩,⟨Z2946,(R Z7083 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z599 76),Z4248,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5192,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2357 109),(R (R Z6370 u40 40) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,Z7377,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R Z7653 u88 88),(R u1 Z39 1)⟩,⟨(R u20 Z1001 20),Z4659,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1833,(R (R Z5507 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2577 49),Z6656,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z281,Z3816,(R (R Z7813 u40 40) u104 104),Z281⟩,⟨(R u20 Z1202 20),Z4811,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2110 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2802,Z6869,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z434 65),Z4131,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z5103,Z1404,Z1404⟩,⟨(R (R Z2266 u12 12) u60 60),Z6010,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z2998 u124 124),Z7131,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4359 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5243,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u45 Z2398 45),Z6410,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u96 Z3300 96),(R Z7508 u88 88),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨Z87,Z3637,(R Z7679 u88 88),Z87⟩,⟨Z1091,(R (R Z4700 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z1866 u104 104),Z5571,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2628,(R Z6736 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z298,Z3850,Z298,Z298⟩,⟨(R u93 Z1286 93),(R (R Z4846 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2164,Z5813,Z2164,Z2164⟩,⟨(R u103 Z2833 103),(R (R Z6963 u40 40) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4179 u60 60) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1471 29),Z5131,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),Z6084,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3046 u124 124),Z7185,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4432,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),Z5294,(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨Z2473,(R Z6472 u88 88),Z2473,Z2473⟩,⟨Z3339,(R (R Z7545 u40 40) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,Z7734,(R u65 Z127 65)⟩,⟨Z1138,(R (R Z4727 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1941,(R (R Z5622 u60 60) u124 124),Z1941,Z1941⟩,⟨Z2731,Z6807,Z2731,Z2731⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨Z1333,Z4887,Z1333,Z1333⟩,⟨Z2188,(R (R Z5857 u60 60) u124 124),Z2188,Z2188⟩,⟨Z2868,Z7007,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z543 76),Z4219,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1492 93),Z5173,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),Z6210,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3180,Z7290,Z3180,Z3180⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4502 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R (R Z5311 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2508 113),(R (R Z6538 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3424,(R Z7576 u88 88),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,Z7629,(R u65 Z25 65)⟩,⟨Z988,Z4603,Z988,Z988⟩,⟨Z1800,(R (R Z5478 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2549 113),(R (R Z6610 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R (R Z7797 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1172,Z4779,Z1172,Z1172⟩,⟨(R u103 Z2016 103),Z5694,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2777,Z6842,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z367 16),Z4035,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1381,(R (R Z5070 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2236,(R Z5982 u88 88),Z2236,Z2236⟩,⟨(R Z2970 u60 60),(R (R Z7099 u40 40) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z606 76),Z4316,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1532 93),Z5217,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),Z6380,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3260,Z7490,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R (R (R Z7661 u40 40) u88 88) u104 104),(R u1 Z44 1)⟩,⟨(R u20 Z1005 20),Z4667,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1840 u40 40),Z5522,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2589 49),Z6677,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z286,Z3821,Z7821,Z286⟩,⟨(R u20 Z1208 20),Z4819,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z2122 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2811 u39 39),(R (R Z6893 u40 40) u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u65 Z447 65),Z4139,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z5111,Z1409,Z1409⟩,⟨(R u76 Z2272 76),Z6030,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3021 u60 60),Z7139,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4367,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1590 93),Z5253,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),Z6426,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u96 Z3310 96),(R (R Z7514 u40 40) u104 104),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,Z7688,(R u1 Z92 1)⟩,⟨Z1108,Z4708,Z1108,Z1108⟩,⟨(R Z1870 u104 104),(R (R Z5578 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2666,Z6745,Z2666,Z2666⟩⟩,⟨⟨Z314,Z3856,Z314,Z314⟩,⟨Z1304,Z4864,Z1304,Z1304⟩,⟨Z2174,(R (R Z5840 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2842,(R Z6977 u88 88),Z2842,Z2842⟩⟩,⟨⟨Z502,Z4184,Z502,Z502⟩,⟨(R u29 Z1475 29),Z5137,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),Z6126,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3050 u124 124),Z7224,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 Z779 16),Z4451,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5299,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6487 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3359,Z7554,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R (R Z7743 u40 40) u104 104),Z139⟩,⟨(R Z1142 u88 88),Z4751,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1947 u40 40),(R (R Z5640 u60 60) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2750,Z6813,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z341 103),Z3884,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1345,Z4894,Z1345,Z1345⟩,⟨Z2199,Z5862,Z2199,Z2199⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7012 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z547 76),Z4231,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1496 93),Z5177,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,(R Z6246 u88 88),Z2329,Z2329⟩,⟨Z3195,Z7330,Z3195,Z3195⟩⟩,⟨⟨Z908,Z4511,Z908,Z908⟩,⟨Z1754,Z5425,Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z6546,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,Z7586,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3460,(R (R Z7605 u40 40) u104 104),(R u1 Z11 1)⟩,⟨(R Z933 u84 84),Z4568,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1761,Z5438,Z1761,Z1761⟩,⟨(R u113 Z2517 113),Z6562,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z174,Z3726,Z7756,Z174⟩,⟨(R Z1147 u88 88),Z4759,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1957,(R (R Z5651 u60 60) u124 124),Z1957,Z1957⟩,⟨Z2763,(R Z6822 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u103 Z346 103),Z3984,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1354,Z4899,Z1354,Z1354⟩,⟨Z2213,Z5868,Z2213,Z2213⟩,⟨(R u113 Z2921 113),Z7020,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z4239,Z555,Z555⟩,⟨(R u29 Z1505 29),Z5182,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z6350,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3209,(R Z7342 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R Z7638 u88 88),(R u65 Z30 65)⟩,⟨(R u20 Z994 20),(R (R Z4612 u60 60) u124 124),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1820,(R (R Z5496 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2554 113),(R (R Z6618 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z262,Z3767,(R (R Z7805 u40 40) u104 104),Z262⟩,⟨Z1192,Z4801,Z1192,Z1192⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5702 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2782,(R (R Z6857 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4043,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1389,Z5095,Z1389,Z1389⟩,⟨Z2241,Z5992,Z2241,Z2241⟩,⟨Z2989,(R Z7112 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4336,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1553,Z5230,Z1553,Z1553⟩,⟨Z2381,Z6394,Z2381,Z2381⟩,⟨Z3267,Z7498,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R (R (R Z7666 u40 40) u88 88) u104 104),(R u65 Z65 65)⟩,⟨Z1042,(R (R Z4683 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1853,Z5546,Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z6718,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z291,Z3826,Z291,Z291⟩,⟨(R u20 Z1220 20),Z4831,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2151,Z5801,Z2151,Z2151⟩,⟨(R u103 Z2821 103),Z6930,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z481 u12 12),Z4164,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u20 Z1415 20),Z5121,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u76 Z2281 76),(R Z6056 u88 88),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3037,(R (R Z7150 u40 40) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R Z719 u80 80),Z4396,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1595 93),Z5278,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6444,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3325,(R (R Z7531 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3653,(R (R Z7706 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1118,Z4716,Z1118,Z1118⟩,⟨(R u109 Z1905 109),(R (R Z5585 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z6798 u40 40) u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z325 u39 39),Z3873,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1322,Z4872,Z1322,Z1322⟩,⟨Z2180,(R (R Z5850 u60 60) u124 124),Z2180,Z2180⟩,⟨Z2853,Z6992,Z2853,Z2853⟩⟩,⟨⟨(R Z533 u12 12),Z4198,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1485 93),Z5158,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6182,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7251,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4462,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5304 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z6504 u40 40) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3385,Z7565,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,(R (R Z7611 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z962,(R (R Z4579 u60 60) u124 124),Z962,Z962⟩,⟨(R Z1787 u39 39),Z5449,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2522,Z6574,Z2522,Z2522⟩⟩,⟨⟨(R u76 Z185 76),Z3733,(R (R Z7771 u40 40) u104 104),(R u76 Z185 76)⟩,⟨Z1155,(R (R Z4765 u60 60) u124 124),Z1155,Z1155⟩,⟨(R Z1971 u104 104),Z5670,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2770,(R Z6828 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z355 16),Z4009,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1358,Z4903,Z1358,Z1358⟩,⟨Z2219,(R (R Z5872 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u113 Z2934 113),Z7036,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4244 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1509 29),Z5188,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),(R Z6356 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3229,(R (R Z7370 u40 40) u104 104),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z35,Z3568,(R Z7649 u88 88),Z35⟩,⟨(R u20 Z998 20),Z4620,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1827,(R (R Z5503 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2558 113),(R (R Z6626 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z275,Z3799,(R (R Z7809 u40 40) u104 104),Z275⟩,⟨(R Z1197 u88 88),Z4808,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5771 u60 60) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2786,(R (R Z6862 u40 40) u104 104),Z2786,Z2786⟩⟩,⟨⟨Z406,Z4123,Z406,Z406⟩,⟨Z1400,(R (R Z5099 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2247,Z6002,Z2247,Z2247⟩,⟨(R Z2994 u124 124),Z7128,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4351,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z5240,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),(R Z6403 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u96 Z3294 96),(R Z7505 u88 88),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R Z7673 u88 88),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z4696,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,(R (R Z5556 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2615 113),Z6725,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z295,Z3843,Z295,Z295⟩,⟨(R u29 Z1266 29),Z4842,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2158,Z5809,Z2158,Z2158⟩,⟨(R u103 Z2829 103),Z6956,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z492,Z4175,Z492,Z492⟩,⟨(R u29 Z1468 29),Z5125,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),(R (R Z6072 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,Z7160,Z3043,Z3043⟩⟩,⟨⟨Z724,(R (R Z4411 u60 60) u124 124),Z724,Z724⟩,⟨(R u96 (R Z1654 u88 88) 96),(R (R Z5282 u60 60) u124 124),(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u16 Z2454 16),(R (R (R Z6462 u40 40) u88 88) u104 104),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3333,(R (R Z7542 u40 40) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R (R Z7710 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z1127,(R (R Z4723 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1924,(R (R Z5595 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z6803,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,Z3877,Z331,Z331⟩,⟨Z1329,Z4884,Z1329,Z1329⟩,⟨Z2185,(R (R Z5854 u60 60) u124 124),Z2185,Z2185⟩,⟨(R Z2865 u40 40),(R (R Z7001 u40 40) u104 104),(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨(R u76 Z539 76),Z4207,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1489 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),(R (R Z6201 u40 40) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3169,(R (R Z7269 u40 40) u104 104),Z3169,Z3169⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4476,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,Z5308,Z1730,Z1730⟩,⟨(R u49 Z2505 49),Z6535,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3413,(R Z7572 u88 88),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z7618,(R u65 Z22 65)⟩,⟨(R Z984 u84 84),Z4588,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1796 103),Z5475,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2528 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,Z7776,(R u65 Z221 65)⟩,⟨Z1169,Z4770,Z1169,Z1169⟩,⟨Z1975,Z5688,Z1975,Z1975⟩,⟨Z2774,Z6839,Z2774,Z2774⟩⟩,⟨⟨(R u16 Z361 16),Z4024,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1369,Z5067,Z1369,Z1369⟩,⟨Z2224,Z5974,Z2224,Z2224⟩,⟨Z2952,(R (R Z7087 u40 40) u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z600 76),Z4250,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5213,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2358 109),(R (R Z6372 u40 40) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3242,Z7385,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R Z7658 u88 88),(R u1 Z40 1)⟩,⟨(R u20 Z1002 20),(R (R Z4662 u60 60) u124 124),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1834,Z5508,Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z6658,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z282,Z3817,(R (R Z7815 u40 40) u104 104),Z282⟩,⟨Z1204,Z4812,Z1204,Z1204⟩,⟨(R u109 Z2115 109),Z5781,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2805,Z6871,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5106,Z1406,Z1406⟩,⟨(R (R Z2267 u12 12) u60 60),Z6014,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2999,Z7132,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4360 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5244 u60 60) u124 124),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u109 Z2409 109),Z6412,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3304,(R Z7509 u88 88),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R Z7681 u88 88),Z88⟩,⟨Z1095,Z4703,Z1095,Z1095⟩,⟨(R Z1867 u104 104),Z5572,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u20 Z2647 20),Z6739,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z299,Z3852,Z299,Z299⟩,⟨(R u93 Z1287 93),Z4847,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2165,(R (R Z5814 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2835,(R Z6971 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4180 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1472 29),Z5133,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),Z6086,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3047 u124 124),(R Z7203 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4435,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),(R (R Z5295 u60 60) u124 124),(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R Z2482 u104 104),(R Z6474 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3351,Z7546,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,Z7735,(R u65 Z128 65)⟩,⟨Z1139,(R (R Z4728 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1943,Z5623,Z1943,Z1943⟩,⟨Z2734,(R (R Z6810 u40 40) u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z335 103),Z3881,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1336,Z4888,Z1336,Z1336⟩,⟨Z2189,Z5859,Z2189,Z2189⟩,⟨Z2871,(R (R Z7009 u40 40) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z544 76),Z4220,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1493 93),Z5174,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z6218,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3181,(R Z7308 u88 88),Z3181,Z3181⟩⟩,⟨⟨Z883,(R (R Z4503 u60 60) u124 124),Z883,Z883⟩,⟨Z1749,Z5312,Z1749,Z1749⟩,⟨(R u113 Z2509 113),(R (R Z6539 u40 40) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3427,(R Z7577 u88 88),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,Z7630,(R u65 Z26 65)⟩,⟨(R u20 Z990 20),Z4606,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u103 Z1808 103),Z5480,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2550 113),(R (R Z6612 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R (R Z7798 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1173,Z4780,Z1173,Z1173⟩,⟨(R u103 Z2019 103),Z5698,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2778,(R (R Z6848 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4037 u60 60) u124 124),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1382,Z5071,Z1382,Z1382⟩,⟨Z2237,(R Z5984 u88 88),Z2237,Z2237⟩,⟨(R Z2972 u60 60),Z7100,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u76 Z607 76),Z4322,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1533 93),Z5218,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),Z6382,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3261,(R (R Z7493 u40 40) u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R (R (R Z7662 u40 40) u88 88) u104 104),(R u1 Z45 1)⟩,⟨(R u20 Z1006 20),Z4668,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1844 u40 40),Z5525,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2591 49),Z6680,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z287,Z3822,Z7841,Z287⟩,⟨Z1211,Z4821,Z1211,Z1211⟩,⟨(R u109 Z2128 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2816 103),Z6923,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4151,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,(R (R Z5112 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2273,Z6046,Z2273,Z2273⟩,⟨(R Z3022 u60 60),(R (R Z7145 u40 40) u104 104),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z696,Z4368,Z696,Z696⟩,⟨(R u93 Z1591 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6428,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3311 u124 124),Z7516,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3647,(R (R Z7689 u40 40) u104 104),(R u1 Z99 1)⟩,⟨Z1111,(R (R Z4709 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨(R Z2675 u124 124),Z6746,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z317,Z3857,Z317,Z317⟩,⟨Z1307,(R (R Z4865 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2175,(R (R Z5844 u60 60) u124 124),Z2175,Z2175⟩,⟨Z2844,(R Z6979 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z503,Z4186,Z503,Z503⟩,⟨(R u29 Z1477 29),Z5152,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6131,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,(R Z7232 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z781 16),Z4454,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5300 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6488 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3373,Z7556,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3718,(R (R Z7745 u40 40) u104 104),Z141⟩,⟨(R Z1143 u88 88),Z4753,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1948 u40 40),(R (R Z5644 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2754,Z6815,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z342 103),Z3885,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1347,(R (R Z4895 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2209,(R (R Z5863 u60 60) u124 124),Z2209,Z2209⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7013 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z548 76),Z4232,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1497 93),Z5178,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6254,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3199,(R Z7332 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z926,Z4555,Z926,Z926⟩,⟨Z1755,Z5426,Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z6548,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3454,Z7587,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3462,(R (R Z7606 u40 40) u104 104),(R u1 Z12 1)⟩,⟨Z934,Z4576,Z934,Z934⟩,⟨Z1762,Z5439,Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z6565,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3729,Z7760,(R u76 Z176 76)⟩,⟨Z1148,Z4761,Z1148,Z1148⟩,⟨Z1967,Z5665,Z1967,Z1967⟩,⟨Z2764,(R Z6823 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z347,Z3992,Z347,Z347⟩,⟨Z1355,Z4900,Z1355,Z1355⟩,⟨Z2215,(R (R Z5869 u60 60) u124 124),Z2215,Z2215⟩,⟨(R u113 Z2927 113),Z7025,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z4240,Z556,Z556⟩,⟨(R u29 Z1506 29),(R (R Z5184 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),Z6351,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,(R (R Z7354 u40 40) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R Z7641 u88 88),(R u65 Z31 65)⟩,⟨(R u20 Z995 20),Z4615,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1821,Z5499,Z1821,Z1821⟩,⟨(R u113 Z2555 113),(R (R Z6620 u40 40) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,Z3773,(R (R Z7806 u40 40) u104 104),Z263⟩,⟨Z1193,Z4804,Z1193,Z1193⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5705 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2783,(R (R Z6858 u40 40) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4044,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1390,Z5096,Z1390,Z1390⟩,⟨Z2242,Z5996,Z2242,Z2242⟩,⟨Z2990,(R Z7114 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4343,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6396,Z2382,Z2382⟩,⟨Z3272,Z7500,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R Z7669 u88 88),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R (R Z4684 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R (R Z5548 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2612 113),Z6722,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z3827,Z292,Z292⟩,⟨(R Z1225 u32 32),(R (R Z4835 u60 60) u124 124),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨Z2152,(R (R Z5804 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2822,(R Z6947 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u76 Z486 76),Z4167,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u96 Z1440 96),Z5122,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u76 Z2283 76),Z6058,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3038,(R (R Z7151 u40 40) u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z720 u80 80),Z4402,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u96 Z1639 96),Z5279,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u109 Z2424 109),(R Z6450 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3326,(R (R Z7539 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,(R (R Z7707 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z1119,Z4719,Z1119,Z1119⟩,⟨(R u109 Z1906 109),Z5586,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6799,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z328,Z3874,Z328,Z328⟩,⟨Z1323,(R (R Z4873 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2182,(R (R Z5851 u60 60) u124 124),Z2182,Z2182⟩,⟨Z2858,(R (R Z6993 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R Z534 u12 12),Z4200,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1486 93),Z5159,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6190,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7254,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4463,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5305,Z1712,Z1712⟩,⟨(R u49 Z2496 49),Z6510,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3390,(R Z7567 u88 88),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7612,(R u65 Z19 65)⟩,⟨Z979,(R (R Z4580 u60 60) u124 124),Z979,Z979⟩,⟨(R Z1788 u39 39),(R (R Z5451 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3735,(R (R Z7773 u40 40) u104 104),(R Z190 u84 84)⟩,⟨Z1158,Z4766,Z1158,Z1158⟩,⟨(R Z1972 u104 104),Z5673,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2771,Z6833,Z2771,Z2771⟩⟩,⟨⟨Z356,Z4012,Z356,Z356⟩,⟨Z1359,Z5058,Z1359,Z1359⟩,⟨Z2220,(R (R Z5922 u40 40) u104 104),Z2220,Z2220⟩,⟨(R u113 Z2939 113),(R (R Z7060 u40 40) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z594 76),Z4246,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1510 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),Z6358,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3234,(R (R Z7371 u40 40) u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,(R Z7651 u88 88),(R u1 Z36 1)⟩,⟨(R u20 Z999 20),Z4652,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1828,Z5505,Z1828,Z1828⟩,⟨Z2575,(R (R Z6628 u40 40) u104 104),Z2575,Z2575⟩⟩,⟨⟨Z276,Z3810,(R (R Z7810 u40 40) u104 104),Z276⟩,⟨(R Z1198 u88 88),Z4809,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2029 103),(R (R Z5776 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2787,Z6863,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,Z5100,Z1401,Z1401⟩,⟨Z2253,Z6006,Z2253,Z2253⟩,⟨(R Z2995 u124 124),(R (R Z7129 u40 40) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4356,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1568 29),Z5241,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),(R Z6404 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3298,(R Z7506 u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R Z7675 u88 88),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R (R Z4698 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,(R (R Z5569 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2616 113),Z6729,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z296,Z3847,Z296,Z296⟩,⟨(R u29 Z1267 29),Z4844,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2159,Z5810,Z2159,Z2159⟩,⟨(R u103 Z2830 103),Z6957,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u76 Z496 76),Z4176,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1469 29),Z5126,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),Z6078,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3044,Z7164,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4412 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5283,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R Z2456 u40 40),(R (R (R Z6464 u40 40) u88 88) u104 104),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3335,(R (R Z7543 u40 40) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,Z7718,(R u65 Z125 65)⟩,⟨Z1128,(R (R Z4724 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1930,(R (R Z5614 u60 60) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2714 113),Z6805,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z332,Z3878,Z332,Z332⟩,⟨Z1330,Z4885,Z1330,Z1330⟩,⟨Z2186,Z5855,Z2186,Z2186⟩,⟨(R Z2866 u40 40),Z7002,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R u76 Z541 76),Z4215,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1490 93),Z5163,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R (R Z6202 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3176,Z7272,Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4479,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5309,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z6536,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3417,(R Z7574 u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,Z7620,(R u65 Z23 65)⟩,⟨(R Z985 u84 84),Z4595,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1798 103),Z5476,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2530 49),(R (R Z6606 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,Z7784,(R u65 Z226 65)⟩,⟨Z1170,Z4772,Z1170,Z1170⟩,⟨(R Z1976 u104 104),(R (R Z5690 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2775,(R (R Z6840 u40 40) u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u16 Z364 16),Z4028,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1370,Z5068,Z1370,Z1370⟩,⟨Z2229,Z5978,Z2229,Z2229⟩,⟨Z2965,Z7093,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z601 76),Z4251,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5215,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2359 109),Z6374,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3245,Z7386,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z7659 u88 88),(R u1 Z41 1)⟩,⟨(R u20 Z1003 20),(R (R Z4663 u60 60) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1838,Z5516,Z1838,Z1838⟩,⟨(R u49 Z2586 49),Z6664,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z284,Z3818,(R (R Z7817 u40 40) u104 104),Z284⟩,⟨Z1205,Z4814,Z1205,Z1205⟩,⟨(R u109 Z2116 109),Z5782,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2809,Z6875,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z441 65),Z4134,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z5108,Z1407,Z1407⟩,⟨Z2269,Z6022,Z2269,Z2269⟩,⟨Z3018,(R (R Z7137 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4363,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5245,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6418 u40 40) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u96 Z3305 96),(R Z7510 u88 88),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R Z7684 u88 88),(R u1 Z90 1)⟩,⟨Z1105,Z4704,Z1105,Z1105⟩,⟨Z1868,(R (R Z5574 u60 60) u124 124),Z1868,Z1868⟩,⟨(R Z2649 u60 60),(R (R Z6740 u40 40) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z300,Z3853,Z300,Z300⟩,⟨(R u93 Z1292 93),Z4848,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2166,(R (R Z5815 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2840,(R (R (R Z6974 u40 40) u88 88) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z500 76),Z4182,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1473 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),Z6093,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3048 u124 124),(R (R Z7207 u40 40) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4446,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5296,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6476 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3352,Z7551,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3712,(R (R Z7741 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1140,Z4731,Z1140,Z1140⟩,⟨(R Z1945 u40 40),(R (R Z5635 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2748,Z6811,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z336 103),Z3882,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1342,(R (R Z4891 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2197,(R (R Z5860 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2877,(R (R Z7010 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z545 76),Z4227,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1494 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6226,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3182,(R (R Z7312 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4504 u60 60) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1751,Z5422,Z1751,Z1751⟩,⟨(R u113 Z2510 113),(R (R Z6540 u40 40) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3430,Z7582,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,(R Z7634 u88 88),(R u65 Z27 65)⟩,⟨(R u20 Z991 20),Z4608,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u103 Z1809 103),(R (R Z5491 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2551 113),(R (R Z6614 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3762,(R (R Z7802 u40 40) u104 104),Z244⟩,⟨Z1186,(R (R Z4781 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u103 Z2021 103),(R (R Z5699 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2779,Z6849,Z2779,Z2779⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4038 u60 60) u124 124),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1383,Z5072,Z1383,Z1383⟩,⟨Z2238,Z5986,Z2238,Z2238⟩,⟨Z2978,Z7101,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z611 76),Z4323,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1534 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),Z6384,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,Z7494,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R (R (R Z7663 u40 40) u88 88) u104 104),(R u65 Z62 65)⟩,⟨(R u20 Z1007 20),Z4671,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1847,Z5527,Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z6713,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z288,Z3823,Z7847,Z288⟩,⟨(R u20 Z1213 20),Z4822,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2133,Z5788,Z2133,Z2133⟩,⟨Z2817,(R (R Z6924 u40 40) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,⟨Z1411,Z5113,Z1411,Z1411⟩,⟨(R u76 Z2275 76),Z6048,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3023 u60 60),(R (R Z7146 u40 40) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z714,Z4374,Z714,Z714⟩,⟨(R u93 Z1592 93),Z5256,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),Z6430,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3318,Z7517,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R (R Z7697 u40 40) u104 104),(R u1 Z101 1)⟩,⟨Z1114,(R (R Z4710 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u45 Z1879 45),Z5580,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6793,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z321,Z3861,Z321,Z321⟩,⟨Z1315,Z4866,Z1315,Z1315⟩,⟨Z2176,Z5845,Z2176,Z2176⟩,⟨Z2845,(R Z6980 u88 88),Z2845,Z2845⟩⟩,⟨⟨Z510,Z4187,Z510,Z510⟩,⟨(R u29 Z1478 29),Z5153,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2314 109),(R (R Z6140 u40 40) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7235 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4458 u60 60) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5301,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6494,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3375,Z7558,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3719,(R (R Z7746 u40 40) u104 104),(R u20 Z160 20)⟩,⟨(R Z1144 u88 88),Z4754,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1949,(R (R Z5647 u60 60) u124 124),Z1949,Z1949⟩,⟨Z2756,Z6817,Z2756,Z2756⟩⟩,⟨⟨Z343,Z3886,Z343,Z343⟩,⟨Z1348,Z4896,Z1348,Z1348⟩,⟨Z2210,Z5864,Z2210,Z2210⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7014 u40 40) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z550,Z4234,Z550,Z550⟩,⟨(R u93 Z1498 93),Z5179,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),(R (R Z6262 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3206,(R Z7334 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R Z930 u84 84),Z4556,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1756,(R (R Z5428 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z6552,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3455,Z7588,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34650 ok34650)
