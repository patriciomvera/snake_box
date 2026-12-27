import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s40715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577896691) (lf 8707908112678497615880) (lf 57349)) (node (lf 125906229436549) (lf 3178869) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 524328) (lf 125908377215173) (lf 125908377215173)) (node (lf 1008925627905638600) (lf 1008918473160114252) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 13355835527) (lf 2007273) (lf 7969930266636251168782) (lf 13355835527)) (node (lf 103915460010125) (lf 1335374) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502109321) (lf 17046683712) (lf 119310502109321) (lf 119310502109321)) (node (lf 1585320401457348688) (lf 1130531059214909452) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 43433863667727) (lf 3293449) (lf 7674737337554715590692) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 1135007172595253302) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100949364644900102929465414) (lf 900814488306286632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927751) (lf 1130512369261789222) (lf 7449927751) (lf 7449927751))) (node (node (lf 819742003734659206) (lf 3227973) (lf 7969930297422576746566) (lf 819742003734659206)) (node (lf 2056371) (lf 85766202163216) (lf 2056371) (lf 2056371)) (node (lf 134704738771093) (lf 7896107279136445759534) (lf 134704738771093) (lf 134704738771093)) (node (lf 130307497500845) (lf 1130537662861443182) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1138823) (lf 16443662517) (lf 7674737324360576057356) (lf 1138823)) (node (lf 127005338427527) (lf 3391869) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821735768226848834) (lf 11543363628) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1728715) (lf 1135039055815114830) (lf 1728715) (lf 1728715))) (node (node (lf 9740205152083120300036) (lf 2056435) (lf 8707836061681529323540) (lf 9740205152083120300036)) (node (lf 11745419407) (lf 17046986878) (lf 11745419407) (lf 11745419407)) (node (lf 99740291179273090748661770) (lf 14227767374) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 827459) (lf 1130533258372415502) (lf 827459) (lf 827459))) (node (node (lf 44531361882121) (lf 3391773) (lf 9076861023945032040484) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 1080976073842098252) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192781) (lf 123151745286184) (lf 62128917192781) (lf 62128917192781)) (node (lf 1908841) (lf 1130533261190987832) (lf 1908841) (lf 1908841))) (node (node (lf 10478164998020038606860) (lf 3457359) (lf 9076843038133824847960) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 100059853537296) (lf 12685058221) (lf 12685058221)) (node (lf 65426915254295) (lf 1008905279020580916) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826438324271) (lf 7674512142180183867400) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 4630618117) (lf 69826975162455) (lf 7231799294908138962958) (lf 4630618117)) (node (lf 1400875) (lf 1335312) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 131953073193006) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389369885) (lf 1130493675550572552) (lf 8389369885) (lf 8389369885))) (node (node (lf 7453250302387237781643) (lf 14093884496544902398014) (lf 8707610882799672016918) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1008913529518686238) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 139653010145376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1990891) (lf 1130538756333289492) (lf 1990891) (lf 1990891))) (node (node (lf 29139004465157) (lf 3260711) (lf 9003056034351061729318) (lf 29139004465157)) (node (lf 135801968320663) (lf 1008923977362178134) (lf 135801968320663) (lf 135801968320663)) (node (lf 131955422757064) (lf 117653516173352) (lf 131955422757064) (lf 131955422757064)) (node (lf 7449976939) (lf 1130517868967493702) (lf 7449976939) (lf 7449976939))) (node (node (lf 86441664369572064459407374) (lf 3539291) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 131948912164880) (lf 12819292335) (lf 12819292335)) (node (lf 118211661586583) (lf 109956397858880) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144045712696983726) (lf 6789149491433807593480) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 1006706695) (lf 16577781943) (lf 7969741115451901263886) (lf 1006706695)) (node (lf 59926403915789) (lf 10940039198) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 112162400469046) (lf 57729796874249) (lf 57729796874249)) (node (lf 6376054863) (lf 1130531058946473992) (lf 6376054863) (lf 6376054863))) (node (node (lf 112710479093893) (lf 3162371) (lf 8707836062781040951318) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 138549404860456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132676) (lf 1134992876326469660) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443580645) (lf 891802896575283236) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230220957683957892) (lf 3309881) (lf 8707908139066776682552) (lf 7822230220957683957892)) (node (lf 516157) (lf 10603446288) (lf 516157) (lf 516157)) (node (lf 64327135158341) (lf 9298059827641410191404) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129722466349) (lf 1044953871208480856) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 319523) (lf 3228009) (lf 319523) (lf 319523)) (node (lf 680003) (lf 94568603549726) (lf 680003) (lf 680003)) (node (lf 53332287332425) (lf 1144037459110920256) (lf 53332287332425) (lf 53332287332425)) (node (lf 16175194321) (lf 7674737322161552801800) (lf 16175194321) (lf 16175194321))))) (node (node (node (node (lf 548869) (lf 16577880243) (lf 9003074032256896827400) (lf 548869)) (node (lf 1026919682161262724) (lf 3309941) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 14227767336) (lf 117111747289221) (lf 117111747289221)) (node (lf 761883) (lf 8855392030659290234956) (lf 761883) (lf 761883))) (node (node (lf 7305658333200028598407) (lf 16443580601) (lf 9076734911060837531662) (lf 7305658333200028598407)) (node (lf 1433647) (lf 14362001443) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 117661166649416) (lf 128107132035209) (lf 128107132035209)) (node (lf 15101321425) (lf 1130538755796418572) (lf 15101321425) (lf 15101321425))) (node (node (lf 81605370723245044522893318) (lf 3162383) (lf 7969930278730879074340) (lf 81605370723245044522893318)) (node (lf 9002857884217955877012) (lf 139648916504640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 100949364644900102929432590) (lf 819754091852234792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 6912794663) (lf 1044926383417786406) (lf 6912794663) (lf 6912794663))) (node (node (lf 963870386419851398) (lf 3162439) (lf 8560262136579375169606) (lf 963870386419851398)) (node (lf 9224227824150015983770) (lf 112155286634512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 134704470204565) (lf 7822338317239982850094) (lf 134704470204565) (lf 134704470204565)) (node (lf 8855504637150434525356) (lf 6124949611188743929864) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1204363) (lf 16980549813) (lf 8560226075896518934540) (lf 1204363)) (node (lf 1035927981061849222) (lf 3539325) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 131952938975276) (lf 127008023060679) (lf 127008023060679)) (node (lf 1663131) (lf 8855446079352376918102) (lf 1663131) (lf 1663131))) (node (node (lf 109960357789828) (lf 14020088513050675347516) (lf 6789140491931134230550) (lf 109960357789828)) (node (lf 16040452239) (lf 85767142006812) (lf 16040452239) (lf 16040452239)) (node (lf 1053954476615417994) (lf 16912449614) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 876611) (lf 1130485979774369812) (lf 876611) (lf 876611))) (node (node (lf 1543675923) (lf 3359007) (lf 8560118003799113007142) (lf 1543675923)) (node (lf 101717107957927) (lf 117660831105102) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750363153) (lf 963880277192015912) (lf 53331750363153) (lf 53331750363153)) (node (lf 108807456308923179341512744) (lf 891820488761327684) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12684861581) (lf 3391829) (lf 9003074085033454960744) (lf 12684861581)) (node (lf 16980091053) (lf 112155286831120) (lf 16980091053) (lf 16980091053)) (node (lf 65426780905495) (lf 9298113875234985246772) (lf 65426780905495) (lf 65426780905495)) (node (lf 110621361578709332567834670) (lf 7674521149379438624776) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 9463472261) (lf 13798732086116386390102) (lf 8559964868217642598414) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 89620801110032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 12080119860) (lf 44535120453641) (lf 44535120453641)) (node (lf 14832804045) (lf 1130504670667014152) (lf 14832804045) (lf 14832804045))) (node (node (lf 15944059559941) (lf 17114718399) (lf 7305739397988488773654) (lf 15944059559941)) (node (lf 16308936883) (lf 1144003926154002462) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 6641539521041959993372) (lf 130305886871749) (lf 130305886871749)) (node (lf 1876069) (lf 1130504671606538262) (lf 1876069) (lf 1876069))) (node (node (lf 10182981059645083369476) (lf 3375405) (lf 8560172056890246201400) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 1144031966183538774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 1080980466318344232) (lf 1728595) (lf 1728595)) (node (lf 15906726091) (lf 1130533262130511942) (lf 15906726091) (lf 15906726091))) (node (node (lf 12819095695) (lf 3473761) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 95667980976156) (lf 17114325167) (lf 17114325167)) (node (lf 135804653068439) (lf 954875276826345536) (lf 135804653068439) (lf 135804653068439)) (node (lf 62129856913489) (lf 8707610875103090622472) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1543626759) (lf 140204310192311) (lf 9076545759876487626766) (lf 1543626759)) (node (lf 11068532865973856010252) (lf 11678277678) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147973) (lf 123157516910646) (lf 128106595147973) (lf 128106595147973)) (node (lf 6375989279) (lf 1130538755527983112) (lf 6375989279) (lf 6375989279))) (node (node (lf 918820095354028164) (lf 3285391) (lf 7305658340891777351716) (lf 918820095354028164)) (node (lf 134702322573477) (lf 1144008874291871788) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854107422429315212) (lf 900806791724859422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676933) (lf 936838890701586468) (lf 15906676933) (lf 15906676933))) (node (node (lf 47832447049751) (lf 3506491) (lf 7674737355146901635140) (lf 47832447049751)) (node (lf 516139) (lf 12080021520) (lf 516139) (lf 516139)) (node (lf 64327403610133) (lf 8855446056262632734764) (lf 64327403610133) (lf 64327403610133)) (node (lf 110016824881924623630630956) (lf 1130537661385048152) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1368227) (lf 3195245) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 10603724830) (lf 1728707) (lf 1728707)) (node (lf 1549291054346977352) (lf 8855355999663247949896) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16175177961) (lf 9002902895471056437256) (lf 16175177961) (lf 16175177961))))) (node (node (node (node (lf 286739) (lf 68727329415253) (lf 7674512144379207122956) (lf 286739)) (node (lf 30239724199943) (lf 3252619) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670170696942895236) (lf 16912449576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810643) (lf 8855446073854818779212) (lf 1810643) (lf 1810643))) (node (node (lf 22541129293829) (lf 1777849) (lf 9076861011850404134926) (lf 22541129293829)) (node (lf 61026049777679) (lf 15033983072) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 139651399532616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1843421) (lf 1130504671069667342) (lf 1843421) (lf 1843421))) (node (node (lf 86871016292486) (lf 3522833) (lf 9002947946860493013028) (lf 86871016292486)) (node (lf 31339772698647) (lf 1135017065582231619) (lf 31339772698647) (lf 31339772698647)) (node (lf 44535523155985) (lf 1008905279020367912) (lf 44535523155985) (lf 44535523155985)) (node (lf 15638257831) (lf 1130537658029604902) (lf 15638257831) (lf 15638257831))) (node (node (lf 1286299) (lf 3293511) (lf 8781623070961850581072) (lf 1286299)) (node (lf 4362575901) (lf 131948911853584) (lf 4362575901) (lf 4362575901)) (node (lf 9002984002601856041108) (lf 918833285130879028) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1957999) (lf 8559919828922833928200) (lf 1957999) (lf 1957999)))) (node (node (node (lf 7158066364012550996100) (lf 139104664461525) (lf 9076770938758344933388) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 3441023) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575462789314) (lf 100067235512366) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6510321741) (lf 138002668584987) (lf 6510321741) (lf 6510321741))) (node (node (lf 1006739467) (lf 16980549869) (lf 8560027923010472411158) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1134992876326379548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 42336231399437) (lf 138552693194836) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892581) (lf 1130511268542185492) (lf 1892581) (lf 1892581))) (node (node (lf 14161191059) (lf 3178789) (lf 7674737338654227218470) (lf 14161191059)) (node (lf 101717107859607) (lf 139648916504654) (lf 101717107859607) (lf 101717107859607)) (node (lf 101553310987325458780586000) (lf 1144024264971190312) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175145191) (lf 972885282054144068) (lf 16175145191) (lf 16175145191))) (node (node (lf 121506572181645) (lf 3211609) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592303) (lf 138546787123216) (lf 4362592303) (lf 4362592303)) (node (lf 119311441748167) (lf 1008906378532094006) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203907735727) (lf 6125057697579801018376) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 10000375941) (lf 13798732086115580952630) (lf 6125057700878335901710) (lf 10000375941)) (node (lf 11745452171) (lf 10939383824) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 116560312827956) (lf 48933703852101) (lf 48933703852101)) (node (lf 14832738461) (lf 1130512367248523272) (lf 14832738461) (lf 14832738461))) (node (node (lf 80999653353768227677749252) (lf 2089201) (lf 8707745990788493377558) (lf 80999653353768227677749252)) (node (lf 8929043885775664726162) (lf 112155286634531) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 85767141785628) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047258149) (lf 1130531059885998102) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136283283) (lf 3359023) (lf 9076689898154307928120) (lf 117110136283283)) (node (lf 35737953558581) (lf 1080987068958376032) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430150867) (lf 1144052852273938472) (lf 14430150867) (lf 14430150867)) (node (lf 9224444023324234301610) (lf 972891879123910736) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 8191210140077751713934) (lf 3162467) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 109961632350236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9076798002144061571222) (lf 123151745400896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1657386792662138960) (lf 7674674271766769500168) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 4764917767) (lf 16577896665) (lf 7305793436785970806798) (lf 4764917767)) (node (lf 95119232770189) (lf 1335360) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 13422362688) (lf 114912455614601) (lf 114912455614601)) (node (lf 15101321375) (lf 1130494775330652172) (lf 15101321375) (lf 15101321375))) (node (node (lf 1171471) (lf 3350935) (lf 8707610890496253411364) (lf 1171471)) (node (lf 134702859493557) (lf 1008901984982138926) (lf 134702859493557) (lf 134702859493557)) (node (lf 61028331806791) (lf 9371765731446508404766) (lf 61028331806791) (lf 61028331806791)) (node (lf 15369543845) (lf 1130531060825522212) (lf 15369543845) (lf 15369543845))) (node (node (lf 10256777044238822162438) (lf 3408193) (lf 8560226106682844512324) (lf 10256777044238822162438)) (node (lf 1548467) (lf 13690830864) (lf 1548467) (lf 1548467)) (node (lf 102762089264516544363790356) (lf 819750793988456494) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057873101) (lf 1130537662458789992) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 29140078370853) (lf 3211631) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412128261) (lf 123155906297886) (lf 46734412128261) (lf 46734412128261)) (node (lf 14564384981) (lf 1135017065582280776) (lf 14564384981) (lf 14564384981)) (node (lf 16175145169) (lf 8781587002582412951560) (lf 16175145169) (lf 16175145169))))) (node (node (node (node (lf 1138821) (lf 13724936101522781798452) (lf 7674584201973245181964) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 3449251) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630151028807) (lf 100067101294636) (lf 56630151028807) (lf 56630151028807)) (node (lf 1827027) (lf 1008923970718318670) (lf 1827027) (lf 1827027))) (node (node (lf 9740205138888510980100) (lf 1024123) (lf 8707745989688981749780) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 16107724912) (lf 11745452199) (lf 11745452199)) (node (lf 1663051) (lf 123158993305676) (lf 1663051) (lf 1663051)) (node (lf 1843409) (lf 1130512367651176462) (lf 1843409) (lf 1843409))) (node (node (lf 783713206178758790) (lf 3162391) (lf 9076770951952484466724) (lf 783713206178758790)) (node (lf 65424633258023) (lf 112163272900684) (lf 65424633258023) (lf 65424633258023)) (node (lf 62128917192783) (lf 1080963973643681832) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781959) (lf 1130517868027969592) (lf 16577781959) (lf 16577781959))) (node (node (lf 1286173) (lf 3457357) (lf 9076843033735778336848) (lf 1286173)) (node (lf 8389107765) (lf 95661806960656) (lf 8389107765) (lf 8389107765)) (node (lf 48934106587159) (lf 8265042163909842763828) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826572574799) (lf 6789041405042750504968) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 2483101701) (lf 2023543) (lf 7305577264003856629774) (lf 2483101701)) (node (lf 31338833158153) (lf 13086867491) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 11677581358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389369941) (lf 1130481580922486792) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476770955) (lf 2089087) (lf 7305658333195195957270) (lf 11476770955)) (node (lf 16107552940) (lf 918841536971112478) (lf 16107552940) (lf 16107552940)) (node (lf 59928820162573) (lf 138552827412566) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925351) (lf 1130531059751780372) (lf 1925351) (lf 1925351))) (node (node (lf 7748434236364146507923) (lf 3326245) (lf 8707800042780114944038) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 1080980471888609364) (lf 135801968418983) (lf 135801968418983)) (node (lf 132506252353741) (lf 1008918473160097832) (lf 132506252353741) (lf 132506252353741)) (node (lf 15638241481) (lf 1130534361507938372) (lf 15638241481) (lf 15638241481))) (node (node (lf 52228882882575) (lf 3359067) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341879) (lf 1080973869248479248) (lf 8523341879) (lf 8523341879)) (node (lf 135804250415303) (lf 9371864823832450269238) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372026984762366017710) (lf 8560027915313891016712) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 13221666949) (lf 17114783975) (lf 8560027918612425900046) (lf 13221666949)) (node (lf 1417261) (lf 138549404860432) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 138550545711156) (lf 48933166948361) (lf 48933166948361)) (node (lf 6510338135) (lf 972862740790706184) (lf 6510338135) (lf 6510338135))) (node (node (lf 95118293049483) (lf 2072801) (lf 8707800033984021921814) (lf 95118293049483)) (node (lf 64325255864357) (lf 116561319460904) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323533) (lf 1144000075715313692) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852564549) (lf 747687708499165220) (lf 7852564549) (lf 7852564549))) (node (node (lf 810733704834072708) (lf 3424567) (lf 8781587028970692018232) (lf 810733704834072708)) (node (lf 1405154423445291048) (lf 1144037463741677664) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14430134419) (lf 9297978762848117375020) (lf 14430134419) (lf 14430134419)) (node (lf 68726792478765) (lf 1130533262801600592) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 15033680028) (lf 3309923) (lf 15033680028) (lf 15033680028)) (node (lf 1597507) (lf 131951865233436) (lf 1597507) (lf 1597507)) (node (lf 1777753) (lf 1080980466318344256) (lf 1777753) (lf 1777753)) (node (lf 16175194349) (lf 7674728314962298044424) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 11208302727) (lf 2023609) (lf 8560181040999756775438) (lf 11208302727)) (node (lf 15906218149) (lf 13690830883) (lf 15906218149) (lf 15906218149)) (node (lf 119311039013061) (lf 14362001472) (lf 119311039013061) (lf 119311039013061)) (node (lf 1843297) (lf 936833944040112140) (lf 1843297) (lf 1843297))) (node (node (lf 43432789811215) (lf 3547567) (lf 7969822192339821985828) (lf 43432789811215)) (node (lf 103915996881045) (lf 1135014320561684532) (lf 103915996881045) (lf 103915996881045)) (node (lf 61028197556295) (lf 8265060166213724373022) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986815079) (lf 1130538757407031332) (lf 7986815079) (lf 7986815079))) (node (node (lf 118208171532435) (lf 3522881) (lf 8707836088069808390212) (lf 118208171532435)) (node (lf 1564843) (lf 15033171984) (lf 1564843) (lf 1564843)) (node (lf 134704470319253) (lf 918829986595995694) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507057823949) (lf 1108015258624950299) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 88255274414894044026257412) (lf 3408241) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 11543085096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622493385) (lf 9372026963314640552008) (lf 123709622493385) (lf 123709622493385)) (node (lf 1990771) (lf 8707836055084459556872) (lf 1990771) (lf 1990771)))))) (node (node (node (node (node (lf 90117) (lf 16443662547) (lf 8781695088973470040072) (lf 90117)) (node (lf 810742502000967812) (lf 3195253) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 13422362664) (lf 117111478853765) (lf 117111478853765)) (node (lf 778333) (lf 1080976068271784012) (lf 778333) (lf 778333))) (node (node (lf 11208417415) (lf 2007257) (lf 8560226076996030562318) (lf 11208417415)) (node (lf 130304812884133) (lf 639043) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 112163608428616) (lf 128106595131529) (lf 128106595131529)) (node (lf 1585320401457315920) (lf 1130533258238197772) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81605370651179753903570950) (lf 3326217) (lf 7969885242734605287460) (lf 81605370651179753903570950)) (node (lf 9002857885867424759972) (lf 109955995164736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100948774286038799349235726) (lf 918828887084204072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449927719) (lf 936839992360697894) (lf 7449927719) (lf 7449927719))) (node (node (lf 963857191810515078) (lf 3260741) (lf 8560226107782356140102) (lf 963857191810515078)) (node (lf 1400987) (lf 95660598951952) (lf 1400987) (lf 1400987)) (node (lf 134705007206597) (lf 8855337970971087274030) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104127393965) (lf 1130538762373087342) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 1204359) (lf 139104664576213) (lf 7969885229540465754124) (lf 1204359)) (node (lf 819750800901554310) (lf 3416479) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 116559775957036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056403) (lf 1144046255204073550) (lf 2056403) (lf 2056403))) (node (node (lf 9195012228) (lf 2056427) (lf 8707908119275567382548) (lf 9195012228)) (node (lf 16040452263) (lf 17046683715) (lf 16040452263) (lf 16040452263)) (node (lf 15772262603) (lf 14362001486) (lf 15772262603) (lf 15772262603)) (node (lf 827427) (lf 1071941932995690510) (lf 827427) (lf 827427))) (node (node (lf 1225023080250851340) (lf 3473693) (lf 7305739406784581795878) (lf 1225023080250851340)) (node (lf 93696104730989123407855638) (lf 1144026466477916236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750395921) (lf 918844280247222312) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129453998121) (lf 1130534360702631992) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10537312397) (lf 3539279) (lf 9003074076237361938520) (lf 10537312397)) (node (lf 12685058205) (lf 900819985864507408) (lf 12685058205) (lf 12685058205)) (node (lf 65426781003847) (lf 1080962874132250676) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826438291535) (lf 8707529810309797806088) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 2483200005) (lf 69826975162423) (lf 7305586271203111387150) (lf 2483200005)) (node (lf 3154485291) (lf 548880) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 138550143057966) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101305045) (lf 747682759421771784) (lf 15101305045) (lf 15101305045))) (node (node (lf 1155085) (lf 14093884496544365527102) (lf 8781397859094644441110) (lf 1155085)) (node (lf 3691421747) (lf 1080953531370700830) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082885) (lf 138554572243056) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925315) (lf 1130493676490096662) (lf 1925315) (lf 1925315))) (node (node (lf 46732801187861) (lf 3309863) (lf 9076843010646034153510) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 1080981571400237142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 131956429430988) (lf 138546787237928) (lf 131956429430988) (lf 131956429430988)) (node (lf 7315742795) (lf 972886381565771846) (lf 7315742795) (lf 7315742795))) (node (node (lf 10671546511) (lf 3318163) (lf 10671546511) (lf 10671546511)) (node (lf 12819292319) (lf 1135023662652096528) (lf 12819292319) (lf 12819292319)) (node (lf 135804116164759) (lf 1080973869248479296) (lf 135804116164759) (lf 135804116164759)) (node (lf 1974385) (lf 7674593206973476683784) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1543577607) (lf 16577650871) (lf 8560036925811680657422) (lf 1543577607)) (node (lf 11068532865973856059428) (lf 10603749406) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333745161) (lf 12214452278) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523604055) (lf 1130533257969762312) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552835717) (lf 3187075) (lf 8707908120375079010326) (lf 112711552835717)) (node (lf 101716973740197) (lf 94568939372588) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117504253868195217548) (lf 8265096193911231774748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638241477) (lf 1130512369127571492) (lf 15638241477) (lf 15638241477))) (node (node (lf 954862087519248516) (lf 3359035) (lf 8781695115361749106744) (lf 954862087519248516)) (node (lf 499755) (lf 327696) (lf 499755) (lf 499755)) (node (lf 64327135158293) (lf 7822338316140471222316) (lf 64327135158293) (lf 64327135158293)) (node (lf 68726792429645) (lf 1130531064315183192) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 352291) (lf 3260777) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 95668115193886) (lf 1614019) (lf 1614019)) (node (lf 12691792317210438565960) (lf 1135039055815114816) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1974511) (lf 7969885227341442498568) (lf 1974511) (lf 1974511))))) (node (node (node (node (lf 155655) (lf 16309182643) (lf 9076861008551869251592) (lf 155655)) (node (lf 8412526040113556504708) (lf 3342709) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 14362001448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778315) (lf 9298113888429124780108) (lf 778315) (lf 778315))) (node (node (lf 1122313) (lf 16443449529) (lf 8707836058382994440206) (lf 1122313)) (node (lf 25841409253391) (lf 14362894422) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 123158724870216) (lf 128107668906121) (lf 128107668906121)) (node (lf 1843423) (lf 1130493675953225742) (lf 1843423) (lf 1843423))) (node (node (lf 96217938911371) (lf 3244303) (lf 8560226089090658467876) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 918844288233209928) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 900818886352863272) (lf 1712209) (lf 1712209)) (node (lf 16040927463) (lf 1130531060959739942) (lf 16040927463) (lf 16040927463))) (node (node (lf 7896026205551422750854) (lf 3211591) (lf 9076861042636729712710) (lf 7896026205551422750854)) (node (lf 1548349) (lf 5234819088) (lf 1548349) (lf 1548349)) (node (lf 9003002018649834406084) (lf 9371954891426951331886) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298240007368015970476) (lf 6789032397843495747592) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 1597579) (lf 16443547861) (lf 9002947933666353479692) (lf 1597579)) (node (lf 8486322024707295297670) (lf 3359103) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 138550008840236) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224371956932425629850) (lf 9298240000213807661152) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13422895238) (lf 14020088513050675216444) (lf 7305649325995941199894) (lf 13422895238)) (node (lf 96218744414351) (lf 954870333855924252) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 17046683726) (lf 1679437) (lf 1679437)) (node (lf 942147) (lf 1130493676355878932) (lf 942147) (lf 942147))) (node (node (lf 5570207763) (lf 3408159) (lf 8707691956389057855526) (lf 5570207763)) (node (lf 101717107957911) (lf 123156241842254) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843385361) (lf 1008916274136809512) (lf 62127843385361) (lf 62127843385361)) (node (lf 13282128667113555558440) (lf 1130512371275055172) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14832345229) (lf 3424599) (lf 9076861061328427384936) (lf 14832345229)) (node (lf 16980091037) (lf 5235015696) (lf 16980091037) (lf 16980091037)) (node (lf 103367511432038939215151174) (lf 9371954894725486215220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 110620845065368920025317422) (lf 7969669054559328321544) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 10000343173) (lf 13798732086116386390070) (lf 8707538820807587446798) (lf 10000343173)) (node (lf 11745468587) (lf 95668450738192) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 109963242962996) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980353237) (lf 882790748243132424) (lf 16980353237) (lf 16980353237))) (node (node (lf 24740957921293) (lf 9408965512754617893054) (lf 7969822184643240591382) (lf 24740957921293)) (node (lf 12282388627) (lf 94560953106467) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 7822131141761518780444) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726437) (lf 1130511268676403222) (lf 7315726437) (lf 7315726437))) (node (node (lf 10182981059645553156100) (lf 3391789) (lf 7674737348549831868472) (lf 10182981059645553156100)) (node (lf 9076653869361651826838) (lf 1080987063388209187) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167571) (lf 1135023662652096552) (lf 5839167571) (lf 5839167571)) (node (lf 15906726059) (lf 1130534361642156102) (lf 15906726059) (lf 15906726059))) (node (node (lf 14966579343) (lf 3490145) (lf 14966579343) (lf 14966579343)) (node (lf 17114325151) (lf 98966515908636) (lf 17114325151) (lf 17114325151)) (node (lf 135804116066455) (lf 1008918473160097856) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129722695761) (lf 9002758780282980319240) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 2617368583) (lf 9372058511608756486326) (lf 7305739393590442262542) (lf 2617368583)) (node (lf 11611234469) (lf 12080930868) (lf 11611234469) (lf 11611234469)) (node (lf 110514274869385) (lf 131953610063926) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523603999) (lf 1130481581190922252) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828891447050372) (lf 3293443) (lf 7674593222366639472676) (lf 918828891447050372)) (node (lf 134702322573461) (lf 810743593928343587) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898083468) (lf 7379472335485979164702) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676901) (lf 1130517866685792292) (lf 15906676901) (lf 15906676901))) (node (node (lf 47832446984199) (lf 3522875) (lf 7969885260326791331908) (lf 47832446984199)) (node (lf 516123) (lf 12214255632) (lf 516123) (lf 516123)) (node (lf 64327672045637) (lf 9298167914032467279916) (lf 64327672045637) (lf 64327672045637)) (node (lf 110016382146554406048989228) (lf 1130538760896692312) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1400995) (lf 3244397) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 112160789856286) (lf 1613893) (lf 1613893)) (node (lf 1549291054346960968) (lf 9298077857433082495048) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16175177937) (lf 7969930263337716285448) (lf 16175177937) (lf 16175177937))))) (node (node (node (node (lf 548883) (lf 68727329415221) (lf 7305586270103599759372) (lf 548883)) (node (lf 88858040197222780681601030) (lf 3277175) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 17046683688) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810635) (lf 9298167931624653324364) (lf 1810635) (lf 1810635))) (node (node (lf 40134925950981) (lf 15638143161) (lf 6124994653782087483412) (lf 40134925950981)) (node (lf 11142328842320922066958) (lf 16107044899) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560262138234951729288) (lf 13690847308) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15101272273) (lf 882790748645785614) (lf 15101272273) (lf 15101272273))) (node (node (lf 95667109314694) (lf 3195157) (lf 9076734923155465437220) (lf 95667109314694)) (node (lf 65424767508519) (lf 1135017070347386952) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750412361) (lf 900819985864507432) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577847527) (lf 1130538757541249062) (lf 16577847527) (lf 16577847527))) (node (node (lf 1302683) (lf 3342663) (lf 9002983999846767853648) (lf 1302683)) (node (lf 8389140541) (lf 139646432772112) (lf 8389140541) (lf 8389140541)) (node (lf 9003002017000365523092) (lf 98961281515572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826572574827) (lf 9076428662987640897544) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 1089541) (lf 139104664330421) (lf 8707908114877520871436) (lf 1089541)) (node (lf 31338833174537) (lf 3473791) (lf 31338833174537) (lf 31338833174537)) (node (lf 963880284776317062) (lf 11677466670) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389402717) (lf 138004682096667) (lf 8389402717) (lf 8389402717))) (node (node (lf 2885804043) (lf 16980549821) (lf 9076536757075279380502) (lf 2885804043)) (node (lf 16174669997) (lf 1144003926019784732) (lf 16174669997) (lf 16174669997)) (node (lf 59928820162629) (lf 139652204838996) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925349) (lf 1130512368053829652) (lf 1925349) (lf 1925349))) (node (node (lf 12013723795) (lf 3195173) (lf 8560181054193896308774) (lf 12013723795)) (node (lf 135802102669479) (lf 139651063988302) (lf 135802102669479) (lf 135802102669479)) (node (lf 101553901283135817486237712) (lf 112155421147176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506789404873) (lf 1130522266879852612) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 8117414155484147122316) (lf 3277145) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 139646432968720) (lf 4362592287) (lf 4362592287)) (node (lf 119311441748119) (lf 900819986267308086) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203773485231) (lf 6789140484234552836104) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 11074117765) (lf 17114783987) (lf 6789140487533087719438) (lf 11074117765)) (node (lf 15772016811) (lf 116561319460880) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 117659824472116) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980353181) (lf 936833943771676680) (lf 16980353181) (lf 16980353181))) (node (node (lf 81000833945388945089052676) (lf 2089185) (lf 7674737329858134196246) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 112163272884264) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 9297978754052024352796) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852630117) (lf 1130533258909286422) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516339626117) (lf 3408175) (lf 7969930289725995352120) (lf 99516339626117)) (node (lf 31339772813353) (lf 1135030262339436640) (lf 31339772813353) (lf 31339772813353)) (node (lf 16309199059) (lf 7822230229749414133804) (lf 16309199059) (lf 16309199059)) (node (lf 1941613) (lf 1130522267685158992) (lf 1941613) (lf 1941613))) (node (node (lf 15100797085) (lf 3195235) (lf 15100797085) (lf 15100797085)) (node (lf 175926223028284) (lf 10469621788) (lf 175926223028284) (lf 175926223028284)) (node (lf 9076770979996205891734) (lf 131948912164928) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1657386792527921232) (lf 8560117987306438590472) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 4765048839) (lf 16577896633) (lf 7674728318260832927758) (lf 4765048839)) (node (lf 130303739125925) (lf 548928) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906183) (lf 13690830912) (lf 128107668906183) (lf 128107668906183)) (node (lf 17114587351) (lf 1130504670935449612) (lf 17114587351) (lf 17114587351))) (node (node (lf 17043571204107) (lf 3449251) (lf 9002758795676143108132) (lf 17043571204107)) (node (lf 101716973625493) (lf 1135002774548742190) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523106831) (lf 900806792127774750) (lf 44535523106831) (lf 44535523106831)) (node (lf 9003074085041038983332) (lf 1130533259848810532) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10256777044239291965446) (lf 3440961) (lf 8707800059272789360708) (lf 10256777044239291965446)) (node (lf 1548459) (lf 638992) (lf 1548459) (lf 1548459)) (node (lf 102762974726248130400632852) (lf 819750794927980590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057873069) (lf 1130538761970434152) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88253503491431971867082756) (lf 3244399) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943860034904130) (lf 131951999451166) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709622509769) (lf 1144024264971239496) (lf 123709622509769) (lf 123709622509769)) (node (lf 1974505) (lf 9002947931467330224136) (lf 1974505) (lf 1974505))))) (node (node (node (node (lf 1204357) (lf 13724904574675183108148) (lf 7674674273965792755724) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 3187075) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687948871) (lf 11543248940) (lf 56630687948871) (lf 56630687948871)) (node (lf 1827019) (lf 1144031961552699470) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605864921497911300) (lf 1040507) (lf 7969930269934786052116) (lf 79791760605864921497911300)) (node (lf 11745452175) (lf 16912769148) (lf 11745452175) (lf 11745452175)) (node (lf 5302231115) (lf 131955086458956) (lf 5302231115) (lf 5302231115)) (node (lf 843877) (lf 936833944174329870) (lf 843877) (lf 843877))) (node (node (lf 9346855575561) (lf 3277079) (lf 8707908128071660404772) (lf 9346855575561)) (node (lf 34638307581975) (lf 954875284275494988) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750412305) (lf 1135007169977434152) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781927) (lf 1130522266074546232) (lf 16577781927) (lf 16577781927))) (node (node (lf 33537050976269) (lf 3490125) (lf 9076861048134287851600) (lf 33537050976269)) (node (lf 4094009373) (lf 98960341893136) (lf 4094009373) (lf 4094009373)) (node (lf 52232775720983) (lf 9298059832039456702516) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826572574767) (lf 7674485120582419595272) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 4630585349) (lf 69826975260759) (lf 7674512145478718750734) (lf 4630585349)) (node (lf 57728185999397) (lf 116561319460899) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 116559910174766) (lf 1646665) (lf 1646665)) (node (lf 6241820701) (lf 1130484879457419272) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624254603) (lf 69826975227999) (lf 7674593214670058078230) (lf 13624254603)) (node (lf 16107552940) (lf 89620801503262) (lf 16107552940) (lf 16107552940)) (node (lf 59929625468997) (lf 139652339056726) (lf 59929625468997) (lf 59929625468997)) (node (lf 1990887) (lf 1130533258775068692) (lf 1990887) (lf 1990887))) (node (node (lf 1220629) (lf 3162407) (lf 8560262118987189125158) (lf 1220629)) (node (lf 135801968418967) (lf 1135023667417153620) (lf 135801968418967) (lf 135801968418967)) (node (lf 132506252353737) (lf 1080976068271767592) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175145161) (lf 1130537660042870852) (lf 16175145161) (lf 16175145161))) (node (node (lf 10551960965571011592206) (lf 3391835) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 1135017065582231568) (lf 4228243487) (lf 4228243487)) (node (lf 119311441649815) (lf 1008906378532208694) (lf 119311441649815) (lf 119311441649815)) (node (lf 1080995317913796782) (lf 8707601867903835865096) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 13221798021) (lf 17114783959) (lf 7231871352502177021966) (lf 13221798021)) (node (lf 24741897609229) (lf 139648916504592) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 139650057355316) (lf 57729259970569) (lf 57729259970569)) (node (lf 6510338127) (lf 972852294557827080) (lf 6510338127) (lf 6510338127))) (node (node (lf 112710479093899) (lf 16980517089) (lf 8781587010278994346006) (lf 112710479093899)) (node (lf 64325255864341) (lf 117660831105064) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629957) (lf 7822338307344378200092) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852564517) (lf 1130494776941264932) (lf 7852564517) (lf 7852564517))) (node (node (lf 954848892909928580) (lf 3178809) (lf 9076734934150581715000) (lf 954848892909928580)) (node (lf 1405158271937331240) (lf 1135039060579942512) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 16309182611) (lf 94563235004460) (lf 16309182611) (lf 16309182611)) (node (lf 68727060930661) (lf 1130534362313244752) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1835166) (lf 3342691) (lf 1835166) (lf 1835166)) (node (lf 565315) (lf 138548935098396) (lf 565315) (lf 565315)) (node (lf 53332287348821) (lf 1135023662652096576) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175194345) (lf 7969876220142187741192) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 13355786375) (lf 16577798361) (lf 8707754993589701623822) (lf 13355786375)) (node (lf 12684992653) (lf 13691543628) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035269) (lf 15033172032) (lf 128107132035269) (lf 128107132035269)) (node (lf 12986944728738600517712) (lf 1130517865075179532) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43433863553039) (lf 3178761) (lf 8560118002699601379364) (lf 43433863553039)) (node (lf 134702859460773) (lf 1144013272338382900) (lf 134702859460773) (lf 134702859460773)) (node (lf 43435743043599) (lf 963857187447881758) (lf 43435743043599) (lf 43435743043599)) (node (lf 7047274567) (lf 828753601303609382) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615985488007) (lf 3547567) (lf 8707908145663846449220) (lf 100615985488007)) (node (lf 2056383) (lf 16107044880) (lf 2056383) (lf 2056383)) (node (lf 121510599237829) (lf 954858784151830574) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507057823917) (lf 1108015261108060268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99517413499013) (lf 3457393) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 11677319208) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272277) (lf 9372081006510169096264) (lf 15101272277) (lf 15101272277)) (node (lf 7986913395) (lf 8781623031379431981064) (lf 7986913395) (lf 7986913395)))))) (node (node (node (node (node (lf 155653) (lf 16443662515) (lf 9003056017858387312648) (lf 155653)) (node (lf 1026919682631049378) (lf 3228021) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 13690830888) (lf 125907571875973) (lf 125907571875973)) (node (lf 761931) (lf 1135019264605536332) (lf 761931) (lf 761931))) (node (node (lf 13355901063) (lf 2007225) (lf 8781587005880947834894) (lf 13355901063)) (node (lf 130303739076749) (lf 1597518) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668971721) (lf 13422411848) (lf 128107668971721) (lf 128107668971721)) (node (lf 1585320401323098192) (lf 1130534357749841932) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 81605370723237347941498886) (lf 3195149) (lf 8560181053094384680996) (lf 81605370723237347941498886)) (node (lf 9002857885867424759956) (lf 116561319460928) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100949364581849158054887438) (lf 954857684640038952) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7986798663) (lf 1130517866820010022) (lf 7986798663) (lf 7986798663))) (node (node (lf 963870386419851410) (lf 3293509) (lf 8781587036667273412678) (lf 963870386419851410)) (node (lf 2056363) (lf 4295294992) (lf 2056363) (lf 2056363)) (node (lf 121510330671253) (lf 9371846805035894243374) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298240007368016167116) (lf 1130538762775740532) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 1335431) (lf 16980549861) (lf 9076689873965052117004) (lf 1335431)) (node (lf 1035927981531652258) (lf 3473789) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821732469624815622) (lf 117659287601196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1728667) (lf 9371954912317672259668) (lf 1728667) (lf 1728667))) (node (node (lf 109960357789828) (lf 2072701) (lf 9076861015148939018260) (lf 109960357789828)) (node (lf 12819226767) (lf 17047249022) (lf 12819226767) (lf 12819226767)) (node (lf 13758980235) (lf 15033172046) (lf 13758980235) (lf 13758980235)) (node (lf 942183) (lf 1130534357884059662) (lf 942183) (lf 942183))) (node (node (lf 1225023080250851336) (lf 3490077) (lf 7674674288259443916838) (lf 1225023080250851336)) (node (lf 93696104703966975552176150) (lf 1144026468625399884) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62127843418129) (lf 109956397858856) (lf 62127843418129) (lf 62127843418129)) (node (lf 13282160193960349040712) (lf 1130537659237564472) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12684861589) (lf 3178833) (lf 9076861052532334362712) (lf 12684861589)) (node (lf 16980091061) (lf 1080963973643681808) (lf 16980091061) (lf 16980091061)) (node (lf 47834326425623) (lf 1135006070466002996) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826438094895) (lf 6051207670890045292552) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 4630683653) (lf 69826975031351) (lf 7674521152677973508110) (lf 4630683653)) (node (lf 3154468875) (lf 1597456) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852103) (lf 139649654702126) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101305037) (lf 1130494775062216712) (lf 15101305037) (lf 15101305037))) (node (node (lf 15944059559947) (lf 17114783983) (lf 9002758787979561713686) (lf 15944059559947)) (node (lf 12282405043) (lf 1134996726899245086) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323595) (lf 139654083887216) (lf 130306155323595) (lf 130306155323595)) (node (lf 1990851) (lf 747682760361295894) (lf 1990851) (lf 1990851))) (node (node (lf 10182981046450943836164) (lf 3326247) (lf 9076861025044543668262) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 1135024766928781398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131956429430984) (lf 139646433083432) (lf 131956429430984) (lf 131956429430984)) (node (lf 7449960491) (lf 1130522267014070342) (lf 7449960491) (lf 7449960491))) (node (node (lf 12819095703) (lf 3375457) (lf 12819095703) (lf 12819095703)) (node (lf 17114325175) (lf 1144030862041055248) (lf 17114325175) (lf 17114325175)) (node (lf 135804653068487) (lf 1144024264971190336) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129856946281) (lf 7969741112153366380552) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2617319431) (lf 135805995245751) (lf 8707610878401625505806) (lf 2617319431)) (node (lf 11068532857727317475340) (lf 11544059948) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614661) (lf 116560447045686) (lf 114912455614661) (lf 114912455614661)) (node (lf 6376054815) (lf 1130534357481406472) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552966797) (lf 3195139) (lf 9076861016248450646038) (lf 112711552966797)) (node (lf 101716973740181) (lf 954870334929666092) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707800064226900869260) (lf 9298122869240100470812) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638241445) (lf 936838887815544859) (lf 15638241445) (lf 15638241445))) (node (node (lf 1237015) (lf 3391803) (lf 8781713129760258621496) (lf 1237015)) (node (lf 499739) (lf 11543085072) (lf 499739) (lf 499739)) (node (lf 64327403610181) (lf 8265060173910305767468) (lf 64327403610181) (lf 64327403610181)) (node (lf 68726792233005) (lf 1130533263338471512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 417827) (lf 3309929) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 98966650126366) (lf 1630403) (lf 1630403)) (node (lf 12691792317210438565960) (lf 918844280381472840) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16175194321) (lf 8560181037701221892104) (lf 16175194321) (lf 16175194321))))) (node (node (node (node (lf 286727) (lf 9224480056519836713138) (lf 6789041407241773760524) (lf 286727)) (node (lf 1368103) (lf 3162487) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 15033172008) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 104576584825608356753915930) (lf 9371900864724097204300) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 22541129293831) (lf 1908953) (lf 9076770939857856561166) (lf 22541129293831)) (node (lf 61026049810471) (lf 15033720928) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769540) (lf 131954818023496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15101305049) (lf 747682759824424974) (lf 15101305049) (lf 15101305049))) (node (node (lf 96217938911367) (lf 3457297) (lf 8707800041680603316260) (lf 96217938911367)) (node (lf 1499191) (lf 109956397858883) (lf 1499191) (lf 1499191)) (node (lf 53331750412365) (lf 918833285130780712) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577798375) (lf 1130533259983028262) (lf 16577798375) (lf 16577798375))) (node (node (lf 237595) (lf 3227975) (lf 8560262142076933308496) (lf 237595)) (node (lf 4362575925) (lf 116553870016528) (lf 4362575925) (lf 4362575925)) (node (lf 8117540287063797563540) (lf 8264961099116549947444) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298226494919463764140) (lf 7674476113383164837896) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1335443) (lf 16443547829) (lf 9076734909961325903884) (lf 1335443)) (node (lf 31338833174565) (lf 3383707) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007083520135) (lf 139649520484396) (lf 127007083520135) (lf 127007083520135)) (node (lf 1810525) (lf 9372081019704308629600) (lf 1810525) (lf 1810525))) (node (node (lf 13422895236) (lf 14020088513050138345532) (lf 7674584207470803320854) (lf 13422895236)) (node (lf 131403384938639) (lf 1008913529384468508) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388921869) (lf 123159530176596) (lf 44535388921869) (lf 44535388921869)) (node (lf 942115) (lf 1130494775867523092) (lf 942115) (lf 942115))) (node (node (lf 10134659219) (lf 3473695) (lf 7674728331454972461094) (lf 10134659219)) (node (lf 105015777091751) (lf 123158389325902) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192721) (lf 1080973869248479272) (lf 62128917192721) (lf 62128917192721)) (node (lf 13282160193960348811304) (lf 936856485035114564) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14832607389) (lf 3490135) (lf 9076870070726705397868) (lf 14832607389)) (node (lf 1564735) (lf 116553870213136) (lf 1564735) (lf 1564735)) (node (lf 103366625961301253300994070) (lf 9298239976024551850036) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192090799) (lf 8559964864919107715080) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 11074084997) (lf 13798732086116386258998) (lf 8781325797102559870990) (lf 11074084997)) (node (lf 11611234443) (lf 109964249595920) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 112162266251316) (lf 48933166964745) (lf 48933166964745)) (node (lf 14832803997) (lf 1130511267736879112) (lf 14832803997) (lf 14832803997))) (node (node (lf 42333143965709) (lf 2089213) (lf 8560117995003019984918) (lf 42333143965709)) (node (lf 16308953267) (lf 100066497314856) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871693) (lf 9297870667660967264284) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852597349) (lf 1130517865746268182) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339626131) (lf 3457325) (lf 7969885253729721565240) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 1080987066810892384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7718232147) (lf 1080987063388209192) (lf 7718232147) (lf 7718232147)) (node (lf 16040943819) (lf 1130537660177088582) (lf 16040943819) (lf 16040943819))) (node (node (lf 105014031999119) (lf 3514795) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 100066027552796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9076798002144061571270) (lf 1144026463994478656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1657386792662171752) (lf 9076545756577952743432) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 4764852231) (lf 2023669) (lf 7674674275065304383502) (lf 4764852231)) (node (lf 11611234445) (lf 12215148598) (lf 11611234445) (lf 11611234445)) (node (lf 119311039013063) (lf 138550679928886) (lf 119311039013063) (lf 119311039013063)) (node (lf 15101321431) (lf 1130484879725854732) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828892453707914) (lf 3318163) (lf 7969741127546529169444) (lf 918828892453707914)) (node (lf 103916265447589) (lf 918829992434565166) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535523139655) (lf 7895981169550786134046) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443547845) (lf 1130522264732368932) (lf 16443547845) (lf 16443547845))) (node (node (lf 10256632915856606773254) (lf 3350935) (lf 8560181070686570725444) (lf 10256632915856606773254)) (node (lf 94905178124558540946620442) (lf 524304) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 64327672045589) (lf 810743594733699118) (lf 64327672045589) (lf 64327672045589)) (node (lf 110016824881924623630434348) (lf 1130533264412213352) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1466531) (lf 3260781) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 10603839518) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622509781) (lf 963880277192065096) (lf 123709622509781) (lf 123709622509781)) (node (lf 1974509) (lf 8560226073697495678984) (lf 1974509) (lf 1974509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 68727329300533) (lf 7969669056758351577100) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 3309943) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 95669054717996) (lf 1630279) (lf 1630279)) (node (lf 2056413) (lf 1008922871206674510) (lf 2056413) (lf 2056413))) (node (node (lf 40134926016521) (lf 1108019664322756792) (lf 7674584206371291693076) (lf 40134926016521)) (node (lf 11142328850567594852366) (lf 16107462768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262142083443769480) (lf 116561923440716) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15101272273) (lf 1130511268139532302) (lf 15101272273) (lf 15101272273))) (node (node (lf 95668115988618) (lf 3277077) (lf 8560262117887677497380) (lf 95668115988618)) (node (lf 65424767508503) (lf 1144024264971190339) (lf 65424767508503) (lf 65424767508503)) (node (lf 62127843434569) (lf 100060793061416) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911047) (lf 1130511270958104632) (lf 16040911047) (lf 16040911047))) (node (node (lf 1269907) (lf 3293515) (lf 9076770976141740277840) (lf 1269907)) (node (lf 4094074925) (lf 94562295316496) (lf 4094074925) (lf 4094074925)) (node (lf 9003002018649834291348) (lf 1008905279020466228) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856929871) (lf 6051171642093026263048) (lf 62129856929871) (lf 62129856929871)))) (node (node (node (lf 872488965) (lf 134705544077493) (lf 9076861010750892507148) (lf 872488965)) (node (lf 57728185999399) (lf 3506559) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035937878814244998) (lf 109962840309806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6510321693) (lf 138005084799003) (lf 6510321693) (lf 6510321693))) (node (node (lf 5033287691) (lf 139104664527037) (lf 6789149499130388987926) (lf 5033287691)) (node (lf 1425580) (lf 1144000075715338268) (lf 1425580) (lf 1425580)) (node (lf 44535388872717) (lf 123159664394326) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990885) (lf 1130517865612050452) (lf 1990885) (lf 1990885))) (node (node (lf 14161207443) (lf 3260709) (lf 7969930279830390702118) (lf 14161207443)) (node (lf 135802102669463) (lf 963886881576763476) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709085556937) (lf 954875276826345512) (lf 123709085556937) (lf 123709085556937)) (node (lf 15638257865) (lf 1130531062973005892) (lf 15638257865) (lf 15638257865))) (node (node (lf 1302559) (lf 3293529) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 918844280247222288) (lf 8523358271) (lf 8523358271)) (node (lf 122610110881991) (lf 7896107283534492270646) (lf 122610110881991) (lf 122610110881991)) (node (lf 140203773452463) (lf 7674584199774221926408) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 13221601413) (lf 16577880279) (lf 7305649321597894688782) (lf 13221601413)) (node (lf 15771984011) (lf 131952334995472) (lf 15771984011) (lf 15771984011)) (node (lf 44535120437257) (lf 123157382692916) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298167940976408625308) (lf 1130517864806744072) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 81000834017446539126980612) (lf 17114734817) (lf 7969930271034297679894) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 5234819107) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306960662733) (lf 85767141982236) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693637) (lf 1130534358420930582) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108525670533) (lf 3522863) (lf 8560226100085774745656) (lf 117108525670533)) (node (lf 35737953558569) (lf 1135030264486920288) (lf 35737953558569) (lf 35737953558569)) (node (lf 14295916691) (lf 8264952087519248678956) (lf 14295916691) (lf 14295916691)) (node (lf 68727060930667) (lf 1044949473161969744) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1294492) (lf 3228003) (lf 1294492) (lf 1294492)) (node (lf 175926223028280) (lf 117658213859356) (lf 175926223028280) (lf 175926223028280)) (node (lf 9076798002144061472918) (lf 138546787237952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507192107241) (lf 8707691939896383438856) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 9597689991) (lf 2023657) (lf 7674737325460087685134) (lf 9597689991)) (node (lf 12684992677) (lf 1597504) (lf 12684992677) (lf 12684992677)) (node (lf 119310502125705) (lf 639040) (lf 119310502125705) (lf 119310502125705)) (node (lf 14967038111) (lf 1130511268005314572) (lf 14967038111) (lf 14967038111))) (node (node (lf 43431850270727) (lf 3482023) (lf 7305739405685070168100) (lf 43431850270727)) (node (lf 134702591025317) (lf 1144009973803499566) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232238784527) (lf 9298059819944828796958) (lf 52232238784527) (lf 52232238784527)) (node (lf 1892455) (lf 1130534359360454692) (lf 1892455) (lf 1892455))) (node (node (lf 84023517546408279781031942) (lf 3473729) (lf 9076734940747651481668) (lf 84023517546408279781031942)) (node (lf 2056381) (lf 14227767312) (lf 2056381) (lf 2056381)) (node (lf 134704470319301) (lf 7896026214343152943150) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104127639725) (lf 1130534364192292972) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88255274378863047984037892) (lf 3285391) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 138549069316126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272279) (lf 9298122893429356281928) (lf 15101272279) (lf 15101272279)) (node (lf 16175145169) (lf 9076734907762302648328) (lf 16175145169) (lf 16175145169))))) (node (node (node (node (lf 1335429) (lf 16980549875) (lf 7674728317161321299980) (lf 1335429)) (node (lf 100617059360903) (lf 3219847) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834057990151) (lf 109962706092076) (lf 47834057990151) (lf 47834057990151)) (node (lf 2056415) (lf 1080987063388209230) (lf 2056415) (lf 2056415))) (node (node (lf 9740205152082650513412) (lf 2072827) (lf 8707800032884510294036) (lf 9740205152082650513412)) (node (lf 16040452267) (lf 16912449603) (lf 16040452267) (lf 16040452267)) (node (lf 7181295691) (lf 138552156323916) (lf 7181295691) (lf 7181295691)) (node (lf 876645) (lf 1130517865209397262) (lf 876645) (lf 876645))) (node (node (lf 44531361898509) (lf 3326231) (lf 9003056033251550101540) (lf 44531361898509)) (node (lf 65425170161703) (lf 963882483530252364) (lf 65425170161703) (lf 65425170161703)) (node (lf 62127843434513) (lf 1144014369366392872) (lf 62127843434513) (lf 62127843434513)) (node (lf 15503777959) (lf 1044936279022436408) (lf 15503777959) (lf 15503777959))) (node (node (lf 10478020865789331144716) (lf 3539277) (lf 9003083079038570184784) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 98961281417232) (lf 8389107757) (lf 8389107757)) (node (lf 65426915254343) (lf 9371846808334429126708) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856700463) (lf 8559928836122088685576) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 1409392645) (lf 69826975260727) (lf 6051207674188580175886) (lf 1409392645)) (node (lf 57727112224777) (lf 117660831105059) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 117659421818926) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389369933) (lf 1130485978969063432) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476787339) (lf 69826975227967) (lf 7969741119849947774998) (lf 11476787339)) (node (lf 1966254) (lf 107212987547678) (lf 1966254) (lf 1966254)) (node (lf 59928551661581) (lf 131956428636256) (lf 59928551661581) (lf 59928551661581)) (node (lf 1892547) (lf 1130534358286712852) (lf 1892547) (lf 1892547))) (node (node (lf 29139004465171) (lf 3211559) (lf 8707836071577133973542) (lf 29139004465171)) (node (lf 105015642742935) (lf 1144030864524427348) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080987069898653896) (lf 1135019264605519912) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1080992019110461640) (lf 1130538759554515012) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10551960982613777399830) (lf 3473755) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 1080976068271767568) (lf 8523341871) (lf 8523341871)) (node (lf 135804250415255) (lf 8855446061760190873654) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144046262788374702) (lf 9002749773083725561864) (lf 1144046262788374702) (lf 1144046262788374702)))) (node (node (node (lf 7231862348606289805445) (lf 17114783927) (lf 7305658328797149446158) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 10940022812) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333810761) (lf 12214337590) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523620447) (lf 1130522262853320712) (lf 8523620447) (lf 8523620447))) (node (node (lf 112711552835723) (lf 1974497) (lf 9076734915458884042774) (lf 112711552835723)) (node (lf 64324987297813) (lf 123158389325864) (lf 64324987297813) (lf 64324987297813)) (node (lf 121509793800333) (lf 954848888547295260) (lf 121509793800333) (lf 121509793800333)) (node (lf 6778560549) (lf 1130504672546062372) (lf 6778560549) (lf 6778560549))) (node (node (lf 954862087519248530) (lf 3211577) (lf 8560262128882793775160) (lf 954862087519248530)) (node (lf 12416639157) (lf 1144052854756982908) (lf 12416639157) (lf 12416639157)) (node (lf 8929188018558074372242) (lf 954857684640202796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727060930637) (lf 1130537660848177232) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1835164) (lf 3178857) (lf 1835164) (lf 1835164)) (node (lf 581699) (lf 139648446742556) (lf 581699) (lf 581699)) (node (lf 48934106603593) (lf 1144030862041055296) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507192074449) (lf 8560172030501967134728) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 10134610055) (lf 16577798329) (lf 8781541969884674048014) (lf 10134610055)) (node (lf 15906349229) (lf 13691805772) (lf 15906349229) (lf 15906349229)) (node (lf 114912455598217) (lf 16107044928) (lf 114912455598217) (lf 114912455598217)) (node (lf 12986944728738600517712) (lf 972862741059141644) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 25840603750411) (lf 3211529) (lf 7674728330355460833316) (lf 25840603750411)) (node (lf 134702859460757) (lf 954870335600754742) (lf 134702859460757) (lf 134702859460757)) (node (lf 61029271330887) (lf 8855446048566051340318) (lf 61029271330887) (lf 61029271330887)) (node (lf 7047274535) (lf 1130504672680280102) (lf 7047274535) (lf 7047274535))) (node (node (lf 118208171532423) (lf 3178821) (lf 9003074065242245660740) (lf 118208171532423)) (node (lf 1466539) (lf 16912449552) (lf 1466539) (lf 1466539)) (node (lf 134704738771141) (lf 1135002771931004974) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057627309) (lf 1108015258960576620) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 125906229502117) (lf 3482023) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 12080021544) (lf 125907840344261) (lf 125907840344261)) (node (lf 14564368585) (lf 954875276826361932) (lf 14564368585) (lf 14564368585)) (node (lf 7852679219) (lf 9002983960264349253640) (lf 7852679219) (lf 7852679219)))))) (node (node (node (node (node (lf 286725) (lf 16577880275) (lf 9076842994153359736840) (lf 286725)) (node (lf 1026915284114751620) (lf 3277173) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 639016) (lf 125908377247941) (lf 125908377247941)) (node (lf 1007709) (lf 1144026463994495052) (lf 1007709) (lf 1007709))) (node (node (lf 13356032135) (lf 16443580633) (lf 9002947934765865107470) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 14228676692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013001) (lf 116561655005256) (lf 119311039013001) (lf 119311039013001)) (node (lf 15101321425) (lf 1130537656284774412) (lf 15101321425) (lf 15101321425))) (node (node (lf 81605370723245044590043142) (lf 3244301) (lf 9076689887159191650340) (lf 81605370723245044590043142)) (node (lf 9002839869819446395028) (lf 117660831105088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 100949364644900102929465358) (lf 900815587817930792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986798631) (lf 1130522264866586662) (lf 7986798631) (lf 7986798631))) (node (node (lf 963870385950048390) (lf 3342661) (lf 9076734941847163109446) (lf 963870385950048390)) (node (lf 2056347) (lf 109955994943504) (lf 2056347) (lf 2056347)) (node (lf 134705007206549) (lf 918829986730311726) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298240007368016167084) (lf 6051162634893771505672) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 1597575) (lf 16980549845) (lf 7969930265536739541004) (lf 1597575)) (node (lf 1035923583015338118) (lf 3506557) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768159698950) (lf 123156845821996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056395) (lf 9372026969911710318676) (lf 2056395) (lf 2056395))) (node (node (lf 109960357789828) (lf 68727329366077) (lf 6125057705276382412822) (lf 109960357789828)) (node (lf 16040583343) (lf 900827138327379996) (lf 16040583343) (lf 16040583343)) (node (lf 15772246155) (lf 16107044942) (lf 15772246155) (lf 15772246155)) (node (lf 942187) (lf 1130538755930636302) (lf 942187) (lf 942187))) (node (node (lf 1204243) (lf 3522845) (lf 7969822193439333613606) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 116561319460942) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62128917192777) (lf 954873077803057192) (lf 62128917192777) (lf 62128917192777)) (node (lf 13282160193960349040680) (lf 1130538758749208632) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14832345237) (lf 3244369) (lf 8781713156148537688168) (lf 14832345237)) (node (lf 12684992669) (lf 109955995140112) (lf 12684992669) (lf 12684992669)) (node (lf 52232641372183) (lf 8855392017465150701620) (lf 52232641372183) (lf 52232641372183)) (node (lf 110621361578709332567834702) (lf 6124994647185017716744) (lf 110621361578709332567834702) (lf 110621361578709332567834702)))) (node (node (node (lf 4630814725) (lf 65427854778423) (lf 7969669057857863204878) (lf 4630814725)) (node (lf 7181033515) (lf 85766403489808) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874311) (lf 100067638165556) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101304989) (lf 828747552714588168) (lf 15101304989) (lf 15101304989))) (node (node (lf 42332338626571) (lf 17114718431) (lf 9076545764274534137878) (lf 42332338626571)) (node (lf 12148170899) (lf 1134993975838007326) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082829) (lf 139654889193596) (lf 114912724082829) (lf 114912724082829)) (node (lf 8929278100447367282850) (lf 1130494776001740822) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10182981059645553156114) (lf 3162411) (lf 7674728341350577111096) (lf 10182981059645553156114)) (node (lf 9076653869361651925142) (lf 1144031964036055126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1080987069898653896) (lf 963886874261880872) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040960235) (lf 1130531063107223622) (lf 16040960235) (lf 16040960235))) (node (node (lf 14966579351) (lf 3408225) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 10469310492) (lf 12819226783) (lf 12819226783)) (node (lf 122609976533143) (lf 112155421147200) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856946257) (lf 8560036922513145774088) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4764803079) (lf 140204310323415) (lf 8781397854696597929998) (lf 4764803079)) (node (lf 11068532865973856059404) (lf 13087637548) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502125765) (lf 117659958689846) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523604047) (lf 1130537656016338952) (lf 8523604047) (lf 8523604047))) (node (node (lf 774704907278172292) (lf 3219847) (lf 6789149506826970382372) (lf 774704907278172292)) (node (lf 99517816152213) (lf 1008900885470511148) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898132620) (lf 9372080982320913285148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443613413) (lf 936838892849070116) (lf 16443613413) (lf 16443613413))) (node (node (lf 47832446984211) (lf 3473723) (lf 9076861034940148318264) (lf 47832446984211)) (node (lf 516147) (lf 11677319184) (lf 516147) (lf 516147)) (node (lf 48933972254741) (lf 8265096202707324796972) (lf 48933972254741) (lf 48933972254741)) (node (lf 110016824881924623630630988) (lf 1130534362850115672) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1351843) (lf 3342697) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 100066161770526) (lf 1663171) (lf 1663171)) (node (lf 1549287205854937160) (lf 7822338331533634011208) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16175177961) (lf 8707754990291166740488) (lf 16175177961) (lf 16175177961))))) (node (node (node (node (lf 548871) (lf 2007157) (lf 9076437672385918910476) (lf 548871)) (node (lf 30239724216359) (lf 3211639) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 16107044904) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827037) (lf 9371909871923351961676) (lf 1827037) (lf 1827037))) (node (node (lf 40133315338247) (lf 1908921) (lf 8707908115977032499214) (lf 40133315338247)) (node (lf 34637770711055) (lf 15033172035) (lf 34637770711055) (lf 34637770711055)) (node (lf 7969930299079227113608) (lf 138551887888456) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15101305041) (lf 1130494775464869902) (lf 15101305041) (lf 15101305041))) (node (node (lf 783713206178758790) (lf 3490065) (lf 8781587017975575740452) (lf 783713206178758790)) (node (lf 31339772796967) (lf 1080973874818842696) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843434573) (lf 98961281417256) (lf 62127843434573) (lf 62127843434573)) (node (lf 15638257863) (lf 1130534359494672422) (lf 15638257863) (lf 15638257863))) (node (node (lf 253979) (lf 3260743) (lf 8707836094666878156880) (lf 253979)) (node (lf 4362575917) (lf 117653515862032) (lf 4362575917) (lf 4362575917)) (node (lf 9003002018649834406036) (lf 900818886352961588) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298240007367613317292) (lf 7969624018563054534664) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 1597587) (lf 16443416757) (lf 8707836057283482812428) (lf 1597587)) (node (lf 22542605918217) (lf 3408255) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044231) (lf 98967723868206) (lf 127008023044231) (lf 127008023044231)) (node (lf 6510321749) (lf 137997836312584) (lf 6510321749) (lf 6510321749))) (node (node (lf 1138699) (lf 114852565098911132447113276) (lf 7969732112650693017622) (lf 1138699)) (node (lf 131404458745999) (lf 1080949679992627228) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551710789) (lf 131955623329876) (lf 59928551710789) (lf 59928551710789)) (node (lf 106994141370981130044981282) (lf 1130504671472320532) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013707411) (lf 3490079) (lf 8707745999584586399782) (lf 12013707411)) (node (lf 105015777091735) (lf 131954482479182) (lf 105015777091735) (lf 105015777091735)) (node (lf 101553901350691461298487368) (lf 1135017065582231592) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13282160193960214593576) (lf 1130517868833275972) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 103914386137229) (lf 3178841) (lf 9076897092324469669996) (lf 103914386137229)) (node (lf 4362592311) (lf 131948912050192) (lf 4362592311) (lf 4362592311)) (node (lf 103367511432038939215151126) (lf 900819985864589366) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192058031) (lf 8707538817509052563464) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 13221568645) (lf 13798700558169410289718) (lf 9076473702282449567758) (lf 13221568645)) (node (lf 15772000427) (lf 112163272884240) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 12080234548) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980353229) (lf 891797947497889800) (lf 16980353229) (lf 16980353229))) (node (node (lf 42334217707533) (lf 17114833121) (lf 9076626829067826954262) (lf 42334217707533)) (node (lf 16308920467) (lf 109964249595944) (lf 16308920467) (lf 16308920467)) (node (lf 121510062301381) (lf 900805692213231644) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047258181) (lf 1130522263792844822) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525670547) (lf 3522861) (lf 8560181064089500958776) (lf 117108525670547)) (node (lf 1515577) (lf 1080987063388209219) (lf 1515577) (lf 1515577)) (node (lf 5839151123) (lf 1135030259721961512) (lf 5839151123) (lf 5839151123)) (node (lf 16040943787) (lf 1130538759688732742) (lf 16040943787) (lf 16040943787))) (node (node (lf 122606218043535) (lf 3539297) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441187619047702584) (lf 10469507100) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8191327264458147414166) (lf 116553870327872) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1657386792662171728) (lf 7231952413996934955016) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 2617434119) (lf 16577896681) (lf 8560117990604973473806) (lf 2617434119)) (node (lf 15906218155) (lf 524323) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035271) (lf 139650191573046) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114603743) (lf 1130493675819008012) (lf 17114603743) (lf 17114603743))) (node (node (lf 918828892453707908) (lf 3326211) (lf 8560036937906308562980) (lf 918828892453707908)) (node (lf 103916265447573) (lf 954870335063883822) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232238784583) (lf 8264961087021922041886) (lf 52232238784583) (lf 52232238784583)) (node (lf 16443547813) (lf 1044925283906158628) (lf 16443547813) (lf 16443547813))) (node (node (lf 10256777031044682629126) (lf 3375425) (lf 7969930296323065118788) (lf 10256777031044682629126)) (node (lf 1564861) (lf 13422362640) (lf 1564861) (lf 1564861)) (node (lf 64327135043605) (lf 9297969756748374245422) (lf 64327135043605) (lf 64327135043605)) (node (lf 110016824881924623227781164) (lf 1130534363923857512) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1351717) (lf 3162479) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 117658348077086) (lf 55531042086981) (lf 55531042086981)) (node (lf 119311441764553) (lf 1080973869248528456) (lf 119311441764553) (lf 119311441764553)) (node (lf 16175177937) (lf 8707800026287440527368) (lf 16175177937) (lf 16175177937))))) (node (node (node (node (lf 1106053) (lf 68727329169461) (lf 9076473701182937939980) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 3342711) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 98967589650476) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810587) (lf 1144030862041055310) (lf 1810587) (lf 1810587))) (node (node (lf 9740061023700435124228) (lf 2056315) (lf 7674674278363839266836) (lf 9740061023700435124228)) (node (lf 11142328850567594819598) (lf 16107044931) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262142083443753096) (lf 117661435084876) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1843417) (lf 891797947900542990) (lf 1843417) (lf 1843417))) (node (node (lf 95668115988614) (lf 3326229) (lf 8707836070477622345764) (lf 95668115988614)) (node (lf 30239992635415) (lf 112155421147171) (lf 30239992635415) (lf 30239992635415)) (node (lf 44535523123217) (lf 1008906378532012072) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911015) (lf 1130512370469748792) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269899) (lf 3391821) (lf 8707908152260916215888) (lf 1269899)) (node (lf 4094074909) (lf 900814488306286608) (lf 4094074909) (lf 4094074909)) (node (lf 1761367) (lf 7896107282434980642868) (lf 1761367) (lf 1761367)) (node (lf 62129856897103) (lf 6124958618387998687240) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 1409359877) (lf 9298262528114529304756) (lf 6124985643284297842702) (lf 1409359877)) (node (lf 57727112241161) (lf 3539327) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 112161863598126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6241820749) (lf 1130480481410842632) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 9335178535360133824700) (lf 7231871356900223533078) (lf 9597722763)) (node (lf 16107552940) (lf 783715955963707422) (lf 16107552940) (lf 16107552940)) (node (lf 51132727140365) (lf 131955757547606) (lf 51132727140365) (lf 51132727140365)) (node (lf 1876163) (lf 1130522263658627092) (lf 1876163) (lf 1876163))) (node (node (lf 14161436819) (lf 3309861) (lf 8560226090190170095654) (lf 14161436819)) (node (lf 100617327796375) (lf 1008922877850550356) (lf 100617327796375) (lf 100617327796375)) (node (lf 132505178579145) (lf 963882476215304232) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175145189) (lf 1130533261996294212) (lf 16175145189) (lf 16175145189))) (node (node (lf 34636696838159) (lf 3342681) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309039) (lf 109956397858832) (lf 4228309039) (lf 4228309039)) (node (lf 122610110881943) (lf 9371846809433940754486) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144046262788374758) (lf 7969732104954111623176) (lf 1144046262788374758) (lf 1144046262788374758)))) (node (node (node (lf 11074183301) (lf 16577880247) (lf 7674584203072756809742) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 131954482479120) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 131953475846196) (lf 57730333745221) (lf 57730333745221)) (node (lf 1826911) (lf 972852292208517128) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017453136196747268) (lf 2072817) (lf 8560226081394077073430) (lf 81000834017453136196747268)) (node (lf 31339638464533) (lf 13086867496) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510062301325) (lf 1080949679992602652) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693605) (lf 1130537656955863062) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136348821) (lf 3391797) (lf 8707800052675719594040) (lf 117110136348821)) (node (lf 35737953542185) (lf 1144037461594194016) (lf 35737953542185) (lf 35737953542185)) (node (lf 16309215443) (lf 9297969755648862617644) (lf 16309215443) (lf 16309215443)) (node (lf 68726792478797) (lf 1130531063778312272) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 15033680028) (lf 3260771) (lf 15033680028) (lf 15033680028)) (node (lf 175926223011896) (lf 123155772080156) (lf 175926223011896) (lf 175926223011896)) (node (lf 9076798001593970114710) (lf 139646433083456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175194349) (lf 7305793433487435923464) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 10134560903) (lf 2023641) (lf 7969885230639977381902) (lf 10134560903)) (node (lf 11611185293) (lf 13423370312) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147913) (lf 14227767360) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114587295) (lf 1130512367516958732) (lf 17114587295) (lf 17114587295))) (node (node (lf 25840603766799) (lf 3514795) (lf 7674674287159932289060) (lf 25840603766799)) (node (lf 134702591025301) (lf 954870335466537012) (lf 134702591025301) (lf 134702591025301)) (node (lf 61028331806735) (lf 7896125284738862252062) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449944167) (lf 1130537657895387172) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615985488019) (lf 3506497) (lf 8560262135479863541828) (lf 100615985488019)) (node (lf 1564851) (lf 14362001424) (lf 1564851) (lf 1564851)) (node (lf 117112149942421) (lf 9371765740242601426990) (lf 117112149942421) (lf 117112149942421)) (node (lf 130307900154029) (lf 1130537662727225452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 88255274414891845003001860) (lf 3375473) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 139648580960286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14564384969) (lf 9298239987019668127816) (lf 14564384969) (lf 14564384969)) (node (lf 1974481) (lf 8560262102494514708488) (lf 1974481) (lf 1974481))))) (node (node (node (node (lf 1597573) (lf 16443662549) (lf 7969876222341210996748) (lf 1597573)) (node (lf 127005875364007) (lf 3375485) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630151012359) (lf 112161729380396) (lf 56630151012359) (lf 56630151012359)) (node (lf 1826971) (lf 1135030259721961550) (lf 1826971) (lf 1826971))) (node (node (lf 9740205152083120300038) (lf 2089211) (lf 9002947938064399990804) (lf 9740205152083120300038)) (node (lf 12819226791) (lf 16913031292) (lf 12819226791) (lf 12819226791)) (node (lf 5302214667) (lf 139651667968076) (lf 5302214667) (lf 5302214667)) (node (lf 942181) (lf 1130531059349127182) (lf 942181) (lf 942181))) (node (node (lf 44531361898505) (lf 3375389) (lf 9076843009546522525732) (lf 44531361898505)) (node (lf 65424633159703) (lf 1008918479804039244) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395977) (lf 109955995140136) (lf 53331750395977) (lf 53331750395977)) (node (lf 9076870068535266164902) (lf 1130531062167699512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10478164998020038606868) (lf 3359055) (lf 8707908156658962727000) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 1080962874132037648) (lf 8389107741) (lf 8389107741)) (node (lf 48934106488855) (lf 9298077846437966217268) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438324303) (lf 9076437670186895654920) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 2483134469) (lf 65428660084791) (lf 6124994650483552600078) (lf 2483134469)) (node (lf 57728185999369) (lf 139651063988259) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964805) (lf 123156980039726) (lf 48933166964805) (lf 48933166964805)) (node (lf 6241755165) (lf 738675560167014408) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624270987) (lf 14093884496544902529118) (lf 8560036930209727168534) (lf 13624270987)) (node (lf 1966252) (lf 1008895937332641822) (lf 1966252) (lf 1966252)) (node (lf 100344827939109294114947140) (lf 138553498501216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1892515) (lf 1130537656821645332) (lf 1892515) (lf 1892515))) (node (node (lf 46731190509587) (lf 3227943) (lf 8707908129171172032550) (lf 46731190509587)) (node (lf 135802505322663) (lf 1144030866671910996) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159329734856) (lf 1144026463994478632) (lf 123159329734856) (lf 123159329734856)) (node (lf 1925227) (lf 936857584546742342) (lf 1925227) (lf 1925227))) (node (node (lf 10551960982613777399822) (lf 3490139) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 1135019264605519888) (lf 8523341855) (lf 8523341855)) (node (lf 135804116164807) (lf 9371954895824997842998) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144046262788341934) (lf 9076536749378697986056) (lf 1144046262788341934) (lf 1144046262788341934)))) (node (node (node (lf 1105927) (lf 16577781975) (lf 7674593210272011567118) (lf 1105927)) (node (lf 33538124849165) (lf 13087506460) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933703852041) (lf 109963377180726) (lf 48933703852041) (lf 48933703852041)) (node (lf 6510338079) (lf 1044920334828765192) (lf 6510338079) (lf 6510338079))) (node (node (lf 95118293049477) (lf 139654890127584) (lf 8560262110191096102934) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 131954482479144) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130305886822541) (lf 1080949679992717340) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906709733) (lf 1130511269615927332) (lf 15906709733) (lf 15906709733))) (node (node (lf 954862087049461892) (lf 3277113) (lf 9076770962947600744504) (lf 954862087049461892)) (node (lf 12416630964) (lf 10469212176) (lf 12416630964) (lf 12416630964)) (node (lf 1744981) (lf 900814488709169196) (lf 1744981) (lf 1744981)) (node (lf 68727060930605) (lf 1130538760359821392) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 303139) (lf 3211625) (lf 303139) (lf 303139)) (node (lf 614467) (lf 10603528222) (lf 614467) (lf 614467)) (node (lf 53332287348809) (lf 1080987063388209216) (lf 53332287348809) (lf 53332287348809)) (node (lf 16175194345) (lf 8707745983091911983112) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 11208351879) (lf 16577667257) (lf 9076689875064563744782) (lf 11208351879)) (node (lf 15906218125) (lf 639011) (lf 15906218125) (lf 15906218125)) (node (lf 128107668906181) (lf 16912449600) (lf 128107668906181) (lf 128107668906181)) (node (lf 1585320401457348696) (lf 1130522263121756172) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 43433863536651) (lf 3260681) (lf 8707745998485074772004) (lf 43433863536651)) (node (lf 134702322458773) (lf 1008913531129298998) (lf 134702322458773) (lf 134702322458773)) (node (lf 61028197523471) (lf 810742494416699432) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986864231) (lf 1130511269750145062) (lf 7986864231) (lf 7986864231))) (node (node (lf 118209782210711) (lf 3195205) (lf 9076861041537218084932) (lf 118209782210711)) (node (lf 1466523) (lf 17046683664) (lf 1466523) (lf 1466523)) (node (lf 119311307415701) (lf 900815588220796974) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104127590573) (lf 1130538762238869612) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 125905692565637) (lf 3539313) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 12214255656) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101272265) (lf 963882476215320652) (lf 15101272265) (lf 15101272265)) (node (lf 7986896947) (lf 9076770936559321677832) (lf 7986896947) (lf 7986896947)))))))
set_option maxRecDepth 524288 in
private def p40715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41f414f8e9903d20c3402f92a51806301c114847b0e3641e483f88cb11c6304c83d87990fde303a954c47918054a9e23d8c02a54b1a24951c67503b54a86046808f00ce018402d805920aa40e494fc2d725214a76186805f249d4a4600680010dee1b44948529b88ca0f9492b84330d621ae42e385c1253218ac26184a90032103a94cc68f099e14fa941d037061a0484046808f00ca018402f92832532493c82f5299a49e416c2328c02a52f11a493f520f8dd2136c209454189a21fbc2a04a09801600049074913943a244a4f7ca1b13dd23b64768a089d473a94751862aa5231cac0fb9267a51a277a92ac46524ad2746378805b081d238e37f800f001a1b2c3e287410e56277447189d113de1abc41e87a8a06f0c34031806500ce017c92a903725220fac09080c300c60194030805f245642ec81f8113017e499c85e869508da151429f87ef09d219440ee526780ca017c9158063024242ec94090bf24ce430c3f282bca4d3270c4c2521380ca018c02f812121764a0485f83e5011a023c2b3921324d2165c8618715087140de92a830d00ca019c030805f252a40dc947905ca06f017c1869255252a04840328061245640dc82f529583860604014810ea5271fd415e5291a1724a3e0f48222a427159c00580012425483e0a4920f0bcd4a3650e8932a517239c21c89b124ef165c2f352638386045292ac30d07d60484046808f00c6019403380610116017c93b904524c64a04945928d24aa40fa946c06300ca0aa415090c3217e499c85e528b88da300a933c06300ca499c8499289811a023c031806524d2489c49c8565097a429c86290c103ce015c375827905fe082a933c6f70d9e0234047800f0002159c9335277861a0484032806700c2017c927928920ea49dc82f5289811a023c601830d00be493c81b806100ce019482e92890d2a077474c8e97251641ac1af85f70746061c099926aa517019c030805f061a493c81b806520ba4a2434a81dd05320a7c74c8e97011a17dc0c3813307120e8c6008bfd86a22ff2944c06500ce018482e83eb011a023c045805f24ab4954601503780be0f9481b927d8b7611b4219503780be4a04186924f011a023c03280612506418483186cf24fa40dc09681870b2e172c83486f9250f492c25584bd0e5641944f187ef11d2150c4d992858cf217a2941c30d24f14a06237927f8e1e495a93ec567011e003c00580010d9e0fe44c188e9122a05140cc927b8d32077293cc05f24ef07a490f52758b7611b421b5273825e0e22938c05705fe057a927c1c3249d24e637b86cf001a0004913872b019e279c0fa88f191e224e248bc8f1122d03060cb80c0a4df09e415f526d8ace49a2935c29f05320e22934c00f00021b3c37b92678e56482c1fc52138bce484c4d88a1d019a244c0a252658bce48441fc5263a0860a8485c526193ea26ca92fc0bf0221497631583750365496e1f28432a08b411415090baa4b348c4249525787ca10d292ac1e924a949161f29244a4ab08a4388871d092548e6014818a925348e449452538a06494690c892ca49f04440148180946728cc4d0524d8e8e1eda925c6f9241949261509040a48f227c11587170e36232a922c71d0869490e38d8228a48307a4115523f825a060291ecbe903a62f3a91dc19903b948e651689c4a46f05540a78030a46b19242c652338e3248c61f28438a45f26b4340522d87ca1c7421c522b83d21c7411552298c8a14d42714cf783a633da483ca11120d489e37b920c933f28b44cf522593ea24524f5ca1113d5488e32284e2a41f483c4895221943a25fa90fc71d045148764f58a111301486e49089c6a43323d44d0494b9446252a4d6ca21138d26ae4e689ac91e723cc4d55217930a270c49b52158ea61f4a909c00f00020fd42f3921192fe483e50e89b0a37f1abc8df897ca41b003c00086cf07ee1cac905c97f143a277a4fbc9f70f9d482638987b6a40f1aec36087b6a40b1ac435987b6a40724945134a2b8fa227de5158a2d13ed27ee47a89faa3cf0e6c8f35201a386287a45fc89b0cce1e6445f51ff869a47f61be82b0a3f707ac0f68388a3f3226c33383b50f3247e41e851bd913646f28fcd1b9118546f63cc91bca3ef129431551f5913a0ea43c188b6a3bb22648ee51f3803204428f8c07d02210c8e1d78322a3df25c4490ca231241251e8ef83ce921f25dc09188f791ee243a124c8e3128e09226b0c393071e35824abca2312ad47b61f383e90c55131e263862aa3d704ec407858ea3d3021421a51e78c821d7c45651e5858a478e12583a1071147860c68641033d477e510897086470b0c19151dd8c8222aa8edc6ed0821476649887bf943624ea3dec7bd0d721efa8ebc0f92389045608a8021022d475651b8979879e23e647c897892ab23e44aa51d391c627443574a3393fa28ca8e8c79d04861f3c14a89f712a328b44a851cf8aa2163a8e6c7cf115a27e4510ca231441471644d91c4a397063c1d983d3037e47264b791c7945a24a28e2c669031e1e641df88c3037e24be51a89cd125d470e5168a2aa38327748dfca1b13a146f61da8667118646ee1e991b9945628b44b751b7872206341e980cb12ee0684492c8f7124946d628c83d78cb61a021eac3d706c20f528d9c18d0c6a0e440cf51b18f3a1f42342c4a309c11a0e34286030d05) (ReplayFast.packedGroup 6 0x4a261b6896f145a258a943cc0d24eb1464603526f87620f3a936c393115149961ed83f6a4ab0f74210524b94362622924c6170c52138a913c3131a25484e0ef81f491532264454520d80ee02928e0c899073222a2401c8a11005431e1ed86cf08a60fda862c7bb2187092c1c450c184de0e22401c8030c5542f616b86d1008607da85dc6cf08ae1caa4adc3591276286c4ad50b9825a056a077c3c70f7903b6076801901dd42de835867ea12719241fd84e29063063c1dd8101037d0bee1d882fa904720c441186c6a0fb0e743b288aca0f30e4c319865920e31a04835c3d320d3272c4e689768cf718bc2f0867aa0cf22743258827116d419631e875d239905760ae801b02c541760f3804d0dde0bd410440ad815a005c055505580b21032473c01511ce2392826c74d095140fe042903ea0971a044619049a3862712822c00f0002499281fc3e50b961c6421c4ec5879249f25fdc6e30815232e372873c839f1b440fa4117822e073c4658c0717f61e94609454183d2150274bc3e524e924e6915871d07ca045c0bf84388a830cc411442998d2a1502006c29900c6003403380652172018482182a10242434c471c7f70579003614c812100c60194030805f001a42ec822808f83d21c74113400d85320234047806300ca018402f8e97207e4a0485f800d21861c5415487e52082495c3dd84650e8e42dc86084bd24962314863400d80ca3a5c14c806300be018481f9281217e3b1c76283e5001a045c08981cb003202fc49c90b708ca4a6492b84330c561ac492a45418fee1512006c0651d2e0a64031805f00c240fc94090bf011a023c15288e3209224e485b84650a82495c8608719001a431c3fd8885218924e60318065011a023c9138939097a429c86087ef24dd4126032806300be4a0485f83e506961c6421c92570b72119485e90b72512484c849503d8d32151274bc05f03d21c74030806305323a5c81e8226a0831f943de503d85420a8c8264e978e3a07a402f8e97044d3c0e0f482289d2f0a8414c808d011e018c0308c0308de119482490410dee483449c80cf097a40f45fc827920950a66090806500ce018402f82991d2e41d47819130a07315d42c1862a9d2f0a6474b806500ce018447a905c9d2f0a64033806100be07a48328e9720fa0a8c38b82269d2f023474b8c0717f61e743fb8c0e9d2f1e44033829900c2419474c8e9703d2023414f88e306620d0419b926b180e40e43fa8c0f057e1e641d38c1303ba19bc4655039811a019c030907f0dfe023c83c90390d2a4aa40ee9071074e48340678bf8a073019c030907920d641dc82a8699207206940ee5055811a023c033806124da4a7c838905525421bc48e048e391c602345ff506580be3c0e0e18f02a0bf07a438882269e070a8408b4e8d909e1a7c395429982420194030805f05323a3482f8f0320c3070c82dc18300520442781cf051e0617042e381c324be18ac81bc1db0c8e0752746c29900c2019447a805f20c249248318e8d1d1e0f94046808f253610e482d86b10d721bd438a920d20ce12ac25e893920ca40dc828506191ea019403082990b9641a42dd90610b2e3a34747808d011e017c940929b20c6416c37c86cf250d23d60e188f4a55f0b341c452918c92139a93cc82f112949261f2846f0e1e10da74dc2c506890a6602f81e90e3a0a64113492d8386492408744b180b2057a17dc39307a50a6693c8337067a0d042588121011a023c03082a105460a6474d8e9d211242141c48c030dfe0bec233847320e6420c49c920d20ae033c13a8bf885f70484258806105423a7493c8337067a3a6c14c8389011e023460182a3210a0d04198871d03d2017c17d873b12590bee030906d0116420c24b889505f6415c948929f05a640ec09692ab80b24a762c4815e85f71bb402d827505f6082a8e0c275040d2576946895c801b1bdc007800d0e821f1436586af23821cb2924c02903053a4e50d89dc91d323a44d985e6925b303c1f28439180e171c3cc927d182512c6258871d00be48ac1f2892d087112c62589249011a023c0309279066e300c2328e951d2649ac34c87f703ba0e9c15f525d83224972258c71d07ca017c2588438934304b40c344b18b96171c38e805f24ae12c4915892d82fe23d634c81da89630484046806300ce0184151829f24fa4a740bf8c0717be304c0c78669037624b447a89a10a12140c3cc84b1181e14dc602529d83d2017c1145283871e46f293ec89f11954926150926292bf27d44af507b87ca49f281bc7ef04f21e22471c30d0242018c032806700c2017c81b907b11c6410c85c82a1251d238e186806300ca018402f88e32176411491548e387ca0c34031806500c2017c92490b71d8a40fc763846508664a6492b86b10e2a1c6486190c70a82430447181170226072c00c80bf255549562a8841091c70194031805f250242fc046808f0512238a924c06300c2017c38e922b24aa492283dc30d02420194033806100be4a0c83d907522620a8494a507ba50641ec94e52ad87c6079c02d8030a53b01940338061253a4172955c411254b154431542e985d20bec1c4507b861a017c0f48223250640dc0338061253a41c4030806705460a7c186808d00be41ec0c481c71d3207a4186822918161c6c83f88cb108a304a83dc08f011a0a2403080670546)) (q (ReplayFast.packedGroup 6 0x220488887fb109e213437f904aa78b1c3c1f28863278721bc21b911108d243f49e0c03b26bd4efe0d18160a77b0784383831f04314eee38783e508e610d29b5d10b111a4daa9dcc88d22154ede98282a1221e13fc82b53a980b24ea29dac1e10e1208629d9c7110a814ec69d690eaa75f157c2bf83f921f94eb63888f02a75700cc01d8037212a43f42bf83e30dc64ea623f8410a74f078418893a2a74b070c82b53a3843224ec50d88fb013d4e0e4c89379042d4dae880938321d6442403383dd0e12027c481896d132610942cf90ad03c224044e18943042e086418685972732444c969828924c6415c27f910f118a4daa9c1d10100ce442404f890312da264c9cc91130e2207a49c190ad068208a29d0c1a300a242e29ccc3dd0e0a16742125383a202019c884809f120625b44c983dd0b3e1094380910f260b0a8c82f5131a60a017c9c18fb500f601dc03c9101215a43ac8989399273f10ec056539987ba4e6411a90f7015a1204884859f084a26444e1894313ca1c940f087c3057a0a2410d831f273721e48895399a732442424080aca6070784981539987ba167c9b48424a707443402f9383047e08dc04a90f721d6020c04390ad22024e649cd86fb07ba1c944ee8a1b13124cfc9cec87f22254e6e04391010df60f7404190ad00be44242cf936708494e663e187c5057a0a8c8875383a60a4e0c21d844f08c644048848087010a020487590ad20ae046c80c939322224df484a939521ee4e5e4489108a6974d2c4a2539586220b6c4ad9330a727005c01386ed271715f42085383a60a017c9c18087010243ac82b86fd023640649c59095272300dc9c7c09d271b240c4b689e70e554e2e00b802300423bac77381a301d2132c26e81dd03aa056c3389300a7131bf41889331257a4db29c1d30522024e0c99d53879312286c9c2c8fb01394df60d1937ca707022c3908037268e42540d1937d27031254601537d802e008c2bf815a84db09ec1368388a60b43f49828fb508b600ec886805f26fa021c87586fd046e4ce49b6537da21a4c149be90f721fa3ed422d8721220212449bd823721d6020c44890ad220244249a088790ba54dfe910898aa6fb43f47da823f08b6017c9be9101010e021487590ad03c21bf4188936d257a08629bec23f26f7116c01d933aa6e717f40565305a1fa01ec880807520ae01e4875913100be4c1411a937321ed4de64e18942a6cf26449b38724a6ef186c270537380f243ac0f090fd00f644042208077215a44c41ed805f26e6444c18f933f1322270c4a189e504361c949bac2890f860af29b9c07b0e4202b443f848ca60b0784220930508821caa9b8c27f01d612ac26f90fd00760fda9b7c01700421b2c88686cf04fe43f426f80eaa6db1b2c395536b8e2621ac36087c08b6f16dc2d9862aa6d34d8c3955367938627929b2c72b25a24d8e92589dca6c313fc887533d806e4254096803b21fa4d1c0198eeb1dce068c0ad85770b0a0fec07480bb0c56172499e535f87b61b649aec56507f14aa696e90568bab0f9423592a88ba7174c30c85d4a6b7021c92253598aa217429abc8010dda1b1a9aac56707f14d4e99f9343a68605c29a8c6ed0afa4ac28edc3e323b54d3e0318171000a0272971c05103464b8a9a6c31f26614d2e4b689e70e4d4d2621d84670e561b3c87e5347807200d480c534587ba10940b79343a62e263a9a0c59f19114cfe38285a908494cf60e392faa6774c1c033933993ca4cde04e9335938624021a5c71900f610da1a4c34906ee0d2a999c0690162005285ec1df21794cc60f0931ea65f0784189823504324af4396532d8f7623443e0532b9422242a994c5bb086d4c9e00d801703014c9600b8182a6470784119821726434b1404e531f8dfa01bc10c531d87ca10c298dc1e102520c4410c81712633250498bc9f512354c5624580ac8617020421a430786160dc4183521f810e487a989c5b908612126357884913a628745074d5787260e341c78d5683130124051802101d506160c4802303094c4637c86cd0ff61c944ee8a1b141a212a987c1e700a6080a986c35306ae31723c7c12d02b11e2e3c786b30f154c2e29a864509d54c2644c863d019e41f43b28267144a25364fe894c929f25ec4a753078df61caa982c9dd14364c0e49d8989042e03ec969420b8de2082a980c5770c554bfe05b80e6a5fb0f041a152fb825a060a97ac51d25e94be637484df0f1d4bde8aa91590f8a455a97ac0fb0f3a4212979c51d0a5a14947005191a32246343e2918ea5e325b44f351318df61bf489841f583be00fc13081f4a5df04b40af52ed82ae0c12975c0b7021d4ba605b80eaa5cf1c6c11552e58226093405b828694330db44bd896a92b328644ac52e3816e03a2970c55310194b7e4c58a03943a280a96ec0b702214b6e1728158a5b307ac1268030a577019c95d52d78626086296ac0250d8d4b4e38492d187ba108a967c2a905794b361ee807308494b2e49a8a0793ea281a964c2c507114b1e0f487170d8d4b163df88faa58704d42d9855ca583079c363493392664afe50e88fca57b1efc4ee49a5a496269295dc3dd0846026c95cc989143623ea95bc461088e394295ac51b1bdd4ace79282d71d7d473644c91cca5630f8c24092a9809e1042950c6c71142201c315529f80b2104294dca1b11c1) (q (ReplayFast.packedGroup 6 0x417c114829f061a0cdc136884f0b2e10dc39d82bea78f07a41a0921ea78b06bc38783e500c60274481896d142e4f148898315109e165c2d0843708e644229e2c8fd143a25fc0f4887b22124f1490f53ad80c2500482b49618d461a6c19cc311043106de447910121ee06dc80c934712c106de87b910100ce0ce40488233036e43aa19cd0f7278e4424880806702121a7c34d887522264e642ce83391322415c4e18943142a505c42790eb061a4eb29ecc4df08254f1e88081090d924eac4438893222243dc36986d9221a43f423f93c720322586a0690eb046625829e3c3e300aa4ff29ddc6a10d3e1a6c2d4933f062a4d764c893e5109d4c162bf858127f243f294bc2ef05ca0e224b0c06702121a8c350869b013a23f4481890111f628744b689c3143623944c98943084a258487593030432085c82b828927c202bc00a81672841258694b905e90a34e649bc80a08673019c9cc859d132226244e18a1b142a23ec427809d061a0c5401b90ad212a070c91f4109911e0424048808d1dd63b9c87b823321d607a4388940d20be08a480c829f036e44041f28339109b0cdc13682bf0e7610d219cc10921ee08cc8759305221e503480c808d012206dc88093e722261bfc38881e904522234884830d215a16849ec87fb109e283c5068a1d143625fc4d7935c83731fa439e41b78e2207a4114830d260a443c82f829f252e262c4c88989143a270c50d897f142a26bc4469109036e444c2ce85e70bd2213431788bb117a4f1a0dbceeb1dce21bc19c8341222209b4856935f057e167c87e873b0e6e179c1f18850821306dc0848960836f0194030940b21d504260849101035e027448089c312864f7c88980a121d650340db90188143078405041b7821244040d7809d27be444c47d8a1b1232240c4b68a17136e1c3c7758ee703d208a482f9409061a0f0482b93bb221206dc856833704da0afc39d8c02836f16840b981b70372179c2f4862f278d4f7e481896d136e23f450e897f035e21ec437910922224d769ae935f27bd0426033887522260424875831328464ed29dbd05702364062084c8752226019ca06905f281240641449297276e415c4c4898d1436284447d89af1216019c04e8003006e4eac0849095221206d40d1859d250a076294fc31306224a7c8895423928a25b44c993e322124eac9905421a4c642b2a0fc7410ed546fe3a091bea83b068c074541b825205c2a0cc7f3057d505e38381e1042e0a24148910f282b1f7c15e541383460752a08c70f07ca50420d7c70f07ca06baa08c4732651503e0e18110a81b046ca05d05728130a8482f54078d7a1afc018505b83861c14033905aa7c3078448089c312864f8282dc3dd084a165c82d540587ba0c7c99f93b526f34de44c8540380ce0272a00c1c325b94ffe4bf8a1d11fa02729fec4df081d137626e84cb0c5506be01d81aea7f716fc31553f38b7a061a9f4c1c325d54f8610b93a38512044a94bd305276e443c38092d08173442c05c93a3252e4fa48865297a7461b4c88888871112442487b823321d61c4494b93e122014f0e14d826f017a095a9d1c6a30d3621d488993c321d62584032831327454f0e9f9910d278644043f387110d921cf423490fd11024fe636c9110a7ef132431553f590a61b1a9f9c6d327b14f8e0339398867f0ce419f83888173442c9f180b8a7e311a439e53e9a7d225829e5c70527954fa636f823321d607a438882270fd20a8439e905700c2223488493e1220211a49f490fca7df25b450b53ed85120af2860ca1d13a61aba3c4c7850f1222d486053e5938628529f1d3e327c923b64768984a7d7286c50653e3a7c6223488492978e1e07a411382a120ae01849f4929721f94fa601d809911fa28744bf935f27b14f9e38783e510fa43dc11990eb03d208a44318438a7c744049f1871127cb43ac1198960a7c725849f0c06707ba08cc87581e9044e4c1414493b70542443c82b8701084626244c68a1b142223ec4858099000604129efc6e321f94f2e03383dd0b3e4f2c21253dd816e044a9edd01900a2068c0ad53cb9312263c50d89f511f6246c04c800502e102e688580b927b64f2a9aec70f27ba11a487e83db00764d729eec3e5086e49dc428c55f10a14f6e9dd9109013e23f450e897f0e1e1b7c3f3873d08d243f401d83db07f215949ecc88122214b5e0f0806501431c1c96b409f813e000405053d7866608a29eac3db00760fe29e9c7470f754f462cb93cf861a061a9e5d3cb22154f362d48c0aa79744049e1c067111a442404f890312da264c9cc92bea7530f8c9d4536b861a08a205cd10b26d602e4875896100ca4eec884870f07ca027c47e8901143a270c4bf894327960c4418990ad2226172c9e153cb83c208649e4c707257f21d4889529f8b9642b205cc0b912c3223c87b40b983d2443405c921e90a315942b490fd253e42521adc253071102e69dd910903d21c3c1f2830d06b642b419b833d017206be87e8469086902e601d80b90142058695f897e81733bac77383db00760fe41fb85670142157c25e90951202406409689c300a22584018835901720b4c1c481af02c10d6e18693bb2212018c04f88fd1206240447d8a1d12da270c50d897f136e285c4b0891906b64f1488985a10bce17a40b9862f0cbe0ecc9e3484d90a21a9442653c79dd2) (ReplayFast.packedGroup 6 0x5c437180130e7a1f7c3f4910f221a1b4c00853fb8b8a4feaa14c9450d5e25b44ed5411810a5042a13c3e5285d47a68f490aca8430f9404285cb086d4ea688584270e1e0f94046843b275243aa4e9c7ab0d5e27c450e89d2886b19242c74025884e442c387808d08760f94012807b08690096a1390eb21ee109c1f2808d0876442c7da8065046650a400b8085215a0c4401291130e0e223488485a108b24ff498d90fd22224254371858908210096a148025002e3ed488584270e1e0f94046843b1dd63b9c43d910908b243f43718411081e1924a1085bf0b8a215431584a30d8d508621383e52216023421d9420a85f10ec21a542da0ae104408d805520314ff611980650e0e4ff2a14c427011a10ec93f910aa84f442c213870f07ca023421d93a9810e10d2825c65d2095004637f8741109e283c50b8a1d12da274c48e86af002205c2213c08d0876442c88083dd2752017ca148fb500ee01e403a90ad21d6415c384942721ee224c43e88892212444c888843f0b3e0c7c3fd90fd109e1b8c50989f5131e109c27f910f28571c2c3ef873ca84f44049d494291f6a01e4875870903c201d482b8077215a017c1ee910b062250ac385870d221e444c14884ff0b52509aa15d3a928523ed403c90eb00ee42b418891010e12078403a905700be0f74046843b221650ac884843f0b3e43f4371873d0fbe443c14884ff284d50ae9d494291f6a01e48758077215a0c44880870903c201d482b805f07ba023421d910b10f6221c88991110b521fec4278a1313ea263c4a08427043613fc144910f0fbe283439e5429a752017c00b80272202023421d910b089a110c88490fd112621ec44386e31b02104487b91132222425418385f105b64ee462990eb0b52020c85653b985b6508a4f4ca1d13d14ea6880808d08764ee4884844d087e3ed49d490fca84f086c9bc8426a84b1b642b7881aa84708cc189895b0141242650d890893e728444f94d818dc636029f3c1c303054eb603993aca7930064a0753a9809e02926c0c57f2751258e516896306d90236885808d00be3604043808500f6020487590ad1f6a415c0f093c9112621f444491092226444418f87070b421fec4278a13142e27d44b6894111fe247410d817102e6001407b8098a793021c875807b1f6a0214856805f004e43dc9e493e6a8431c3c21853e7862208cc0f0870f043224ec4a08a1b13ea23ec48d809d269e00ec2cb90fd08d210c29aec31f26b94ec60948567008a0522958d305256243f26c0d10b011a223c6c053ab853a0e229a1c5690bcd4c861d08308a62b0a2415a52bf836a045291cc4ff2472505a6c0d10107ba017c87b8d8100ee01e403a90ad21d6415c18881e10e124c54884859f084a26444c789c313ea250c48d821b02e603dc9f38b6a9b0343dc8808fb5264244246c090eb0466214495f4d81a1ee3ed488093212212017c00b80230042020c03f90ad20ae4eac08d9019268636040d1848f02b60fec0745343a202167c87b909502524ec488993e3062a4d0a9d8d09520ae43dc880886f28424444183910f05b613fc62753aba20244247da93b1257d4c8687b805f2756508c04190eb046621ec88993210141508e87b83dd00be42b443d88872226444438285a9062a4cfc3fd935ca75f4c149d754218fbe0a8c15e54178e0213fc96853538b520c549a94d81a20242b4884859f00be01fc82b88752226174c9f18315131e36d44fa821d12363604a06c0f702e54f2e119809d258a02aa9d8c315279502ae18893b4811b442c0468fb5281602aa2cac04b014902ae0468fb52216223c88090f7276242b405580a30916120c025910921fa4254a06859521d54ec603880ab01464ec424584830096442487e90950b3e4f92a06c3dd03d21c44114830d0682444c382859d13694ec618683112761502e1f2870f08ee10d2a00c1e9243d4ff605087fb27df213c9f78944a7f3218c1a44595a1fa442487b90950ace4fe4889886f22220c1c16d8c510b2316443088594a7f31c241ee859d062626d250ad09521ee444418382db16d126d62b380450bce26c44da8a1d138625fc50a83f90d3e213a428c07310a14fce019804f009643f484a86d905b615bc1fc88ed103521369f2884ca7cf4f1c5bb53e58252159c9f0c1710bce24744b689b6a7bf425487b9111060e0b6c62553c790c6174a9e2c3e308214efe9bc8424a75b4ed4050830d27e6444a91cc10526562632506c6b30f752586310861b0b99213684a86a38096028a0dcd2eb20ad06de02480a2835f01240524109808a159c09483f902e225f405cca1b1231023688580b9036e1c3c08486c9011a222488886d30db2443487e8469037102360db81af02121a8c34d90f7011a4064006811b281a415c87582332646027414489011386250c4b08219215a0c3494f81c32472043a046d0f7036e1c3c1f281091dd63b9c9d6808d046643ac0f493e720be487c14f888d2212283442690ac941b0c34889869f0d3605942d08347109e0b141658a0d142e286c4b689af123a179c0b8855f0252425402893bea75b06dc0d7870f07ca0424351869b275a43ac032809d1202270c4a180a10432444c94f886f086e444423486d921f94eb60db81af02121a7c34d93c5215a4f1c9d6809ca78f4f1c88981e90e1e0f9434f869b1dd63b9c481896d142e)))) (q (q (ReplayFast.packedGroup 6 0x1bf4050932f128a24ec3e1896d1436279c47d936d013a4fa4886533da70227944e18901267950c601d93392175212e0f482a30e8e08ac3dc830d1172212a97cc27f25f14e267da90f7002242b4031939d21d61bf419c9389128a24ec886896d1436279c47d872d013a1f0c9f4d34704fe0afa9a4c5a126914f360d181dca73b21f49a7538b826218aa980c58526014e06008872b0d9a50da9a7c02500221c849c052a98542443c82b84ff190944c627f8dec804b3ed400880252262165c2dc85bb222642b4954830d063e50048755349862a4aa69a78e8d8df23a32898c0251f6a4aa4a1792a9004a3ed40089131215a4d249c591130df24e74a1d9094a73b021400889a1061a0cc487581e1273a08629c5c025226242b404292a91f6a004438c833510e615044d0911121d6425436686fd006e1cac90593cca6df0e8c0ee5349804a44c4856808507ca0044481890126de25b44e190eb13ce250c0f086fd04320c340c3801b0e564d2436486cd0d9e44449c590fca79b02144d0909500221c64a10887308ce444487e86cd277715bc9d2c3db07f144c69548011274a43ac37e913122264d349cec94512da279c39586cd279944c69ce80250e3244c29d2d39d004a1c74898539da552004448089c312864dbc875934d27394dbe481896d13ce4aa401283e5002207a4043871d086e487c19993a4a55343dc954936f1f6a01948758063215a017c03090570542027c00693e920314dbe00890f72776444c37c802526de1c7487580a1128a25b44f3872b0d9a4f664419110a7773ed49dd806500c6018487590ad20ae0a8497353bb804a1c649b7d2a9226300941f28fb50022027c04e803b006e4d1c87e909508ce15fc82a843709be4dbc89852a9804a0f947da801112064aa44b6805f00ca018c03089e721d642b482b871d054210dc97393a4a55300941f28011120624044b689c313ce250c95480852776444c37c80a1269243ac38e8436a777004438c942126921bdc37e910f277643aa9e1c1e104314aa648089c31286240c4b689e7004a0f9400890ad067243ac043871d255210dc9d2d1130df24d2219cc1e10dfa0ce2954d431004b3ed4008910107ba1bec03380250b2e10944c889891386286c4f288fb260e1b34367911121fa15f49ec93470139416e3a593c283734dc40da80f70371009688080251f6a019c00892a922265144856944721d6513c82d830d276a222c4a2911112da279c982505b9f6a019c0c2905b1322270c4f2945328964e9282dcfb500ce004437d905b20ae512ca2989dd14364c0c04d803b006e43f484a857f2741514e0089305260e444436790fd0afa4f6602a93d8a89f44040128011120625b44f3944ea88f44040129451215a4aa48898fb500ce004439081e90662020c2a08223288e061c38b82a1288a25b400d910f20ae264448184ff2896270c69289e50bfa4f64248505b80fa416aa28d2a9222644040128fb500ce0f74008933f1322270c4f2944fa60a4f364459110a7770a8c973538383c2505c1489382a553440443f8025a77643ac87b8fb500ce009448093cb1386444c4a180a0804b43dc9dd90eb255242b40128fb4a797078400886fb07ba240c480896d1386264c4f389430846085c144936d0e5a44343e1879d221e1c4c9e952a99f6a019c00886fb07ba4f2c9d38311015600cc0029347127a25144a08a1d12da27d44bf899312364dc4211816d036a03e495453bba1ee3ed403380110df60f749e68597084a26444c489c31436279447d945122264c1c9dd944ea89b4e84a2553cd9f6a019c9e690ad010621dc889944d288f07a400886fb07ba264c4f38a1708465114983872d044e088c34f8717061a511c42553cda8a24f34889545183d23ed403383dd0e3651444b68903013e0274019803b006e4d1c87e90950afe4f644ef89dd143a286c4bf898926e2511411354518e3607a400886fb1326279ca22822700fe415ca0b910f26da1cb488687c327a5513e01290aca89b25b44818024a89740649a394498236026a012c067013a00dc9a380252129511e3cc910ea5cf020c0f4834125cd511615082a320ae505c88753719f6a0044010936f26e244c29ecc3e300221bec983936d0d924f6488654438dfa078410c894512da3a364f38a171d195106008846303d2487c9eb830d288242b49a7c96d120624749a75441942e279c008830d0666444c37c8e8ca87f068c0ac52aba1761cac87e86cd22220bdc95553d783d24f5aa1ec1e9243e0ccc88985a1181550ee01b809ca67b4cf404e54318e320f94a1854398b3e1092a1bc86d222150d6042843688630f940088c0308b643f42bf805908221ac42185433810a10ca9c9c011010e4e4c8759395222150be032942f03d243aaa18c087087150be032806321d642b49ebc331243d4ea60409230a60b1b349834025804a4e82978c71b27ad47a63a388c50f6d442e3a4862a90fb021c9164427a4164c1a046c90325e21ca2012c011089e0f742af857f260a43f401d93ff07f10046213808d0876442c38783e523d200948858889222221f488987fb27521c1c4499109084e023421d806f0b420c7c4278a1712da2474a0d909500223ed403d859480230094885887d22264ea418f870700de222488887fb112644242d0884f142e25b448e84270e1e023421d845921fa) (q (ReplayFast.packedGroup 6 0x113c0838597084a263c4fa891b1312286c47d898b143a25fc11b90eb275e03cc04c812702e6415c08d93da82e7165c0f482a104460c3495f81729367004488086fb07ba3ed422781070b2e10944c48a1b135e23ec4c58a1d12fe002411b90eb03d208fc87b8721006e26cc88484951096026487e83e30bc606e42e983310a82179c11186b10abe0a84a1645e380223ed400482370bc643aa4d9cfb50022002411b90eb03d208fc87b89b31d1b42b419880830a82088c38b82a1221e415c88084ff00223ed422781070bee32124d9cfb5006e004488086fb07ba113c0838597084a262450d88fb131628744bf8009046e43ac094809901e6178e00b807f26e24eda079c01122021bec1ee8fb5089e041c2cb8425131e27d448d8171061a4d144c48a1b11f602644c58a1d11ca002411b90eb03d208a411187170542443c82b84ff01e629fc00a410780223ed4880844f001208dc87581e9047e43dc2f18331010608a41118717054251148879057131a13fc508890b00223ed4004823721d6020c0f4823f21ee0cc411182a120ae0a7c1448eeb1dce06140c381b50052006c099810724d6046c80c826d0352039a2f1c0111f6a44042278721215a178c4d4c0111f6a002411f889121ed24060f483330e3608922f1d3412211171e0f48229044e0ca4935416385de06940b1441186ba057a0dcc1e925e100267da8011001210ec22d844f08c643f4880910907c606e402f806500c643ac856871d265106e60dc8fb500220024231939684571c6498941b99f6a0044004845b21fa0f8c2319109089e440421d81b90afe016420886b1045642b42dd943484573ed4008800908b643f41f18463221206e42bf843b00b2104437691110d62113c88090f70456165c2dc9113062a4ff48758431810e495a115cfb5002200242319109037210ec2278431220106e6004843b1f6a004422d90fd089e4404231910907c606e42dd9432837343dc7da909500120044227910108c6442485681290372165c2dc91130df20c540b8891d12da285c42787fb27b106e6004843b00223ed4227910121ee425422d90fd08c64424856939307c610dc38c871d22260d2418a8bfe833b271c012ca23135100267da8e8d21d601940088e8d21d61bf49a783e5033a165c01291091f6a4cc484a8009215a17042e585c7010a444ca21830d247e06e487e929f13c627944fa89c3136624040e1905728964e840d1855f03ba19e42f141b980220f6c367803b2176277c4f28a1d138625fc48081c307f2415c2af944c80133ed4012910904563a3487580110dfa50c487e80090e561cb49b686cd0f86443488892f9268e027448089c312864d34439911280134cc484a80111f6a0094884819d1d1a43ac37e943121fa01640f0859713be27744f28a1d1436270c4bf89191276240410b809d013e0a240048005268e06e40b753319f6a0094884819d0456165ca1d890312da26dc955d34327213a369a7822b033a165c012910928823ed2425c3db0d9e4d5234fc03b013908ae0ce85971f6a00449a7869f00be0194031806121d642b482b81e90e3a172c150911304560c340bf8e8d12da240c04f800d25d6406234fd34f07ca00948848fb5002206742cb869f109617042e585c722261be4a1890fd253e278c4f289f5138626cc48085e7013a157c9d09346a53f01640088eeb1dce1cac9b686c90d9a44348888589241f104c90793f6909743dc9a78011004a44240ce8fb5215a4d24889884b0856021c875929f10c6344a425c19d0022009488490f7269e3ed485693492226212c38c869f25564e0437b86fd221e43ac151886304554aae7da8025221242b40ce859713ba278c4f28a1b13ea270c48c89b3120217a404e8679000a4d1c0b781a3036a0762425d0f703d243ac94f886315991a7e87b934f004a44247da8011033a165c84a943b120624044b689c3136e279c50b8943268617a488886792556172c2e3808522261be40508e8d0e564db439690eb061a1a7c88687c303d21c74115884b1d8a22c446f52ab833a165c01291091f6a4254a1d890312da26dc2f4867911f6286c48c90ad025205bc19ac1b503b5067601291091f6a004499e819d066a444c37c9331025a4f2c04293d7134243ac18681e100ca08644a2896d13ce4aaa9e5c011066a444c01291090e42440424a939d8b3a34a2998c3352226067499e802522123ed484a933122024f5c87580651f6a0cd4889909500221be499e943b120625b44f3872b0d9a4e464429110a5f322c497c533180ce4e6495c943a866b067499e8fb51dd63b9c19a9331212a04b44d081850042005c02f8085010601f40e2910121d6415c9e5944b03464b6c13680e6a6634cf40ce8fb500224cc48808719010a21cc2a0911121d61b3437e806527214cc601b801126761b349f4419d804a44247da8011215a018c9ce90eb033a444c2d0831f2885067600890ad267a4e7487586fd1f6a018ca1c943b212a02749a3938113ba286c49d9331063600d41a78ee503462f1c6008391033a50f68f783cca68312549a0543980221bf4481890112da270c4f389430e564d34366911327d321cc888539d804a442499e80110e4250f488084950b3e34a29c4c3dd28714cf67da801121ee4d3c9c48085273a43ac37e806527d2444c38c933d28414fa67da80650022) (ReplayFast.packedGroup 6 0x1b3c22b8108936f00240378a14928b02b4004443387ca165c21946ad801242b4875806f0022175421d86ad2212115c87e804f12890d2e1f2834b00112516875800900de024403d80a48d5b42b4875806f0baa10ec87590f7002200240378091046a01ec441859522224e5484a45d5942e4424856809107ca002400890f70d5a43ac0f086fd046a0c4498f894512da26dc4f390bb0e5643f4364846b0baa157c2f3834b8b2e16841a59112a03300443e187c5221a09f415f46ad8012024403d86ad21fa013c23580a88d5b07a4048871d001201ec11382a120ae487c87b80a300221b3c1ed830d142e442485680090096406484a86ad02124fcc2d0911110da444a80cc3db00120044019804b0092425480c812910964ccc94d897c9f6b01ec92b4e93808a212a746c1a302b200a40734a17801228560488475015926ce38a9256935f01ec92249a98e8e1e1249dc6fb12763a4c9834989878247924b4c9cd12d12476169815e90a3070c08741b980f206e2208c96d12890ce611a83388123004488084112212112c004809100961bec1ee8eeb1dce214448e90ad0b3e10944c889891386286c4f289af0bce17a42af86790146008c0af82f705ca444436687250f860afc15e91e3078e076a48ec00911ca0242428c91d00224404208910908961bec1ee90f7046a2144856859f277e0ce2428d0f72202104488480110896247411a88512226002404886fb00ee04b449d8a1b13ba4c14a1b493b83c20f7449d898904324f44212492d8b2e061a48ed0eb001201e43518090882300240489101273e104248dc04b2419242e02581ac9203129427348e580961a3603b80a28bc70ca41c444118012012c47290eb0bc643dc34690ad00ee04b490685f70bfa10444d045e38bc6002400886fb046a1cac4ee8a1b12760ce48568077025a4eb2472c00900f21a8a1fbc041019e0fda2f1c00900221b2436792b08b93013c0514091a202172404890952736178c00848b5814622ce00c811290031f8c15e4789a57a1ca22e4c5c922111a3600886fb07ba21fc445911322221fec2d4935d267d170e03b85c28bc7112c2ce93991312286c4d792aa8b93224404845c3830e006c05143f98ce63b12048d1010122442487b909500221bec1fc90eb046a170c856859f2635170e884800900221bec84a844b21ee0fe48758235084643f402783e310a2444c7758ee70bc6286c4d789dd0e564c14396936d0d9244443e1910d0d1a165c2e485c30bce157c907468d90020f8c00886fb00121a3411490572706443c389874710ba1eda346c00900ee004437d8185030e070c01690572706443c38987470d8d178e0048077002243dc11a81e10df60f7449d8989042e10941448597125a415c981886d14290fe6008844b212a1bec1ee800903d201e41fc91130e36178c856859f084a263c4fa891b26d6506a2f1d09507f2444c004807905dd108e02290bb2416212a1fcc011089616749cc8989143626bc2f3856721fa00240278009044701e405140918122425487b80090022440422090fd26a24444027843b044643ac11a9395241a42b2111c0090022440422090fd0876013c0d6c0790151024687b90950022440404890ad044643f43678045035a43ac0088235260e004411a81e1001201dc37d83dd13be277450e8a1b11ca24ec4c48219042e4eb4211830d0512049c94a801501fe415a19bc23501420bc695e872a835b024485681ad22010bbe0f48341248506b60049095044643f405685f7001201dc051801b003e06dc80c804500221b3c37d83dd1dd63b9c0c181870786071c0e1833720ae0bbc4c58991143a270c4bf89e507ee0fe439284ab097a157c2b787c3221a444437387890d821d2c3a492c3071218ac45a868d035a1952177c1e9288a505c1138717221d08a603b9060844700249a8848127bd024687b9095220200240948223222602448758079045102460088235012108a688083dd001207a438d822705420a8ca229057221e262c27f8a7f143a028c472803300924ccc80c422387ba4d4a083d1f3014503ce9b1872881230044a029395222621c4888400980223ed4004823f21ee0244033942f220102460088fb5001208dc87581e9047e43dc3908eeb1dce02449eb80870e3a487c85681b90b8e0c3488989a92212118c2d080f3212a041c02c8173892e495a083c2ef034a058c0ac855f024e4f82079c0091f6a004411f90f7046e43ac04880870372444c4d4910927ae42b42d0846303d21c7437c921f061a3b9c77585c728364f9448e90fd12da26dc50b93430bce213c888855f0ff21bb417888b3106d0246048801122021bec1ee8fb5089e041c2cb8425131a28444858989143623ec4c58a1d12fe002411b90eb047e43dc079808300fe178c2e9905701322404001828905464d8408240f380221c8424a8fb52202113c004823721d607a411f90f70372174c198854104461c5c954409180223ed4004823721d607a411f90f71d1a26cc84a801122021bec1ee8fb5089e041c2cb84251312286c47d898b143a25fc04885e3013200ec9a3937d21f9024600891010df60f747da844f020e165c212898f13ea246c4c68a111216002411b90eb03d203cc0018005012205c4186822904461c5c14482a1221e415c27f810481e73ed400880091366425488086fb07ba))) (q (ReplayFast.packedGroup 6 0xfec0ad528b8d9a1c92927c31116ee503410d52478d961f2c3925245931e49842f452438e2a48c2915c06f0671487e2ed8c0aa42319e49e6520fa4220fca8ffc64509c147d60a88138a3e71b343955045808241128f3c6d9274947969e19379084947762bf93c4a2331b8c20750b38b524462857d0af0b3a42ca889c311209944461638138a21f0b2c09c510d8c9244262c6862109c5441e03c8ee6a203167c2d09106a1fb269c4c0472f8e5e1a6c39650f783c20c4419c8235043224f435088e6a1d716248ed50bd80f6496a856c67703a1425625280c09dc33b84771862aa0fb0f048ff507b896a4992832c8870b2541869059054a0b74154367804513be48849d250578df64b4282ac6cf0e51413647093791259411625a90c69dd33ba447050198e161f6c39e88d324093bae186886a9dd3264c20882169dcf0a8c772c717044d3a5e38e84369d271c3c21b411780fa045a746c07126892fee37e932e945b01949914a23889e4cea50ec233274d286e44c90649427014474643f787b60fda19bc6fd066d2846380938293fb0194a1149f5873a4c224edc07d249d27660f4924680230f8c00849d780fe02a24eac075014527462259304939b01949dc49cb87c64d5a4e1c3dd267d02ae03980aa938304bc96d41cf83be073a4dec89920f9067e0c6819e837f063c0df48af913222ba0fcc1df03f107ce0ef81f283ef077c0fb41a1831a06821f9c3db07e50fd61ed83f486470d4419141c1831e07020dec18f037906ee0c781ba8437078410d421383c2084a212c3dd0849085e0f08216842b078410a48c1913623024ddc89923cd22ae44c88aa915b226445648c39136230a4bdc4571d25249e4bd8926922325ec488499b939a272a4b6c9cd133523be4b688ee920725b448144a19386128200ac9c3002926464e18990933327f44cc490d93fa24324b2ca2312c923ae51188ea932f288c4cb4967945a259a4dcc9f51425269e50889a6920b287448246af93b61aba4dbc9d90d5d26d64eb86ae93632754357460d938218324cac9bd0c19259e4dc860c92cb26ec30644a1932a12821b6c96706d923ae4b2836c802b23ac00a48ef91de00524c2c70900e6260e27992d092ff1c5498e496b80da505a4a2c077036d24b603993b4923311349f1430b87ca0c2a105c1e70415245645092e083eb1b5c0fa48e180e64b4a465c3e7209920c63348830916f08ec85e484d87c64152406c08520f51d461f18bfa8a83020c2a046ad810a3a5a2f5c711119504e60ca81388bab2284406425783d6095a113c1e9044d08960f4822489530f9c25441b3832206ca104c1e7041108160f38204840f079c103440d87c61032209c3e30825166e4518750886f0f9421b42d183da0b422aec3e90ab9080e0f3820283a3064c0e84599913a22da21cc39f23b9103e1f1840e88170f8c20542ef81060bba211c7192841108604193b2869701fca04431b810e48aa057c3e313a1024632791f48023134c2074009802244040488009015e01dc03690572792028a155c6fb07ba4da421042298aa217320b1c7c30f6d00460088944828b115c21140fd904e237a008c00902c6002423a910901fa43ac38e801108d643f421d83e5015e01dc84a85671d264a2c4bf40fd855602bc81f911300221bf40f080fd001211ac87e86cf07b611d4884843b07ca01dc7738eeb212a3a4c21189b5130a08d42cb89c321ee10e44a189e50d7e1c54392910f0f8a4434114821b00d6415c0a2905b065e0cac80c838884530f9400480af00ee03f423a910908d643f421d83db207e444c00886fd212a26d42cb84390e2a443c148822884331bf40f082f1043108a682b8009045202ba18bc2eb071103f607e9095055700240b1c8e5015d03f618680af0876002423a910908d643f407e8010828b004400480af01fb01dc2b38e9312fe28744d880a30bce006c49640af801202bc85680fd00d2415c03891010e3a042603c81e90542089a07ec0fd001202bc03c80910baa1c74a1340fd801202bc03c80fd221205140848090828b002407e9109015e01e485680712202042638e847524ad03f600890ad01fa01a482b80af001207a403c807122021c741138eeb1dce487c194832d05560e24186800f0372444c2d09257087611ac08490fd212a1b3c822804b0abe058a084c0110df2002421d846b136a43f207ec0af001207a403c8091243e0c340dc9113215a1684084843b08d6213487e40af801242b487586ad015e4254025806f012202ce03d80a2815f01bc0488009069611ac87e83db087626dc88480110dfa07847748ee50252159c7498045130a25f44bf89831386286c50e89f51286238448c89b1122a00549d88145015e415c05a80b3062e086c07e816c862f0e5c18b831b06da25ac4bd89c10bce17ac2cd85990c6a1832057c06f012200241a5846b21fa0f6c094804503c200444db910908763a4c4be8a1b11c200540578919130a270c4a1807b0dfa418410d816d051206d4087506180de0244004834b08d643f44db9109002210ec749898313ea24549d882d3142f0c341af4a15836a04424dfc7c50e4925a6306836d12d226fa4f3c06f03c2506c98c931e9097115c425434b801201bc048807b06960c7c889871924ad0d2e03789b722120426048834b001201ec00885950152425402790fd07b6) (q (ReplayFast.packedGroup 6 0x26344498889234a46bc2cf935f0bce45fc2af84d308f610324c6c069201610ec224844313194e260309388a72b01a48058281224208f4a0c91aaa7271fd415f428180d2402c9ca91670502451411b9392a72b01a4805823f272746ac9c8c27726c90a067bf8f7b050209dc103930f0d621acc17185c724d600841128257065a0e229c4c96b25734ae404c428185da0a029c1c31117fd4e0625a8c04a6fb12d469140f381e64b429bcc04505ae07da9bac06f06224f0a9b8c6ef0411499e023844103ee499c983536d858a0f041a3536b8c1e17429b4c6b124ad02a602680a8a6cb1b941035349808e1b749a282d7268f261c47881f6a68b159c9d2524f8d9e45fa140c281040543de2868b72935f134c8cd498da33645fc45ac6e30021122603a81ae890f1b749099217274911c638886e507eb3c0c11382091312081a053c6f1041101a69cf83f5228a441c8d68079116a4244238918b00da25ac27f898b131a488499589af206a02c4034919b023a0414144905f23564114989917e80d301a48d28487015901a61fa914500f2029c8bf8069214a26bc81a803d116a424488391ad08e2462c4b5898b2442159c42593a523561b24388848918cf1fd439e40a7809e11f405349af87ea451403c81b6934b1bc4103447187ea451403c9347134a11c405649a587ea451488391ad00d2429445a9091233613dc08e89af08d611d423b917f234a46ac4bd84b50f9226921fad24f234a4e7c03490a5116a424463391ab21ee01dc9b4917f008a159c056848908ee466c8c58985131648849d283f50d921b7425a9121206a0134942c277040d43de63391ab21ca43dc8c5807b281543de03490a5249e4694094939f0e124c8c2cf898f1d1a49840da928503b5319e92791a5273e01a485288b50dfa319c11a823122ce448482e804d235e15a487b918b0d1a439498ad3230b3e4a2e474898ea1ef01ec053846b08e24d12633c6fd249e46949cf88b5212201ac03490a5251644840268c6722ce05148bf86f1040e09dc81a80b1007a1a34872812921ed319e45a909100d242949cf928b22421bf4035905d235e1b3439589dd0f7e319c10b528b8dfa01ac02186d12516073c12c934913ba1efc98a8216a6934a6c394528b8dfa24c494687bf13be085c9ba8728a49f4e7c45a909100d24294056848108ea121c245917f2316466c8d58045130a262c910928d218e41142559035031205d612c8277224208c40e7406982ea462c03d8069234a11d42ca42f79b0245fa0bac04b044645140568069234a12048bf848b2356121c8cd88b5212201b437d843b09e64b444c59221208a40d44c9841100961a8c03b90e50672459c0ba8231224209dc179820282eb01b437d92d11326104410b8a1105120bda034c04b00d21a348724069809622d4111914500d2462c03d80a508d611dc2389345235501a60258223228a1c24056843b2646263c930859f02ea01a2633c28905220bde15e87e3235905d633c80ad087617a2034c04b044645143848c67015a10ec991899113ca264c208898f262e262c482859f116a42440ed81dd036a493c0cc81a30f8640d4034830d06be1cec17b91ab251646ba034c0b100d205d410d800505120a4415a91ad04b21f94068811d2335319e2ec8165082a174c2cf914522ce0d241888c66a49f17640b284150ba6012c11191450e12167c45a909100d23dfc7bd86a3015a008c21d9323131e264c98b8411249e459c15e81dd057e0a241e3824b074e068c10d81d105620a1c1c4830d0cee481c17982d0916b01d49b28075014622d48a280ad08764d2403a8019006601340259121214a1b7411891ab091611dc24491a52316466c2b393a512fa492c47084f102260aa48d648b580ea0a8445a535d80ea4d0a9abc07501494d2603a9357269245fc0278481014d4d269ab89d5015a10ec23a848b090e462c8d5919b0df64d22912d22512694d5e03a91a526ba42949ab91ab069645149b4917f008a159c4ea8019009a448436e80ad00ea10ec23b93a52676462a9b4c04f0906029a9abd1a500ea4d5c9b2c5c922fd4d5e9ae90a526a640d401e935708ae159c367897b13aa416c4c3804d0f8623c4890921326c3096415f535d80ea1a8a9abc6f50dfa04248a2533ba67625f29aac02902bd4d4e02489d4a6a3134c2a3534f85524f729a4c049206a41843e491ad055220029a2d19b22fe4d1484880a3009240d4272811d171312d45c45347836e40d248ec047274a07dc2af891ca68b08c48909343809a028a9a0c43b08ce11b48bf919b0f92415299fc6fd046e085a275c065046e50ea272c4e50c2613aa99ec7bf267624b401493cea6771c2403987bf2746085a213c6cf084e4112859c2ad0e2e4902772c2ad1dc942be857859f21654cce0188177021d41868309044a6630f0c1a3532f8df6277c4ee92212496431c28892d0a6530b4c0ae532380e24e22854c59f21514c7e4b289c6a63704b42585319891a4c4e0278222a61307740d18306a607213c4dc89e2a5f30b3448a52f1a4424992129c2530d8d4b862d0884ea5b7277c39252d386620612961d36725a14afe2c48412a5631bec3679364a2031ae43c250aba20242aa955d20b0e494aa62cf90a6a1fb12cc86349a5a1fa14ca298c8e1134a14c294fc3c507114a6e3e182bea48b4e642ce9244a52b) (ReplayFast.packedGroup 6 0x85c991828924c643925c4d1ad0e021fd4034900b000640d401a893f02da026c95d88fb09fe1efc848834b228a2e443ce821684f72e248bf80692016000c81a816d0a1609ea5c4c8b50dca000c81a816d235a01a48058b891d26466c0908b87222711a48c5905f8e022852749c7f508f61cf25c4c8b5000640d40b691ad00d2402c37a870f23162854953919a942b00d409084f1257522d637293bf111a46922f5c4a30b35121e387873c85730b141a3427b89ca04845c4410f80d2402c01a809d012e10ec221811b23164ed4848400380d2402c001803300724e44890400380061fd449f816d235a01a480585eb228a1c0c13d88fb013a10ec087918b0e1e0c2c39e90910dca0a4489088b5042d09ee8d68703090e459c00187f5127e05b43df9375042e439414482910572424413b827b00fa4b922f5c48722ce000c3fa893f02da46b4034900b0e220d2c8488a15013a23ec47f924b12be25ac8c5846f280217ac39e830d22421b841ac82d9235d2856388843b021e17ac39e918b22421b243709401235e0c3416c81f712bb25741ac493f80d2402c0328061228a0d2c8484487800605b444991a5142a24fc019805500a601448bf9121214a159c2438259272524fe0018893234a28540b6893f214a300c23d917f0ace30244448590942b01a480593cb138311649ca498da44a052249fc0031efe3dec3fa81a325260afc0ea89c1078e09b245ac069201600e44a19335013a10ec2e3c105234a11648bf80551169043e034900b131a110c02a917e820b1a542a24003a33605b48d680692016171c087914506964244030811f09ee24fc44691a5013e23f447d9221249624244b5918b010e417c1448105000622048d7935f22fe11a45c3493f80d2402c21d84550892117c8bf918b234a015437193c5010e2852087c16d235a01a480580650e06043c848811f09ee0a4410b893f12864cac99a81050006025a087d1ad0e0601a4805806522ce05b405b8e93274e444c8c5808108d245fc01d809d145a23ec14487bf021e4dd40e190e4a22746b43818069201601940b684f125a2444c4c990e50822070c03e82170512043a9d3d3a7038601f496e53b5810249fa9d3c20d22ce43941a493898622344a749c069201610ec22a844908be45fc8c591a500aa1b8c9e28081142b17c474945c7a3364e9c8d6806920163dfc7bd941904ee09ec8908039142a4514388834b0b8e42448c5811f27112856034900b23364e9ca0c8277224200e412c816d00ca0274034900b007223f494692130db628529d8c069201600cc01c82072241171e04385c6a74f01a4805845527964e56371917ea4731c0c032811f142f0a4404d8281a58a085a0b6d1ad00d2402c7bf8f7b0502005c01993952356285c0b6903500aa014c028917f2242429411782390dba45148b387110696171c848827b00c24e4c8cd811f013223f491093a5268a15bc8d28887235d285e00b801b003201a4805923922fe115450b87f5233548e6034900b0dc64ab49e591210472459a50bc43b00d2402c22184592316469438788930e7a459c3728239224105b69ca91ab0066005c034900b247245141178703046644848b3805b22fe05b491c914500d2402c0328893234a026447e922126be285644491ae82db01a4805822f2242015c852805b22fe1b94119916700ca00cc00b801b00323dfc7bd81210236466c84887f525260afc14482a5049607ec13a8389142e1aec168830d0656086c872894102524c5c50a816c942f01a480580650e7a121444491a5235e4d7c4be87bf142e086a9cbd411234948e6034900b0696417c848828900c202c408d92392316026447d890927694e560198017003201a48058237047a4514890805b00ae014c8bf90a5206a116c9cb918b00d2402c9ca90910542044a9cbc6cf00d2402c22d823d224208fc8b38237228a3dfc7bd93a70e3a42442e38061023609d41768099040a23f4377922108e34eec8d74281a35a01a48058f7f1ef60a0481a93972762448423891ab046e08fc227914522ce4ee48c54471a762448421d806920163dfc7bd86e52796459c119914508e217ac04393c8a7974efc9d653c98fea462c224919aa77f10ec034900b089a117c8c5919b0e1e319a9d8c069201610ec11e822f047246ac8a291672762462c043927ea76301a4805844d275b224c8d2539780d2402c01a8f7f1ef64e5c8c593ad2122018408d809911fa23ec4828909276246ac11b823f047a45148b391212773021c38e85c7276f09d41768202a76301a4805811b016201849d89121045e4514043905f05124ed608284f727674a048cd53b18e1e01a480580350dca081c12c80d509564ebc8bf84b5233611bc63353af88d2103a9d6c06920164e9c8d5834b228a08cc4479166a74f0204034900b046e4514150808ea72f01a48058f7f1ef6263c8cd939521224e5c8d58237047e08f48a29167224201fc150928f044e0ca419686b12747082410382ed273709ac1c4539780d2402c7bf8f7b0696451411782332242459c3728209040e09d413582e307120a949495395806a046c9c4498f8e02019c01a84f102424ae49684281a35a01a48058f7f1ef60a04890823d045e08e401c91ab228a459c1a584210e224244872939504f6171c043918b131a25ac4c5898f244249849c4811f2336))))) (q (q (q (ReplayFast.packedGroup 6 0xc8d5933f0512498a08bd22d11f6492c88990e50af6000c8d591ad01060cf43e4919b022e10cc848896b23150cf6916933513ca15ec8d6800323561bdc0b6872c822f444c872808302da46b47bf82a1251e0cf408b522d8af6135c81a816d00d2402c916800d801a027a916d11321ca15ec034900b09ae40d401a816d0136048408d919b11ea4242889c57b00d2402c26b9035006a05b4031809d0af646b400191ab0dee05b499a89e52226466c3e4872ca22723ec92587bf22264484034900b00c615ec8d6800323561bdc92791a52646462c9168432a6c3016c99c4433a6c245fc2328432a6c323f4910857b00d2402c26b9035006a000c8d586cf268a4d7c85291af268f015c17f9370886723fc93086f100b610cc9e2533985ea0822219c55f0af610cc2f3524fa66a2794889912126561f0c927532b8af646b400191ab0dee05b439490550d921b348bf91af08f24b762be92a780b64f12927c8fd24421a5400191ab0a8a4a9c23c924ea54f15ec034900b09ae40d401a85430a8a12ac23c926522fd4a6e01a86f702421f24949c08d0135444e00191ab0da201a480580630af6135c81a8035235a1bdc0b6938e8af7000c8d5929321ca444c89086d10af5444e034900b2526439403184d7206a10ec00191ab08c2466c227918b08c6469422d917f222600d40b68f7f1ef602bc26184cf0b6a025c92d88fb0f7e48b2949c003235601a480584612336113c8c58463101a46922bdc4d7206a10ec00191ab00d2402c230919b089e462c23191a508b645fc889803502da018c04b80692016000c8d5845b22fe118c8d2844f231611848cd843b09ae40d401a816d1efe3dec47e88fb251a1efc0fb922d252615ec2da84c324ae1ac435c840f25330064254457b899e15ec205884d0dda429416e91aea45b000c8d591ad00d2402c043808124594a4e034900b000646ac227918b0876496a916d14525fe42422dac5b50b6218aa889c06920163dfc7bd811b2122020434a925b253214fc2da85b1098618aa26bc003235605b4034900b09ae10ec230844f08c6116c8cd918b234a45fc02a84d3244a02bc20686c90d621bb4890855f0afe1ab48d78039214a439416e8129131b26340fb44d780d2402c26b8061212201948a2805f13270a849ee44d7800646ac26b91210da24a9c8d686f702da01a4805809d11fa4cd494689e5039e1ca412c929a89fb01440d193a10f1e157c16993472749135e953816d00d2402c26b909100c24a4c04e44d780a6079c95384fd23160f9400191ab02da01a480580b7010200c409392dd036a264c04e88fb0f7e02e426b859702f205bc872499380d2402c031806521ca45140bc922c89af0204034900b022648c4144871d1325131e02983e503ce020405b803102623dfc7bd911323364b7405b941d0396135c263529380a64cd44f29292a5ff0a4499f52a780d2402c01c803b224245fc37882772761444e034900b023e444c848522588ca004227ec0692016019c8d6800323561bdc0b684fd00660154029805122fe448485286cf244a4ce4394522582da01a48058067244a4cd4a1d5225800646ac3e1816d126e4d840e74993a67e451227ec0692016019c8d6816d09fa42444b589931322240c4f2922501394a4e8d6800323561bdc0b68277040e1b243955225a35a424427f816d00d2402c912919b023e2e2a912c003235605b4034900b007200ec01b912122fe429437884d30022104c23c8589234a27448d744fd80d2402c27e8039006e44848529113834609dc97f44fd816e01a48058067235a000c8d586f702da13f48bf92252336134c889941d234a4294a1d88fb24962e44991914521ca01fca07522580d2402c03391ad000646ac37b816d09e24e1c968511388f21a54269853e81e71bdc3e484f101e513f6034900b00ce05b49ff800323561b3c034900b00ce030c8d686f702da3de47be809d11f6492c968842509f213f42788998a0f71b8c23d80109d270164875401180aa00424ccd3a524ca18dc2a584c11332265217bc0692016117c22a82f723492e2645a917e942f1b8c9d749c18dca263e179820887ef0b641fb493f80d2025c805434b810a49fa13dc6dd24c9043e38180350236285a001c16d000640d4034900b021e466c1a5888d234a117c13d86e3235a263c8c587f58e1e1fcc39e43f78db607da13dd19b206a01a4805917f09ca11549be410f86961fd408781052349043e034900b021e27049df410f80d2402c0019035006a24fc0b691ad021e45fc3718e930dea1c3c388918b228a28449129090821f01a48058003206a00d449f816d27fe09ec89086dd06961fd4034900b000640d401a893f02da4d7c08791af11fa1b84946873d24261c3c1fb8b8923150d2e13d912120f6466c242834b234941ee21d80692016000c81a8035127e05b48d68121013623f491088b5222645fa45ac6dd20f50d2e21d827b224201a48058003206a00d449f816d235a11ec237917f23161b743808b89023642441a59145172224c44be83f7242509ee034900b000640d401a893f02da46b445a827b0dea1c3c388918b228a2844848893f00d2402c4469225234909ee372827b23361fd439e827b233622d4034900b000640d401a893f02da46b4242846f234a462c3808b89023642441a59145244b4e145c8c7bf2496) (ReplayFast.packedGroup 6 0x4514034900b2122040c8d586fd046e0cf499a89e524c5040e84880692016046c01a80b9021e45140308d81234a040c8c58709089a04ac23d919b2572260a095c0b90dc6000c38580c300b24f1420785850256139c0cdc7dd0e7904ae37180b900b2103c6c091a500d2402c081918b089a424408d8035021e451403084c323364ae44c241038dc602e46c080030e16016423493c50aee040c30d927f263a02142e8410381721b8c02c8469278a16149d780030e16030c7bf8f7b09ce4c043ee931d0cda1512068c053040d02e68528069201602e48b3810f228a08cc01b909100c20db434d86a109d6466c08f809711fa23ec94687bf042e4f0c144828b051e0c3c08182bb04b203440f9912082071f8c00140d180d2402c8528037021e451405c916704664244030811f012e23fc93088fb1212492c47e890503c23de47be825904ee40d405880d501a2239c25584b5095a12dc0cd812b027e45fc50c80af0c1a10ec27a89850206462c332865f08ce17948d244eb86da1a6c8528069201602e48b3810f228a00dc99584eb27da28b20f9c2d703e513ae995836d0d92000c21d84eb23561c2c39e44eb88761b24034900b0d9e1b44366846322fe44848d792dd23490db68528069201602e48b3810f228a08cc01b909100c213ac8cd932b0b8e46ac1b68097013a046c231845b206a46948bf869525250db608791450b8e46ac37e84eb233642949958069201602e48b38233006e424403080030f223de47be88fd11f64cd4482928d0f7e279445b933f06724f0c890828905160a3c872830f0576096413b90350162046c068819b06da27ec49f918b089e1f3c394493f80061c5404294270e55171e275919b214a4cac034900b0172459c0879145046600dc84885c711f61efc15e82892681171e034900b00c224fc04e811b0876171c81a5341821e4514034900b04664244030821704261c24188918b21ca11bc1a5532b8fca000a275d0a500d2402c05c9167021e4514119803721220184001811f012e4cd44f284eb0f861f7c8d586fd08c21ca2275c4eb235601a480590a5006e043c8a280b922ce08cc8488061023e025c47d87bf057a0a2410b821306224394995870908be4e5c8c5532b8172459c087914500d2402c11990a5006e4244030811f012e23ec3df88fd09d646ac15e828904260c4487280030e16492c9108985231650448d2934522fe4b2637193f089d701a480590a5006e043c8a280b922ce08cc8488061023e025c47d87bf27da4cfa05cd0a5111e46ac087914501724694034900b08c613ac01b88fd2442212c8bf924f111e46ac087914500d2402c05c91a508c613ac99a89e50dfa08dc39540b9911e46ac034900b006e043c8a2909100c2000c05c811b023e40d48cd86950fca0774949917f0a861b3c22d84ab01ca499415d897d05121efc99f52a7a4ca4dfc470529388f24d4205cc88f2356043c8a286fd00d2402c11b80372122018405c809b266a27940b7917f24c71cac927c6c90da21b348909361235d1ab637892a682df1b3c39540b980d2402c01b8061000610ec230844f2336462c38a86ad263a43942cb8129012e23ec05c816f036a1a540ed522d8fba466a8eed335013546b602b89c0923b1b7448e5113a34a462c2e990e50b3e302a402c80505a1260e034900b00c210ec234898323150fd6378805b07e9285611389891e0511c636486f10dde11c48bf4a0d994e143465e493980aa103247ac46723b9232e034809f20151cb6378805b082515ee05d88ca89af25c41e843298df6113c01c86d12525043e001871700d2402c7bf8f7b0546043c11382250042005c26b87df235608fc11e916722420cb419493b7071209ac3a7825689af000c1518717141a000c1518717044e005c112806920163dfc7bd84d7235608fc11e916722420cb419493a289af01a480580031efe3dec447916704724484103820904ea09ac1628389078a1ef2087c0030546043c218d4152355045e034900b0876110c9ca873c821f000c38b909100d2402c08781170876113c218918a822f01a48058061067a40d408b82b7a24205b601c809c822f01a4805827700a6081c378869f22fd043e00182a30e2e01a4805909100c23dfc7bd88fb2496043c8908227044a005c043918b089e1bec96884f323361f9482087bb078a1acc3a78207041209d4964410f91fa4a34034900b0072073c12c86d1266a279400182a30e2e089c043918b089e1bec39487c3056d000e001872d2121000e001911321ca043c8a2808300d2402c03080672122462c1508938821f01a480591ad02da01942bd84d7206a043c848800380d2402c8d6816d000646ac26b90350af6045c89086d12536466c88988f521c91cb600191ab022e4484368857b09ae40d48d686f702da01a48058433a71a0cf601a80612891045e034900b09ae40d401a857b245a23f49108003235610cc8bf86cf24ca12ac8d6833d0f92466c08b91a50d261f0c2a14433a35a000c8d5833d0f92466c08b91a5245a4cd44f2857b0dee05b4378805b08f24f142be91f3235d0cf608b91a5245a4cd44f2857b09ae40d48d6800323561bdc0b6806920164154394932b22fe1b24366919b00b646bc50a857d23164d049e24117a2264394034900b235a05b408b914500ca15ec26b9035021e424491688fb0f7e)) (q (ReplayFast.packedGroup 6 0xdc069809d11f6492c21285970f7e24b418680ff013e043e0e1818a820715bc8f340bd815646ac001809f017203b48a28057138203fc096870900d2402c03280d30172070c9f3923f0b2e0c348f240ab80d2402c06980ab017a429402b934705e646bc10486cd021d02f60558003017203b48a2870900d2402c03280d31efe3dec01b809d11fa23ec99a87bf13ca085c144810305c60bd417691af0d9a1ca43e187bd11920e243a780bd04d6095a081c069201600dc9108471013e02e445982088157000c05c80ed228a1c2404f8069201601940698f7f1ef6459c07f80ab214a00dc04e8a2d11fa23ec99a828924421efc92589e508e224b4212830d0b2e47cc8d7812b0052040c0e6818a8257214405c4103803202f417482088157027c06980b900d2402c9a3812d235e1b34511803b006a45fc81a80b72559027e05c807d0102462c034900b015646ac22780ff000603b48a2870921ca0194069809f233604ac17990a5006e027447d87bf042e04a449683b700d2402c22780d300ca0bcc8528037013a23ec92588e109de23f448982f5235e0b4c0a48563020504ae034900b017202048c580ab2356005c06982090d92043e378937b22fd040e034900b089e1c241ee806503c2034c05c80f100061e447bc8f7d05a60bcc17a90a5235e00dc04e88fd11f6244c47387bf2496052410b88e10ada0914276829512aa183204fc069201602e4040918b015646ac227800301da451438483dd00fa439403280d301e21e447bc8f7d0a16040c4a1892d021e027c47e88fb249623849918425234a169c2d28167025645fc23c8b868257488403281e100761b3c47393a524ca127c31b850724322652087c003017203b48a2808123161c24034900b00ca034c03e90e5015646ac22781031286085c144892d022a06d4087812b000a00ec746917f0b3e11e48d2412b8a1601a4805844f0e120f7403281e101a63de47be809d11fa23ec910924b11c24c8c21291a50b4e059c23c88e722fe127c3678999018e4992087c0b90102462c034900b01a602ac8d5844f1805040e069806920164cd44c8809d264600ec01a91a522fe40d43788479002103fe00180b901da451487280d322ce0d249c140ab800602e407691450102462c03e90e5002e034c372820905a603fc8b380ab0622256a07fc0b900fa020406988932225034e05c800301da034c8a240ed80fe3b92069c0b9000601a4805823723560aa4a0a40b980d2402c08791450172034c117810300ae4482069c0ed00d2402c848806101a645fc01d812b01364cd44f2828b01fe05bc8d540ff80d2402c848806101da034c8bf803b0256026c07f88fd2442084a145c0ff01da01a4805909100c2034c8bf803b0256026c47e9221021e451437e91ab042701a4805803b112622248d2935f235d03fe07680692016424403080d322fe00ec095809b11f61efc0879145000603fc18693c304261bf414540ff81da01a4805909100c2034c8bf803b0256026c47e92210172043c8a2828f01fe1a6c38486fd274a49948c591ab0abe02149d09035096a4eca07fc28f017204b407680692016424403080d322fe00ec095809b266a279447d87bf021e45140018217051203fc8c58085030e16ec8d282b7086103fe07680692016424403080d322fe00ec095809b11f61efc0879145042e0a2492588fd120a02e400189852576466c07f87e50576096434c81dd0a864f340cc84ab01ae40d215bc6fd21750a3e8b380ed00d2402c848806101a645fc01d812b013623ec3df810f228a000c87283110672084c145d1ab05125052095d09100d2402c08f919b0d3201a48059091023640d49e680b8820b1a540ee40ed80d2402c069917f08b646ac22c91a508aa466c00187dd08760412069c0b9021e4514034900b212201847bc8f7d00b2034c81a810301da46946c0857f235604ac890803905160a3c04d843b08c226bc426428f800601a4805811f23361a543f2929285171b4401c86fd00c223f447d928d0f7e073c0fb933f27860b0c1ca828b051e07ce4b1894904cd04ae08791450172016408180ed234a15fc069903500d2402c84886f10e5a23d49e284ab09a6462c21d919b09e6047c9088530820702e4087914500d2402c1178233046e44848b389c1235503b6069903501724244034900b01da46ac83d919b023e0bdc09540ed8206034c81a80b900d2402c848806108c604ac08f919b0346134c0768277056d04ae4658103821e4514034900b2122018447d93350f7e279409591ab0dfa118c08193c3249e07cc8b3412b91fe498447d924b01a640d405c8059021e451484880030e161b8c83d919b05ee26148c58469278a157c93b931c82074cd44f2810f228a01a480586fd08c61caa069c0b900b2043c8a2909100d2402c08191ab046e1bf409590eb235e1b3406991a508c610ca069c103235602e402c812b21d646bc366810f228a1bf4034900b046e424408d80b1006a0184001857f278a103435886b30de212ac89080d311fa24f404d821708c20a248cd87e50f75034e034900b006a241494680d303ee0664994412b821e4514034900b020646ac37e9091046e10ec19e88fb0f7e01849e1933513ca07cc095916683e7043c8a286fd00d2402c11b80b900b20c44872872b025a1b443669121235e0bfc94e412b821e) (q (ReplayFast.packedGroup 6 0x19d4431817f0ba125261e8893f92b225ca488c8a30e9a18aa484c17902fa00c2482c5510bde163247fc3e307ce1382474c497091e1c3c91848cb8c6a1a82464c51b0cb618d4350921b0d012146341884b824624444e747dd83663a4c27247738dda3a4c9e2874f81c206ca134c6210c361742132c26906c60992350c39b0196068234dc54509c91a4e8b88fed0886460a2b1c38f0ac518de7dd911b046e43c2306c3cf0bd346e446042258e3608922f2c5590271171e1df866b11850a56375820683630a540d8850685d304ec17445af8c7a22b22d3c8070ab91696404809e8b0b1bac102456d92a20a522b1c24304cd14c631e89bc89eb126c26044ef876a13b63cc825f8cce097a275c66f24f9131e10e92fc896f00544db44ad8ef61dcc363449f876a2302187c667061d12161cc88171155066e0cd85ae88e719a41df830e88e30d5c1e7446f8f36230a236c2c5060910ce30d84e688631ba49e243b7928e22aa1b6c3cf067b477c45643398c42139a197c6ed081d0c3e3cc88c285ef1bac10442ed8aa2173a174c80f06090abe24d8506851f1e6c12f428b8a4a286a12fc9f71185096e38c931c84af28cc28042458f4a230a109c8c31466141a0e6c845118106c64aa89a2833726ac51a418b92da289a0bac6ef040905be254862a82cf015c101415d8dca0812095c08524b504065b98b6702022d8208cc6e5009a081a08bc3f705b2257207fc6e10dc645f2069c04707ee485c9af40bd836218aa05cc54b12d1027e09782d0811b01fc859400d926e4cd4006809c80d31bf4032933f02564f0a001c0d3017203c4001879100d2402c7bc8f7d01da4514032808d224200e404f80bd010203fc04d88fd11f64a343df811727ba40d408c91ab0dfa1b440e7933f278607dc12f825b02570b0c1db812a8233000c05c80bd022e02049ee9035013e01a480580ed228a0194069808d224200e407f809b11fa4884055846f08d22e248cd411780060aa405c40ff800602e415480bd01fe466c99582bc81ff02e4040800300d2402c090934f206902f6034900b011a448401c80030172034c08b80bd1262484c12c80fe817b04648c58117017a000c05c80ed228a1c2404f806920160234890803900ca034c07887bf249624b410b88e1076e05748cd848508f246ac8bf932b0d26150c2559265130e488447889df24264744394415d813e462c00180b901da451492588e101a6057408c80bd0a3617fc606415da316045c00180b901da4514384809f00d2402c04691210072019406980f10f223de47be809b11fa23ec94687bf242607dc4968217072a0b0c1db8243025723ac4a98294823346948c580030172027c034900b011a448401c80ed228a01940699385000602e407691450e12027c034900b00ca034c5c84117811a448436891ab0db622048d740bd800602f48d587db017a46ac08b919b00061c2c05c80ed228a1c2404f806920160234890803900ca034c39e8d2d0d921b8c8bf81192576026c28792f111f9046628e8525254d045e00187dd2032151205ec0bd23364cac81e40bd813e02e404691210da2000c07691450e1201a4805803900ca034c05e87c306521ca409089df206a4a340ba80ff85520ad205ec003259e02e204fc0b9000601a4805843b0156462c227809f235502ae04089b2813f000c3858069201611249168116811b000c034900b013e023421d89b32316113c22491ab23361c2c372819a811b027c034900b000602e4076914500ca034c055918b0e2a26cc918808d214a4d1c8d780bd23561b3407f846708da17bc8bf919b00764ffc034900b007616ec87286fd000602e40328f7f1ef6411493290350956131c2bd8a1d0b6a459c0d882f302b903fe04690a5268e46bc034900b000602e4076914500ca02ac8c5809f136602f48d586cd0dfa015c06991a50e56277c91093c122fe1bc410482f3112902f60698069201611a4239917f234a00ec9ff935e811b027c055918b00061c5405c92310b2e26cc034900b01da451403280d3006e02f48bf808d235611cc8d2809d0ace23a447f408d80d2402c01b8003017203b48a2806501a61bf436780ff234a11b42f9919b013a4a1c04640ff806e50ec0b0884a817b027c055918b00061c5405c92310b2e26cc034900b01da451403280d308d2119423391ab23364694a1d88ff266a49844f2872f24ea17a2055c09f000602e4076914500d2402c7bf8f7b015646ac37280bd214a00dc07f8119025643940b782e305ea0bb48d78167040e062c081917f07c64b641c481cd065e06020c5c069201600dc03280d327fd059e034900b006e034c05c801900b6059c8bf416f81fe01a480580bd214a00dc05591ab0dca027c00180b901da451406982090032016c8bf8889235e059e99d8102825703fc034900b017a429401b80ab2356000c05c80ed228a1c2403280d3013a23ec92593232759046607f8069201602f48528037015646ac37280030e1602e407691450e12027c0f3806501a63dfc7bd801b04120b8c17a82ed235e046487281390aaa027447e88fb2442492c081932322fe469423f93c4823300bc01481350baa1b1c3a78389055e073408c40ff80d2402c05e90a5006e000c05c80ed228a1c2404f916701fe28b4144812b00522142095c003017203b48a2870900d2402c03280bd214a) (ReplayFast.packedGroup 6 0x47322bdc6510af6076a41ac3c9113e1bce0ee865584960e840c8865101ca478c14382e7036515ee3d987b50792227c0c9867723da4ee205ec7b30f6a0e841e4889f118a231c05e87850d6a1b9c0fe86e90dbe225418183070bee17f41bf82c5058e1574154857b0caa056c94c862a8af7150c0a981db03a21a340c38085092102f63c883a1276e02f44408739277218941bf85d525820c0a05ec24b0742075c8f193b905920b1c0fe882d050e20d43798307112a15ec02a85f70aba02f40ad53bb83ae4ee61d091e323f60b2436353b787262cb45a88b1f0a3a286a978c64907f64bc42c553b58ca206ca9d9c80f06114ec69bd8017009e48c424a48f791ee25da99fccc118aa234499f4253a3f6094c1c44cef9b7603e467753af87660ebc67753ad80a64d929d3d0f10d8e00ac08953a385920e229d0c3e307ca12329cbc0f7037d20d620088350de54e5695c8308a7270e248fd824f0d8d004e0098148a723020c4ec538f814612429c3d2e5270e020424a538d93ba492c4b5538780ea4b929c2c05508254e0e014818689b313642a1537f80ea42b299fd33f18f54dee24b848d00f648c299fd37b267d4df69a080e503b94dee3a98393069e0f544b88a21115a18e4454880f26f61e2c9a7d34f03b94dee15e83a103ae1d4c1c9834f07aa25c451088ad0c5a227c1e491e305ca09fc0d981dca6f30fec270537581f219a40df52dd8c924b7299fd33f057d4d863c8935f8cee0f2c93e535182ae06ca9a7d2cf19594cfe1c9834f07aa25c4510933f05794d0665e85af19314cfe44f83c92682326499f81dca68b1ed436353418b5e32f299fc24b0742064407291e326770b8c1435339819e4cde28884f4a663033c091532f849e17aa95fc5fd257d251e1d78946a65703e48e553298f6617aa4fac3930a6227d4514836925ff23e41e952fd87860e22942c05325094bc631084e0a5bb077496ac3a102ae03940d945af8eba16ba967c5fd02ae4afa350c6410d414b261fe86f2a57f0fec2c849bb9376190490186a0a5771b1c94d821f06894ae61be8286a5630b9c14352ad90224302953c287253b092c15e529b90ae218436347af858a4cc23d6c7ad0f5e1b1a3eec6510fb90a3e1de828ea52710f4997504b9136412a8bfc46322fd03ce22380f2a0171bf4805436d87260db24cac065132926662268998801b00fc00652678dba499a213c447084d41862299060a51711049584b89905e2e223b9c6ed0ee511be1de846e9cff193473f49bf8dee26fa943c6cd1379451636d914492bb00dc4ae42b7846a0ada194c23d065149de03292fe916b00fc45a5275808a4d12124c1e3049112861ef84a0a45b19ac91641cd877207328f2c39f23c9264e03f899284f7011c13d42058dde081207fc6df01fd121631c8484a4c71c3c9644103808a040a47ac05911e908ae1f2822a938701c44e151c1928e47028cdc2eb233545f6376917ca0f70f9483d49a580b6269274bc0871d2d082e02d820aa4c318c42908680a4a71a642a3524f82aa06ca5c4c2c502ae2e22917c8f905f548b61df88c085d30e7c32089211442067c1748438839b198c0e6521990ae21843b84773881619443b951af8cd6471c8e181bd062a230231fc63f235d485e38c85bf086d484632e867e9cff055c417858e9cfb39fc73e862aa3d30d541ea51e78cfe412682488c08337066c46051e58c820682823c59d208d476602c93010861474633c81daa35f03340d051ab90b24fd2856c3cb21594696026829489b7132426d862a86cf021c23385b91d2d0c9e01d86cf14450c961938367064906ee33492530375466e0978804a317019499f517f8d9e4aac9e0491da4424a3448e517d80b24afa4dfc6cb137d268603b89a0a2cf1c543db514585ba07da079c07301e53d0e41d90c09e7f005c92b4f3187f6125a3c4c789042d0bc617882169e533cc47a18f3f08a23ca2798d1451e6211147965145887e10f47a85121868e0c6a774c0731dd128460398a10a227011c36e9212a1e3009c96a50eba1d64cdc49b4ee98e123ba2875c6dd26f143965b4814316bd42ee2328f1ca16748bc4564f1d89a202ba784c05321653bee02b82949ddf016c14a4ed9940e206a723c7d91df5390e7778e5f1c8608d47234e3f9db238fc72f48ed91da509277dc71705464f4a777d0bb1df53b6676c8f09045e3bba76cc237047a3b6277dcf1d046e3bea71fce43046238fa85dc23f04663c223f4c7e90e223b92859c6eb050a081a243c7e90dbe121a14ac279052942963779338931b1b6c16e898ca1234764909507b832a065c0f480870061417e117809aa07b4ce410482f30b1d40d633581bea0171b2c11b87289eff19041cf88ac811f021c0474f7d88c21b4411e929a9ef706440c981d49ef3112482f4ee58dbe1cf2746c85b0b9926ae374804f08fa26aa5c8c2d71895075e0c8819303ad2e261ae8304943b287422684431e61287679484591e8527de38587b68653019c19447d78fae1c4c8f449c187c60f9424949bd8df21caa4d7c6e908f226ae268840e9333019c04ec23901392656119809c930706540cb940692e70a446c3496d86263422006c00d03e925a6090809892bb018c04b495b80c6506a3bcc59d25164e621fac71d010e0fd2102c2f504091dc63b887790d8d255637486e70b150db6319836c92a7)))) (q (q (ReplayFast.packedGroup 6 0x22ba9f0c82f0c9a4f82068d3e701a20c029f3c3010dde0c129f2c085030d4bf616292fca7c70c0c1c481ef0482098a9f0c15727750996067876504c9248e4918266a7bb0ed41e953bb8be2473a99bc85d068d4bb68ef84389f830b1499b4fb1896609ea7ccc67502fe07426f0cfc11f6208ec7e34ddf8c4618542c64dd182423e626e5c27f036536fe33b91ec9b7b1c2c9dd4dbb81f6048a276c7fb097d084e333821283af27ac4f040bd817a07749ee82b303ae22744c483a10ca620a446680910b321d4c27692ed07aa25bc8e18dcb1b7e36f41da830f1b75372e05e81dd27ba0acc44e81d713120e8446688290122194c2cc875309da4bb405e889d07420acc4c48829012216643a984ed075e0f544b791c3198232941878cbc89db36c46f08ddf1b960ee429284ed1ba14f7e11082b0a7bb02f49edc8d705794f6635e86c30f6d4f461cf863ea79f0e7c8f040bd817a31ea9e5c55710aa208426a53c990f24d7a9e0c4411fc14dfe03b937ea77f0fb48b7492581862492700c39f0c8238029ddc70d24f94ee64f5876aa5ab193496a53b79f2a3e6411d8f9c8ccb0e2431380c0837b157431541698cca0efc0e6816903794ed61738388a76707ec183461b8c360742492c92523c94ec61d081fb02a60c029d7c2c510ba0d124acc077030d0c964ac8324a72f006c0c3534180f23c0a27ec04709f902f605e8cbe99c70f2467152158ad222aa6c5d2ff145102f61c980bd1b1632f432ad1bd194902f690a834f05a602f49cb83931b1607741ea897112ea288432a5215a72e07740c89215145223e49a083d4a42b4e5c0ee8191242a4d069768a9113124b2444f8b56a42b07746c582d3017a4e5c1c983d512ea19564fd8cbd181a33049a08c8b113e0f2432a87230a5648529cbcd8b05794df6993868ca6a30f1c8f14d8b8566362c65f534f90c64cde0bf83469b17362c61f8393076a0f4c4b791c3266d4ca632693509b17303416980bd265223446c5532987620e4c1e98975121a4ca299fc63d097222b299bc14b19494ca6645809526523292947c22506364a3c04185d2a65303ec28b8124a5930b1467e898911424b22984c13b27654bb6634835518194b2e965881a811b19dc1e5808c8edf0e4c455476d90d249f234ec76f0d3a1db2964c2c513120f0445192baa5730e8495c83009d8b1ed47624ce38f6a1ecc9dc45638ac60e3c4a58ce2a583270431f4383879219dc8f686c70a9e1ed4158408d870602349af424586f20a1a0a5c6670489051e1d99374800b052c0028146837b24bc0de52998d5a4876308862109d138a63f988949c3b07b43794e01915a480c8f244338c1e10ca6b2c8a3049e0e2267ec3a103fa20b41814cf98cd64e5a47bc8f7024933be07293b499c725c41e94b4f83fa20b41834b4d889e45525a5c0c325210eee1dd81be929b065416391e2906b19041cf894d033d153e086854e831714c40c588348e9f054c3a74aff928a074256ec07f022525369018438924725344914ac18fda0a1a556c277060d1dee1d0877b03fa0a1a50ad21d0ed527660a68153006127068f783d291db47241e948c787f61392457c3a325d9214e8e481be817b02f44688cc0906b18f43b293388e7f15bc82d461f82ae07721c1d2e713b201fc85640bd817a0af2046c08d13b2020c0e842278e2e020c113425386fa0dcc1c182528af70df41b983028a9f042c01844d58592175225fc8ed020502f66608c55267e02f225bc303060a015c10341d9803e028a0ddcb4d16a21b1a05ec0bd057d031e3af8d64817b02f406383a1037612dc3c087770ea60e4c44f81d910b23b1430f8989275e0f4c4b88a21115a22a431c880f269d12de3c0877707f20f2444f81930cee4d7c8fd887510b221dc8d583e323da13549bd41bb8af60e4c0dd824b2652227c1e4865503b21cd442c8ec50c1e186c30f8989275e0f4c4b88a21096e22549be84e908f2139a25bc80f105e22ac21c863919c5076625f83c9113e0764762886d096d12fe56088350cd22cb225bc3a10792227c9dc91ab06fe079c18141d98c3e195c41a93b88377092c99483a10792227c0c9935f131247ec43a885910a621dc8d590f116a22bfc4e08b2d075e022c28e83d3142a25d4158890d01e20492063c0bd15ba031c35886e90dbe076c1fc935f10ee150c9bd40c7817a2b743c2873f0d721d2425b81d907f21d4c44f81911312031c32b8ec510da21d443b81bb1559031e9d78393018e0f4c4b88a21118e16bc8e580f91c0112de1fc889f032619dc9af886d10ea21dc2a1937b155a4c0413c830683770e840ab864d03660a1418340c791322d3c5a58e1d1c2236f467e8e29093603e431e851102d2063c0df81bb1256106c20e89971442259499b84bf115e153c2a68041018e1b6425b4add84960e8456e81fd050e20b498443f990b60fe256ec0bd03ba227c1e4824b07420e4c0c8898923f62b7467c8ec526be195c33993af07a625bc4b891c71442231c0df81bd19de03e40b48e1899f321d442c887710b633e48d54add87262d4457f8b1f15ba16bc8ef91e899f3166c3108e7f155b150c9bd93b10825231e67e85af19f120d61c98b2d26562b02379c2c7006115ee0fe8739105a4b2205ec0bd0792227c2bd87810de515ee3d987b50f220f2444f88350ea615ec9dd8393165a2d44556851d0c82) (q (ReplayFast.packedGroup 6 0x511e0ca9446a98b218c2e654c3876a0ec41d78d76a9833f6c2298ff6a97f3a4c18054bd873a22aaa5dc5df0bc22cd2a1ed43d0341524e3719492a97315f418243bb81ee0eeaa5bc021002e039aa5ac71d0d8d43ee26f90faa90b52145b75487a90e2dbaa59c2ef0b9952c611e822f226d52be318862f1a69351e6a38d270bb634a26a3c5e10bbe351a9cad395081952b6a46948ea9570e44838548f9fb6523c7fb54a9874a1662a53d4651469529632e849ea9470ddc1b78302a94319741da9070a93f1a0ca4ed06907a9526e3298598a93317f424a5497876a412a163c01b058e0544a06532987464ca28fac55523e9525622d916ea5fb064c97e549380aa4f12a46d48d22ee110c8c45491a91a3f6ca47c4411fc55236227845b22d53726318862f1b912cee319862f1675522e1c993dca9131bac3c654878bc22dd2028c05125d152162ef8b76a7070e8c4ec8e1d2705520e22c80d2a903148c2948c82a8ff1b8c9e2547d8c6618bc6ed547b98ee176c63c5479876a362aa3bccb10bb632e266dc6350c6218bc66d539580b64e528f3c65d23cd51ce1639472a8eb2214184547387020b240de547187463874182830303ce2762a37c65109c147d616391f4a8db0ecc1e95393934a164a9c2c6330c622efa9abc3a127254a7e8c0918d089e3faa894c6e9081543ee3749384a1df01ec05448538766214a7e2c04d26ad3ece44f82c5253d37867e290e71f6608c411e8de0a1cf3f1411f82351bc13ece7d9823721cd3f167e290ef045a08e46f050efa25208bc7e94fc5a1f643bc1198fb89f6f51b47db8231047a3f127dbcfb7046e43b2a36d1151fee08bc89d53958742015402c9394a8d70df41b98308a8d319e40ee546787460644379d1fb0de60e22a32c99b0d01518e8ef83d49b170e4c6c5876ea8c3288429849298d0224a40df54278c6618c43178e0aa70706cc0188611027123de47b83d4a40300849c1481f903e509a688c1931a2207422c2c9a50b0a4c3c27251cba40216ba875c3932395345e01d90ea9a2350bc1c4435386a6345c68883511a4150be19d946086470ebc191410780ea041a7ccc0191f314ede00c8017022141be9db823f285d414e829906f047a4edaa30c1331013202416848eb8cce03ec475545f8c96162aa2ec6e7106d47568ea81cca4df0e4c1a8848523be49ba677c3a719dd516e1c691bca49f19341d380df249d51061188fec99f30ef467c5251a4a25102a2cc67526b1082e0ba8585261e082c0b38b50a8af1a8c025802302bd38562428e14a8ab0e341c78d54a6ab070c15852a1872622b2715c8550aae1732709c85510be12b2708c55902720e043154d698e324a82475c7a528810b5600c935484c7252c47582d504c524fe4018836818f031c7098d6b0ec238aa063c93f0eba031a49fce111ad10c8616183af25da24fc190545387520e22191c3510645512e32484e92896139aa28c6eb0f09513e0148023022550e642d9438a89b217493e544b87f615128f0c39f23c10b8616182e0a8230ed4a08455b8ab61752a24c877110617524bcc9791185511e45082cf0711386633186671c313cc62fe8f30a5830e4496053d1a7a2480c24254458cea50e2a21c3d323de4f424bcc39f12f1075e0eb876a92f328bc51b814112f1510624d85110a0d50e62f89358852f0a5c4b754378a3a1402487c90f07a928b6226870914591db61e2876ca86b1c3c3634f99802e044a712c0f11b2b0f0c7cc48ef890a38920a0c39f1b2904f609e814111dd50ce3728208a8630b3440f8914852f471c5ac4293852e0da414948c78a6e231aa17c23920b1252691a862121250c8e4a48322905720ac40f8200a7a30e5c31d8143033d4bb61d783d0a3c34f4490185ae9b630ee418740a780b6029a6cac9211442478416d84389b1b4bb41e6435386a636341ab8db086a70d4c1aa8d94a85b006c01180a2a84f20ac363542587d20f8c2c55423a0363f4408d906ca72f0ed41875345871e098a100c7b3268903ae8d7939701d502f605e8201057d508638b87b684430884878420191ae0802a0ec01702b5505e840902702363faa9fac30500ae0c0a9b7c3b904bd03460d180d0a35f008400b80ea90670e94419864b0b3140d61df91ae835b01240d64b59877e40d25a8c64909d218842c94b2d96b22d443cc8b2c8bcb50340268300896f18640e84201a6de17940ed8a8d15224fd4162835d282a064c1e080bd06b60774a0484b704020c140a681a3282d38463b28e108bcb32fc9fa81db017a0afc46881dd184e31a463d8cc1073a4f744b789f5238607342f28c98a83710a424a45e58e9e2a445468cb50bca070c48488a984a2036c84a425d84ba22a29f6c393237917961e3867503a20434085874f27da00c40a685e4a83317bc2a8923587f648d2a0bc0310a9e0944332541582f6131a9f6c2c7070207b4255874f27da153a100c15304020c1aa08d1d51185503e1d1932902ae0342a06c30127ce081aa05c6eb0f0d5026162882d10424aea1adc8a306b5097e3cc851d04bd501e2a885ef0c920fec2c554058d721e1a9ffc17b02ee00c29d1c8a1274501460288053060d4ff638b8f02a54b1924952537fa6fe02923a7c65107461d3a9fbc6a3036e06ca9fac0bd05694fce2ac862aa7e30e3c1e9534f87864d3a9f6c19123da194458f53e9905e) (ReplayFast.packedGroup 6 0x3d949a6880d1da5075ea988f0f0e821f140eb95248d533cbc79988831e761aac77f9401010e3a5c18689b30b2e16e479c8f3d0dee1aa43fd93028d571bf403287e11e721aa44ee87bf27860c3440695291d960c7c79e46a9aa4a4d2c79b44118152105421d84111e66220ca814411814e1ab44179536853302a4aa1843b1cc2393405386ad05321b344178e66853302a4726950b0e2a399421d86ad0abe02bc25580a705a6269412c95431cc2283c35486ab0532395422e87c91cba15f4733881b140a27ac3b584108533283c35580a91c9a542c38a8e6503ce1bc49568e4508761ab42af86f5014e0b4caa18e61053227b44f4952b140e277c39382351036392417a8e66941f079c0548e4d0de24ab472281e12a161c54732861d07ca18544518627070e35a473486f5014e0b4c21d805b2a8639845078e5521760a6473189ed13d61d044af89b10ff6399c8528e49046a0c4c1ac4a0f83c210ec356855f2a161bd405382d308ba39742be8e670ff6206c50091d30e8210467778e628533542c38a8e65015e12ac4d282592a86398485d8e632a56507a054c3e511460e1431388a1070e18741bd8615113e0e040f383db05321b3c22d8411255a35a436386f50e2a02a402f8085010201ec2178e3d069a0ac471c8e451cd2399418f829103c235d46b98d7704361e7c41d942881530a6422d81e708224ab421d845708a602a472281e11142228c1f286c70e2a399430e86150c4e0e1c6b48e691caa397437a86cf07b60dec1c0880d24b638f41a68597063e54ac35782351c92222c73387fb109e283c86087412a8b4d2c73146af8fee3462208c29908a6115c22d843b082243bc72a44118dde1bac35886cf07b60dec1c0830b26d2017c042808700f638f47228e5d1cc6399c71c86fd0fc239943a08291082239a443f83432a5110460f087fb063e1abc208821a8533550c14c8e61087643baaa1c1e70dca50d214cc45908aa10ec7ab82991ec51f86451889f0e2a1f82a94c8a1113e1c64a94469f80c61a7a39fcf1f1e2a3c9475787cb0e7d320e3fd94f0983b323c6418765183952d601d90fca55b228c45083e529691d9e4f492ad0ecd1f863f087b6aa8316f4a9e54b98d5a15fca5c553fa9f64f5690593d4aa7b228444f871b068221aaa9dc441020554e672a845d1cb94f56367845b27a954de36586cd1eee3d7485d8f4caa6b482ca7a540b8fb2502a087ca111d3e01f4096810eaa5b1a647a95435914622841f29434a7b3014c13b92e8a6971fbca05533d8d9e1b2c6c28f36927701f449d4bfb9e1a000c7b2806508c62fea912d34b25ad2736a8583eb0f86502c4ca8f011e92019436587c51e961c4c7a783370876118c356952d0afe15f475989cd1e992656a8586f107c6228c31383870c3a18540f38d690e2a26547c187c500052656a85871507d626547ba8f0f0d96019419b843b08c61ab4a9695190afa3af44e68f80932b1bc41f587c50f9254c47ac92d7244a11944a18e830d5a4cd401a89951eca54642be8ebb139a3dda4cac4631329410601a8121013536163f6940a842f113c032889f13ba1efc9258217084a0a242cb90411e46284499e8e909b0736143cc8d8293a3227c9ec49af8dfa1b344e880f30e523c6c78c87c5135e3c82a99c4bd24c954c67828eff1e0242ec786552f8fc63c3aa05c8a3113a502aa96cf451e663d9c38a950aaa57228c44e87c30f8a398ca05c27928151a7e22d869eaa5316e44355527889e116c79555258d961f1439355239ec6113c72e552186260c7c764551faa3e39747a284431e65547ea8f8e4d089a3caaa8fc43f08b23942a8dd51b1e66114c7a9551d9e36112c78b551b88ae117479755198de223d2a8bc5bb02555456a8a844708a63caaa8acf4108823cbaa89d5130882112c79955139e8a115c795550d9146227ca8655118bee1732a87cf0500e63d02a86c7150f81542e45188a103ce0f8c37886c6aa131b4c2b284b307e5541e7b289ab1ea554167a38f3508863982a81c6cf0d9a3ceaa80c6ad0a6a1cb2a7fc6ed239d53f6290875d216553ee3678441260d53e62b286d9103553de173809ea9eb1bf439554f3887a12cc36a92d100024992a78c2db097d1e2637e8788a9df1e6c82554ed8766197c83854eb873a1d7c8594ce3913e338a8f1c3a123c635943dd493392660fda2e2c5c504b553a625184e6a0bf00e482f54e784ee26929d6c27727594b3638492cca9cb011c0fc54e39072537aa70ca2f14423dfa8d9c355180527064e091b2a9bf0ed433185e98bd2522aa53c65d294e127aa6ec6430b15536e1168fc2a41f1884309858a977b483c5dc851f1779483e29485231bd1179e90785e6a9b319242c554d78a4e14b45da54d59d2e218ca00541d804650728e0c38d0ebe470299dc6470365473e32185ed239d442e1d0837d267525564aa87851146442a14bc29707a9534e1a78894a9a30e4c3af833d27e152a641494a8a99f14643cc91b5299b1f3c4fd89c8a75f1c3c98e506f8e6a12320e0c3bf0381414e8379052a59f0d749d75145905e4b3a4ccc0391331386632e8e1882970ef40a54b8987462e222adc04322890b3e167855aa99700e40044069846e01a249dc07312754cf603e933ca66701f499950b38c6642caa64c3a313b2387418454c798e2178463b4d71877235c2a1ec3912879))) (q (ReplayFast.packedGroup 6 0x27341f8888300e61bec29284b520c234d43e4856f1f02502c7bb452580e63b644e683f111061bec00993050ade34d482d852517190fc676c89cd0026477400987090a1a0fc2384c5fd0bf634aa1f8c5fd1a490fbe13c878c80e73b644e680130c2a188c039934707de162c69983f1096a47721f8cd3300e64d1c311861507de162c2af8ed9139a105400983f126061c242598d2307e6124491089df26960624740534b8df61f2c82a4709a68e4c141f8855f26e61c24731953f1ed91c260098f091c6e1c2474053059eee3c2474353038d9e1b647b843f180ae0fc400984b323b934ce03993471db2188c30a83ef0b1627340098efb1eb24c0c73d81891a654c0e25e91dd8bfa348a384d3d526090fbe03980571db2273420a801307de1c248ee8e7b2606124469184bd052a3d62981d3471eba004c45188a103ce1b9496b8f59097a4a2c83752d78dca4b0e451889d25271f9c3c2528b95a604128eeced91e1234cc7ac506f9a4e15944468f529a673b644e684150026227494282770dca12446978d230eca3402384c3ef1db227343848e7b031309dc0c4470987de3b644e680731df63d649a38f5d0db2004c25e8a231a46488438489df091653ec7ab4a23808254ca1f7c0731a6612cc25a8a2307dd3af63728e6ba50a3a0a511c05707e31b9494282951d050fbe25a84b3002639ac69383ef07e202b45118e811c6e019ca7d89e525264772511cf091eda288c7314e6b80ae3b6420a84911cd650b40ad4e6b896a015c051805f00ea068c7408e6b09e64a2a754c1b71d0534ce76c89cd180934362788d328e133b644e68ad30026348c20a88a31142079c24686e5020901ce76c89cd082a004c75a8adb1a461c240398d3511223adc247856520ba3afa384ced91d6a273430a86230b26377c37788870e123ae256dc4b3096a3aec7848e6c8e13228c44e86fb250a39b483087c30f961e1475d40739db2273475a870900e63adc4418ed91d6a105400988a311420dd444e838103ce3afc18290bb0412007c02680530d8e38ec2488e6d1ef21c2c75e470986ea185444e83810c461bac37793e71d763afc2c984b31a6a34f440b8d0c80e73abc76c841500260dd444e838103ce17646ef80730dde1b949f38ebf091a42ea039c5d9082a228c450861d0c4601cc2e68ec10b3a2b6c69482b7a0de1b1a039c2b70b3e01cc754870905de3ab215bc5d91bbe105445188a10c3a188c96185cf05de3ab496b92cd1d7226444f282b6a5af228c450870d0d8e2b6443785651d7d4b0e56d8d290d8e1c3424640738bb2228444f85970b3e3aa41778ead00e64b0c968904d13220c344f2886b056e1c3475c52c39d6a228c450889f09e23af438986c70f6e2b3c95bc73b274149ee17a8ddf106d28262ce8a090ef146b63f28d74a1df1c6c1198f0aa17734bc69388171a15419641e90c09db31fdc44e889f1dab1a6446f4d81868a08cc913433780e60cda68ccf0b10720dec1c08f1f068a08cc1898d189aef3a8479b806d0d9e4b0a6bac8a3113e50824c7c057131d2806790823f1cc527b611992d68e471c8c3ce87a51bf11c8e6f9879b1bdd041639a86c6802704149cf801308761c8c356888d2a3d2736313861509c63c242704723a73e004c391951f111a0412391c723020a015ca198381235a4d1c457939f0026360493d8917922e39447a0845f1e89245e48b8e55088a397248bc449089a3d4a391c105273e004c30a86230e46029c832951e8e470dd430a83810c4620bc2c7889306090416391939f002610eca828e611e8e269405380af0d5a113422492d52a4604147ab472380264e7c406843b015e1aac39189171ca2112c34a8e5c922f113c23186951e892036a938e5108823932391c013273e10ec4068e5108821c8c726480d802610ec22d844f1e561c8e4d280a725ba1ab2355d2b71caa113c7a046a98afa02ba208cf471e6a10f47ab429988ba11147a341d79e8a3d8c2239506815302a40eb8f45087a3d4a0ebc451087e3d02054cf2b1e5e111479940138876004c8778298802702a4aa183e50876228c31383870c3a18540f381d71e6a1bc405380af255a35a47858f731dde15f47b680130da610447b8457d8c4e185477794e709cd004e0eb954301523cd430e83e503ce18544518627070e1bc46b48f73255a3c2c21d86ad015e029c00984110afa3dc2208c2d305ea10422bec2d30c46203c21a82f3082327f478f401383ae550c0548f350de210ec0088e81006a542c38a8f6f21763db43a081e7255a3c2c0f0861d07ca18544518627070e35a47b986ad0abe1bd405382d32a3215f475c8f710ff6206c5008a0b23a6245c00941d7815210ec23084630822075c391823f046e1aa49ad8efe8d530f9420a88a30c4e0e1c30e861503ce016c4d286f1014e542c05786ad04b24ab46b482d30e2a12ac2af95311dfa3c4c78790a5283e3c444f687fb1db1075e1f284151146189c1c3861d0c2a079c35489a50de2029ca8580af0d5a09649568d6905a61bd438a84ab0abe075c3558f5b1ece3e0c2be8f810ff6206c50087bf269a203476a46abaa161bd40f386f1255a105435587272a4a3bbc4e68f6511223c82355c0af0956269412c89df13ba27a43df86ab1ae71d043e2876a8d571aac507ceef1eb11aae30e83e503ce18544518627070e1bc46b490bb0006) (q (ReplayFast.packedGroup 6 0x240c1558e6500ce25a2155c6e5250a3a14313861d0c2a188c08c825926ba3a8c08e80b101a9066e03980711db227340848f750966105400987210f96380c6f484f309224d7475240719db201cc4e684f1055601c415b81091eda1f247018ed9139a01cc20a82ab09e201c400982b702123db43e48def092212d40c48e828213228c44e945080e33b644e680ed0f863b644e6807305561c0400981090d624a140388f6d1d061b3c955904480e313c40398ed9139a1054009889f0daa12cc7038de5162e123424885d9009a01c4103898b04b227a4a0f41098f8613c438080731db2273420a83dd0026228c450889d113e079c08486d509661d047038de5162e381458c848d09221b1c2ec86ef07de01c44c589e924421dac1f982590ece3a1c8d7934280e31d0436a84f10e020f74a7992d124aa25f4038866313de474c3d5883b0a9a0ef40cd43ef8e8212cc36a84f10e020f74511897d1302492c4f791d3134e49543d5883b0a5e0ef431991e6821313c40398ed9139a10540098f6d07de3a0c25a90451bca25f4248924b06b2238475081091e190fbe76c89cd0026014c13b87c309e21c049748d76855713c445188a103ce1b9415586c7163212cc25a87f3114622743c28e6a85571b942788013114622741558785056e4a1474184b50e6a379215bc4b30f8e380a155c6e50026228c45081e70f8606e425984b50fce39aa039ced9139a228c44e80731e6a1b9415592931e6d0aae0398f351db23cbc451889f05561f0c3e389f71e710aae76c8f2f056e3ce427882aa856f01cc79a86e51db23cbc4e688a31142079c38586c7056e39d425c87df16410ade03993ad1e690aae0398f350dca3b6479789cd0026228c45081e7056e06e67018de516321ccc36340739db23cbc4e680130df601cc74a83591322279407692471e6d041625c811d0a6503b6451889d055501ce03986fb0e42011476c84150026227c9ae8e4d0922019c11b90571dfe264407682a113ca3ce46bf8df30f364cf439240739db23cbc02284f109e63ce474a80ed1dfe08dc9ae8e4c808b3b644e68013008a3cbc0dc8eb1268e01cc79a86fb2a06041473a8f091e6e1f2c39489dd24960d649718e9486b301b42799056820b01140398f3503723ac402b8ed91e5e273414a8f3709721f2c69d87e31a1a3ce2039c0451db2273400988a3113a079c372807307e23cdc082878483733b6402289cd114622740dc8f3705571bac1f741b99db2011479789cd002622740dc8d2f1a461d9425c8d0104ee39d20dcc04500e63cd436586fb00263b6479787cb0e5227743df84151142227c2468491084e1ac437782ab1e7a06e477f892d0bee3baa0dccf3b1e6a1b2c3e5872913c6257c09d81b926821cfc18682db06b10aae02286ef1e761ac40398f350d961bec0098ed91e5e1f2c39489dd249604ec4e68375113a227c1c089c309160aac7658eff01da150474a93e70e7e13cc16d8d0e884f01cc76c84150922011479a86cb0df6004c79787cb0e5227744e6889d113e109c79e82ab0916441c77f448ba4961efc1ee81e1125a4b3441f884523a635443ab8d3e85571b2c37d8f2f0f961ca44ee89ef13be0f7479c84f10e821e9c1558ad51e85109e02280731e6a1b2c76c8f2f114622840f384270d8e1c6c3898eff01e63ce2213ced9008a3cbc4e682b715a501ce0228ed90026079c372807307e33cbc45188a1159e1b1c3858f3909e23492039c6e51db2011479788a31142079c08280730f8e3ce438589d10d8d0ade25c92851ce9041679788a311421ccc36387db1e7213c456b40738e762b7c08240459db2273400988a31142079c15b83f10dca0114259928b1a4501161f886e5056e1b54039804502763b644e6801303ce109c292855f1bbe4e944be89872496240ca018e55009a122c906887b1d9a270c7af45259142227441b888710de0b4c7a98f5f0ace2822213c13b1146228430a889d0c46164c7ae906f0ade4a2c6a58ad90eba1b1c3998d4887e30adc039804502763b644e680130c2a227431183f10dde164c21386fb0a4a3d742b78d4b1a6a1d7482d4525a1fa482c9a544279eae3dc4259856f1a690fc615b86d500e6011476c89cd07ba004c45188a1113a227c0f383f1084e3d5c2598d3d15a62b4469f92651a761d54363897d0f8e1bd43df8f6f23a64b1c3898f0b1ee620f4496442787e20adc76c89cd084e12cc3e58d3a884f0adc36a8ed900264a1473d8a232442277ca7d43f1856e01cc0228ed900261f0c213928507e1109e3e182b70daa01cc0228ed9139a10540098f570966348c9328491130201344f5820704b2507c3f18f6e87e31b5437d872913be488487e8a231cf50ade0398ed9139a004c451889d056e3d6437587850f861f9c7ab86fb20b6159c2b78f5311063d7215bc07302763b644e684150026228c45081e707e2377c29286ef084e1c242b38d2715b20ada384c8a3114222747b28f630f0a1cc439d8acf0d8d109e313861d0c2a188c37d8145084e3d947848e7c8a4b01cc09d83f11bbe3b6420a80130a4a1c842468d270ace15bc7b4452580e604ec1f88ddf1db2273420a801327024c142b78d2715b212343848ebc87e301cc76c89cd00260fc4441852527024c142b78d2715b21c2475e8f6c8e13228c450889d03ce3c243758e810d8e1ccc3c245259db2) (ReplayFast.packedGroup 6 0x1c039850b139a040e0768f6c800f0ccc00340d79e221854311858b1e0e15943f18e08800f04241f280730a16273400988a31142079c7308e651c9a1b2c3e5871507b612cc36386ef1cce109c71b83ef248e277c4ee922114064fac87e950902060fcc0038e5d1c761d9c35384751c8a09dc98782d305e62064724823501ad11d638a9401010e0c3491885970b72213c73443ef87de3982213c7cb0d96411491089df0e4a0fbe37e8e45066f021c773410980e6004c1998e611c9a1bdc0848e37208a48844ef9246820b1f1c082410980e6393425987910a162734009838506f64a149ec86b10dde38e473384f70212379472e85f72462021c72282b112e50cce03d9342820b13dc08241098212542215bc6f50e161c343888f4b1e9e3c043a087fb03c2474a102cf1706f60e0438687111e9e360478040739db201ca0bac23700ca1e220b3c8a1113a1bbc9a38166821348844ef89be817327dc7a540b38d3e3b4a039c9cd00e603b47ac407380e63cbc0228f412a863d5c3678013056e02cc78c80451e82550c7ab80731e5e1b3c00988a3113e1c5429980b90f861ee413b82a31cf63c14a9a8a22817301cc0228f412a863d5c0598f190a663cbc3678013040a1cba059c0451e82550c7ab81091eba01cc12c8f2f1c62004c44b80b31e0a5004043830d06663d7c05c8ee71eb502e637c87fb0d9e0f6c3a087c5137e4c444ef89dd117a22ec4f4922121824fac6b9876903c6001c0f2884f095e12ec45380b9274902ce0228f4102123d740398f2f02ea07fc05942b79eb608144df40b3aa863d5c3678013016608164ef922114460fba059d4f5046e02cc72a4175aa863d5c37e81e10d9e0f6c1f280131146189c45083870c3a18540f38d69131e1b1c7af8eb50e2a1fec08191bf1eb504260228f412a863d5c1f28f2f0026228c31388a1070e187430a889d03ce1bbc9a392ad1ad21b1c75a86f50e2a3d6c3e2810902cf222c93d41099ebe3c14367837b07023c641a282350626489468981451caa11d47a940739e5e01147a095431eae1b3c4e6801306ea22741c081e702ce39ec2928f59097a288c91089df00e63d743779347066e08140ba92ad1a7a340c2f28f050ebe402c72a40739e5e1b3c511922113be12f41ed880f056e3c644df8f5b084e14cc08480728a6708fc11a8e55220e3c12213c89d1a7a37ac213823f08ea3952292c8a3113a522215bcf2f097a0adc4488427901e3cbc30a889d0c463d4c2c585651c150ade79786cf144648844ef84bd101e1854311887911223d7c7a9858b0df21594392875f1ac5059e797801300a64c3c10382d30dde3d740b382f31d6a12fc3fd88791ebd059e0228f412a863d5c02982070dde3d747848f591e5e1b3c1ed89cd0026227421380731822042608488771ebd042694387fb0df2277406bc0d71a062b2c3ab91d281af1d643b28ad123a501ce7ae8f2f0c2a22743118f530b16159469a8d050eca352a038c6cf020612fc91086a525b5011676c89cd008a01cc03881091eae0adc7ae80ed01ae059c73d8053261e081c21382f31d6a54ec4be924b0026227c9ec8e9d12d63d6c245c7e32409109e78c823f031239520b3ced9139a0114039807102123d5c15b80ed01ae3d6436786fb0026228c44f8a232442277c213816705e63c6411a8f05137e0aac7ad44278d9e288c91089df097a3d7430a889d0c463ad42c9856f1ac6382c3af872481af09640398ed900e204247ab86cf00263d6406b8f5b0e821f1413b8e7b097a285451140d780e23b6406b83ef84ee39ea06bc0711db23d6412c807302123d5c36780450026228c30e837b113e010425e8a2313020aac4838f05046e3954026935d1d3a02c406b81990d1a07440ea42b78d9e004c451889f0dde03b49428f591cf612f4511898113d60cdc12c8d731eb60aac7828237046a0ada19bc6ef040e08140268f19047e395215bce5520ba3c62084ced9139a1b9496186e500e201cc76c84150026228c45081e71eb204247ad87010e820adc363870d0e223d7c782950f066e4eb473d433783c21b541ee8a2312fa492c8e993990ff63d4c4438f5c856f01c476c8f5902123d6c3a080730daa1b944e68013113e007c9b28259250a39ec25e8a23164a2c644c08799277104263ed88a30e16227c3db40719146227c03881090e161f7c3db410980e201cc15b84b3096a1f8c76c89cd113e0424741920525090ade03880731db2273415b833702123db444f83ef07e30aa43de43ef9aea3c2c36a8013113e3a7c9028985250a262c740922114450cde15b8ed9139a105400983ef1bd2124402689d51db2105400982b7139a0fbc6f4848d00e235d403986cf1146227c3db8e030e2613cc7538e8f066e224474843ef80e20adc6ba8ed9139a0424022841500261f2c7868237046a398c790935d1d422244279848d1bc90ade3f1807085570a8c38b87c08337273407640719db22734038819b01da3dd20cdc19b00e201cc00986d509660aac732803b24ca48844ef87f31ede1bec92342ab80e612cc36a819b00e23b644e680130c4e187430a862305563dbc9ae8ea306b2262c9108a2303123a12155c7c30026228c45081e70dca04640dc84f31d4a0acc9d387331f89066e0388ed900e627340cd8f6f0dca04247ba84b30daa004c9428e850082288c4c08987120e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c38d80ed000e023c06a803b014e004c44e889f0702041408c816327d205746a18d451a2a3344a7081cc82c7040c0ae80072a160c3438c871b0076004c6c28f49209a3c320aec0072a16040c389871900763bbc7a484f11ee904666948d4107f634dc2888b8e820b001ca85885f0207023c06a80410e42001c93c80a681db3bbc78682351e41023e06a8053000e1bc430a862320ba023a06bc46b217903562858073000d02ce7a58f830b3a3d9a038c7fb27324b7c40d404180a600ec003804109063bbc7b64053800e014c01d80711dde3d22038c0710a16001c354857d08ce02cc396407180a600ec28580070de20f8c4518627070e187430a81e70d523bbc7a48e631e42550c9568d6908ce3db45fd823f1329014e01d850b000e542c20a86a929ce15f4777872d1cc63a0c0298f2100e23dd47bc8a0104663db43888f0c80e31c2ca4c4053800e539c285857d0e5a1aa405380b30bf201c2022c4f309e23a9201dc03b0a16001ca8586f10026228c45081e70d52539c2be80450906550c3858e511c6e399425c87c709e206e2022c053008a001c285857d0e5a1aa4a8580a700b60e141bd80d50bf202cc24a82bd24f24d0c111871300ea0ac206ac0530173227444f88de80a7142c003857d0e5a029ca73932911ba0772022c0070a1615f439686a9014e1bc41f188a30c4e0e1c30e861503ce35a423380b88077142c003950b014e1bc41f188a30c4e0e1c30e861503ce022c029803b0d5215f4399872d092a02cc6b492788077014c045850b000e029c169950b0d5215f439680b300761f1c06a84950e2a011206ac70b0e1a1c447c18f2313fa3c3a01dc053000e142c2be872d01661aa401d950b0de20f8c0f387350116228c31383870c3a185424a92ad1ad234647b9403b80a6022c2858007014e1bc41f188a30c4e0e1c30e861503ce1c8401d84951ad215f439680b9a4f202ce00386f100b61854311903c811f263c2c740738afa1cb2038d32903b9014e003804108ce11fc045850b0afa526439640458f961f1c7b740418a1600ee354800780e6142c003808b0082550c01d871d010e4d6c91885f7092d00ee02280412a86001c04580730a16273400981e700a63cd4785803b0daa12cc0f0806524ca25f44c3890300e2026c1198f1f02ce3dc405c8f6f01661c0c04740b987ca228c450889f0e2a122c36340b39d3e3c2c1c2837b1ede0ac414884f71b0d023e79a86d507b6142c040808f1ede1d048e987fb1ee61c6443f8172811f0aa4a8640718082550c00380730a16273408f81211d3e4f647404053808a001c039850b139a004c451889f0f961b2c0298eff0dfa08dc032900b02ea277414487bf278601c425c8e75250a4f643588e9524ee1f0479c4071861a0104aa18007011601cc28589cd0026227c6918d3f092e54a479e88450bee34da029c073008a1f2c003850b139a004c25994b52442277c8058053047e3bf40b392470df21bdc7898f0f10fe035a029c013000e011403987cb296a48844ef900b0966142c4e68d3b20aa1bdca9740458082550c1f2800700e6142c4e68013114622840f3804503363cdc7b6803b096a3a0c0298f750e2a1b1c3778f7700e23c3437e823700ca4f64750811f01364cd44f291f280e3066c0208053066e3dd2029c19b1e6e01cc02095431eda1f2437b800703ce02cc78692ad0dde3ddc8bf8f65010e500438e808f008a12d47418053002609dc101923105a616ec2dc936d05e601c2059c19b00e6011479b84b51d060104aa18f6d000e00ec28589cd002608dc91c93d91d410116039850b139a0fcc020954300e6142c4e68103000e00ec04580412a8601cc2858045092e431c4c392211206277c0cd86cf0172004c05994f51e1902ce36780b90082001c00981e7255a1bbc7bb92870006550405940b98082001c039850b139a004c11f823701da3c84786887f010e3b9c0018f750df21f2439240458082550c00380730a1627340098d2301da3db411b935b1e190106039850b139a011402080ed1e9101060228f2b00823d1c039850b000e022c24889cd0026228c44f84b3296a348c910823713be3c0415589bf1e95010600380451e5600ec04580730a16273400988a31142079c37280411e921b542599265130227ac05c825901aa3d2c38586c71616223424740d58f8e507a05cc0451e5601cc0208f490966001c01d80130daa49944be87bf0dca0f6c45188a103ce05749b2801f0d8e1c3438882b71e9e3c047a689ed05ea3c5a020c0730a16273496b4007800e0114aa18e510232096479586e500e6142c4e680131146227c0f380ed250a3d2473b86d50966288c4c089eb00821f0c3e380b88083228c450941f1e961c2c3ef8b210d8d001e02280071ca23d1c02681891cee028c022819b1e92013403a8e9900e6011479584b30026227c0209045023a02c44c08907134e035408282591e96122c103410989ee3a62003c0730a162734003810902c603b4731416380f6066c0b18ea8831301cc28589cd031101c60388ada82c70fbc213819b11463dd438a86cf00e6227c822922113be058c00987250dfa441c786419b80e6142c0cd442787ca228c45081e71e6e3ce437587150d8d0fbe039850b139a0fbc1f9c0ed1e6d0fbe00986f700e61f24367872513be4884822807b0a1627340768ea88213) (ReplayFast.packedGroup 6 0xf8c1f4843f02ce05740c4858b0c961e140a48fe682cf0f94087843f08ae3f947f483e307d2059c2c5860f02eb21d42e64167821e1594543415da9762d042ee8b3682932c745a1875d168903d633980f4821f10ec1f18fdb017203a62a280a987c60f94a8f80a90172043c21f844d1c9603a209ecfd70233115c7f2410f815202e41f183e52a3e043c72780e8821f02a405c83e307ca547c50e80e881530f8c1f2951f0152040c074c3e707d203a2082c7991ff5040e1f283e302063f6c7f1843d1fd5040e1f283e30206112422a916a82070f941f1916f08864602054c3e507c6287472c402b805648ec34b83e507c602a410186991e5102a61f283e30d3202a2074c68f019b1a2431540b981720f941f180cc81cf116c9e040cd819a3f5c2228fd8819b114421f8fe08173116405c403b82924f3a015c03b15221a5c348801f033200ac53b810301d2059c0ae810f0232039c4958175019a293ca96813d23da04143388b2516322ae40cdc0f916b104f634c8f50819b0334522410f803e06640158a77020603a4087815d1636294c09e80cd0a7639e473d868b23d905d61f383e91cfa1a1c813413d94a6478459c410f94ee04f42fc810e827b00ec54840f587ca0fa4746403b82ba19040ba819b14fa059c0ae8a7707b20f9c1f189c5138e27244e78951133e24845108119121a27ec9e791e508723dfc09d80c30076203c3a9897d130e2d4427284e9147614dc30a86171672294c59389bb0eaa031432d80f510261ff457b8ad9027a03ec3ce8293024a08dc3e8413d95ca0e7c0c6889915de09244c48a19160a0ebc57e40f58db212fc8e9813d0f2e03d420f85088337059c0cd89c7124228848f284bd1efd066e0ae864102e90626324942482cf05740b3923a82eb066c34041678d320f8c7978f2d0405040e29a810282bb29dc0dc817502ba059c15589c702ba1a5c0c442ab8be62a420b3c16703730aac2858a211efe0f8c49081b923c90aae4e382ab02ba17643208a91033619fa0c4c15d0bb2190454881890cfd0aae285810314f9057628583e507c612343f9815c842f0ed41e8415d82ba142c5488217020719140814217953229f42878a8484071a2c34891ec8373030c3a984e514f9066e32d8a848313196c32c8b2882eb0e7c4908a21267e47920b3c50d1509058e0b18b190a422cba0b1c50d0a322c820aec50b07c60f942468a850a321cec54c4149a4063dfa08cc92114424f3c2b78438821f0f8c1f48643021e1634407813b1069043e1f183e929b9041644f866f23d9040e1f383e311fe138c3a980ed81863802073c5650ace20d205cc3e507c6117c2269168813b0024a6583f68137411422992aa81330cb42f1408f8346013ca5b80e7014a00a494a40738236025a038c061023e118404d404180c60102029c6d10e51010601c809c807b0e743af8633115900ee36a8a2280271634197858e80171344373840b0b0615d43f588b112aa1a1c29e4007808e4e92002c00700a600142af8072800b014c01d80411ea6001ca858013000a3d5caa1870d0e22002a002c053007601047a980072a16004c0028f5b0e2a1c5c389800b9e82543c3bc8f5e800b00ec0298071268e3ad400380a705a6269412c805b0026539c7778e7b1eb200f436587c5137e277c4f289e912264cd4a0f800502920334005812901323b343468e5480e3014c01d80411ea6001ca8580a705a6004c7ae86cd00e23d6c04789bf141d023e01d80530026001ca8580a705a601047a98f5d0d9a0dd40478381060a1c8478c86f513be2774501924b10361fec7af87190e363d04782950f262a08d410c92cd1d9a0c342cb89a1092a1aa2047c04100a6001c05386f10c2a188c17a898f0b1e01ca038c7150e2e1c4c7a0950f00e23d7a029c699000e227444f80530d5a1cb429b88de80a7001c053882f000e269402080530de2263c30a86230b1e54043968cef03b9014e00380532a021ab439685370171014e02080072a161bd405382d300b6004c2af805308fa11ec232808f1c923c7c78d8f251e2e1b3403380711e4e1c4c38d8f231dfa08dc4d789dd2496085c06ad3231d91023e003805307f6119423d847d06ea029c1c0830502a222bc2af80412a161bd4009808f0e261c6c06a80ed1cce39747288e651c8a1b3498a8235142238f449d8e3881db08fc44e889f180a304c5e38c1110c2217c1cf8bff18161fdc0e691cb181d0356003950b0e361c4c1ba80a707020c1402086f500263d8c7308f471ede3c2c98a82331da2218442f810e811f001c029847b014e010493c4053800e029c020950b00263c74056808f00a6035493c80ad0026040c3fb80ec820708fc60140ed800e542c38d871300263914aa28e65046a1f1469640d5815a014c7248f2124f21c4c38d87f71e463bf43e282371a59023e0038f1d015a157c020950b0dea004caa1870b0e1a1c440478e491e2e3c8478d8f231e4e3bf41ee8741123207844c58f250da61fec860408f87020dec3868711068a03540478c0281ab187431185cd1c8a39a47288e5d062616746da408f8e221c34102823300ce3c1c3bc8f1280a73c7c7308c0321de49e2020c007014e0dd41c08891008211e4a5c40418076220c7ae8891000e029c1ba8381101e0c142bf80728077001c285805300761204354403b808200ec003950b011e)) (q (ReplayFast.packedGroup 6 0x11608487c3111e104430e862326b6224443c85cd09e201147a08f5b1ea63d7c74e859d226101161ac8465008a1f247a544f185420af2232cf6f09e23d1a1acc6230c3a173444e889f1be637c46e08ded29be02cc3e48f470b3a3d8a084c88f08220d3c9ad83591eae3dbc7a3810909e2398427a89930a4a3a7a1acc88f26b610441a7800506b200247a08f5b09ee08f472a81ad09f2119427a44f7913e34c469287a509fe341c1508e9c86b3223c9ad8411069e001408484f70df60ca44c980451a4a14cc7208e390da24d9c1ac4533800a08f47458525823e2eda288c0051dea08f47324329800a13d42788ef51cca3a14090832889ef0014313861d0c2a227c3118e511dc23d2c11e8d311a4a1e9427b8d0705423a62084c1ad09ea13e402281091e9513e603c89d7054222ca27ac005070a189c1ba8615113a227c6f98df11bde37043f68ac11ac20ed42738d5f079e3794a308970882313d49ad9515082113d69ad931309b31aac7ab8e6108923d1a25fc641287912ee7858f01088e3c12140c28120bd12e63918d831afd12d644f8d310f4a3492257c7fb0db653e4505873711e2369c3af94e4894301ec0d74471809e4832213c2d91a150f961bd838110720d1491343d78a360f5a1f1c5510bda162a1ecc1b30b1a163c02a86ed0996103a15bc2fb239233e2155c52d20e106ee1be83730601058e3c586e909c50566604921f18190526a3d8c7a827b006c9924103820604f481384b3203d04f625c84bd22dd040e8c7902f096a45e2054c35707a900be0a5892f106100ae1c68470804f220c048401f82b212ec52f8163148a007c285852d01522a6200fca75003e19e40b185d902060aac09e802f004e052459d802b29422a920a4c393071a2be2013c3ab0291007e0b185d902060aac522802b154a197453a83a3003e194c46b85990ea62a6429684ef004e1a043178b26804f14b432e89c51392273c8e189fb11f2127c3e983d510721c84a69401f94ea058c0158aa5076a197409e85d907ca009c00f83e3153e2cec1c980a3091e142c83841498ca6235c2cc81b309b20522081c103101e29d40158829105e2a7c5528b3b0cba1dbc513899b056e1a02081c80f0d6e1b141ec81bb020620da1ecc80f02c619e40818a870bb64a8c545410394ea058c2ec802b02062a9454f863328f10c16296949e82c729d40b1802b1549058e52283b50cba058c533838f27e20fa485b89770c5e266c341850b0a5a14a418288d7167212bc1ec430596b62cec2138b1282c722e425d84bf02c627148e188d70941058e90886830c5e14a40b18aab095e2a9a0b1c50b11ae0c140b144bf953e0fa61da865d07d112ee33c923a87d318cc1f444af8bfa040a10bc391042d128653a8a99154a4e5c54244818a5a11fe1de94ee82bb19740ae413d8bb204f223dc3bd0f4a03ec1094479800a3bb476f85651ded11d622384611fad119627f8e9c82b32a4434b81588153176405492b714ed109e2fe92b6883f057c0d9441987620f4a1f9c69703b90fbea66868287cf1d743e74337901a5412182c3e707c6194407284e285571934a12402b805619e40ee88d10152474433b889f0cf20c142a1814914ed00ae01391d1111a0aac01594690cf21934300889f0cee0c1446883e5003e0f8c2a1938e81eb0e4c2d7402b919a00ac46891d101ea17dc44f8677060a058c4468679004e007c29e8a77014a0cda1f4c393216d0f6e43b935e87b30f6452b8529161d0f66296852714990f465de852129ad0cde1f283e3066e1a4c22083b7889e3f6219bc3e507c645a40739182865f41a41e8432d8a1a1a02155c19305550c160c8865123d90bd63248592856f2a1428d8a448557227c6df42498a1e13d2101c3ab0365076616283c5266d07061c983b6837722740c8865323d906e68f7819e8057297c0158a9e83130ed48f34175938e28842424167878a4b3a0aec5230d01056609e869902930f941f1848f004e076209ec0a914ed043e33685cc81d319b42e740b98b524052054c01f0876009c052843b0d7a1adc1f283e3017202a463380b4805f00bc00f83e307d203a40af40b5a91a1134231845922d902a605c80a90fe202d41f283e3027a041621f844b1fb9040e413810481d3162c3268158817302e408140b587ca0f8ca4740a987ca0f8c05480b5292222047fb40b58152043c1f2843f08ae22047f240a9821e02a436186bd0d6e0f9436280b50b2e03a421f85df02ba06ec0c48105163e1e145aa875d1fcd04161f183e928bd03a621d80e9020502d608780a907ca059c7f18ffd0db2052405a8b41166a15840828b290cb6106445c80a9168218bc51e81030a160f8c1f294911fee395c72d83d910ea19ec4668fff138a271c5838b450ff621244b38a2107261d0c456410596922d0c36186bd16521edc08240b582921af40b383e50206142c7fe8fe31cae396c08780a90d860fa40ba84ab03723ffc2e685d30cae19cc33a81650f6e3fec59680b5164e2ce43cc8b3e816b1fec38286d90ac215ac05a8b2f09f24c7c33d40b587b202d451f88490f2a2cca05ac3d90f321e4c33d8a39157a26dc4e291c712ce070405a84a08373059c1f183e5292221d47fb4175887614f20a4c6b702ce0f8c1f294911fee1b0c1f481890b16183c32587851ff205d40a44167821e02a436186b707ca) (q (ReplayFast.packedGroup 6 0x3bb477b8ef908be05842e68ee100ce16743bc8d97102e37d20b0c50b000a189c30a862324c6121c2c58edf08f2138477984b31bcd02ce002889d113e02cc079c053001102ce3f98875111a00e407986e324c650ac39e871102c202cc11c822f1df9058644e889f00a6245a059c38106f61c441a286230c3a173444f8d31040a34a4689884501663dac7938f13096a28b2079c0f3113a227c11c811780a63c62079c881111a00141c083750606227444f80f300a63d4c7ae94831e5d03ce31186150b16227479290bb1e363c5422c8e48812f228c44e86df0f0901c600280711dba3bdc16d8eaa80e34acc16c82dd1d5d01ae36f87e70f0d01a60028ef905ae3b02006c01f000a3bc40078f1f114622841bd889f070202b4730823900720034785806500d205840358f73068a0c4c0508acd1a3a24f494683f71ee201c436387151ede025c7ab87f71a321e6468a409788be220c7b14071913a346c0028ef100721b2437686e724263cd47b684550ebe1abc7ab406b9e16001477880391e3e08e42118ed1062221b408b8f7080d3003c056800d1e16001478f8ef11cc208e41bd838107ca3dcc03484231da20d0c9c44069801e3c7c056800d1e1600147788e6104720f947b9889f113a014c451889f00d21f8c90440699eae1194692400d803e00147788e6100723c7c11c88a31142227444f81e9001a3b440318069008223f447d9221251a492c02983f71eae3dc403592ad258e1b1c7a384650dea4b42035c0051de21bb43738f351f623db2034ce61001a227444f816100d23cd422a806a80d307a49568f1f1da2018c0028ef1007208e41bd83810dda3dc41fb8937266a025c76c8f5708be047c7b18e9f06ce0a84890400d83d2398403484231d2e4ab42dd8f63001a1164038400d9e3e3d8c00680719e6a1bb444a400d8d92001477882392692034c75c8f710dce3db4006807080d33c7c0b080f300d1058644e889f00a61362079c0051de23c7c1ba838101e63a4c1818f7105b2312a079c0051de23c7c1ba838106022e4475c40699cc23d1c03380051de208e479a83370dba345c75c806900e313f47404069800a3bc411c889d113e01a4035c0531ead01a645a81612081014e3fb8ed4808b019c2269244801f3b641f8800f110a0bc2007c06b008a223c140829907e2058c0078065000a014ca7a89e5266a21e40b68ef880a70fc4022888f05020a640358163001e014c4ef94f480a701c403483f1008a223c140829900d6003c37e81e1251a014c8604071808a223c140829907e201ac0b180f3001e0c7437e834f113a227c58a8b110e562c0c4ee8393079e1efc4b7918b2386052c5864069808a223c140829907e201ac0b180f3001e0c6418e86fd069e225c44e889f0ff620f43958dfb13ba22143df8e351f0237148c5828d07264a241e74053808a223c140829907e201ac0b1800f113e34c437e8005112e1cac4ee89e50f7e4cd48c587a1048e3d6c77a8e33007207dc0e78071072a01a2007c163000a227444f8edb1e0a3c3c0ef86d100721f240f986f700a6003c4ef89e1251a269c43c81cf1e26096410890c10e823c343f6878b1bf2237c255879f0cf214ba108c7fb110a3c420b1c005046e08f476d40f380d60fc414c888f008a0a0400280f31dea3c3c3688065043103ce03583f105320014108806502c603cc43c8ef884230fc437b806b053201140028edb1e0a00e43e4805313ca4cd403881f300c63b1c0228e8f1e0a01ac14c834f038610440ed41f3800a3b6c01c86f70f92014c4ef928d039e096436881f705a6279499a8f7d1ce2284ca1d8eac82c71bdc002806527861efc4ee928701e6221477b40f38da20862035c01f015a0fc414c888f008a0a041a78005112e39547228e651c8238bc0f086fd0f921b44118805301e6277c4ee8e5124424a343df89ef00d638e4040803f018602dc0b1800f000201bc0fb81cf1c7a0e5412c84231cd207cc10a828d04220a2497582bb02fe1fb421b8e630d7e3ec499980551c99084644b889f1b6e36bc45e87a1079e43044b787ff12c507ce1ca800f03c2084418e82c303e641943d441f38e8a1d040f94163800a390411886fd00a6277c946803f010227743df86d10f120a2443c92eb1cd24d340e18e3c807f001472088a30c4e185444e8e37007e07d40e78e6304b21fb40b1878680d70a44035878887e3223c1f880ad1cc10fc61f8888f113e0a647ab804505023dbc0028ef11e1608bc01c9239113a0d3c46f8411913a227c68f8d2f1a622e1ca458297024225c4674892103a6479466743f1911e01140028ef11eae3c2c117829911ba322c5c3851b1a490a6644783f111223d5c7b1841105310fc644880ad06b10a0644f87e31122221443c80ad07e20a02178c0050da21b3477b4281800a227c17889170f7a0a2414084f11ca239547208e391c8a13cc1188ee885e30014451889f0e2a1ee41448411050213c47348e411c72391437c86d100d608c417844f189e21b4401c823d09ee277427a87bf23163c1227bd4f50e561be478944f593ba27943df9335231601c474744f1800a3b6c77b8ef9046e462c95e9286850300147788f571e163dcc74f870700d63984117811f050110462088f571ec6114422f8f3502123982208d51b02120d66a9c846108c63d4a084c07b0b91011602287e31ae9) (ReplayFast.packedGroup 6 0x4d6c44e889f015a014c35540118002189c30e86150c46004403c81ad0b2a49741f940118546003c006800126b60a8443b80071106227444f8011008b1a5c46f401185e21c8400287c311ba1fdc35580110e4a01b4288938d20a5004617880050d5634943958d2b170e277c28d928d1e32395404e8f5c8017013c20640078df21bdc7c14001803e000402280070022002c0f4800d0e42003c45188a10c3a188c03488950e360bbca6a86c70b9e01b437486fb01a6011c7648f231e424c8c9b189be81a7227c2454069803e07a445188a10c3a188c376886d255a4b1c2e6806900db001478b823b1dc501a600280471dba3c9c791823d0b3a39246f684f909fe3a42023c005047608fc77a80471c8237b427c84ff1d150006005935b003e01140038011001607a4006800f000a228c31388a10c3a185431180011dc21bec023806901a61c6c36389cb0d9201c4983805913ba492c99184251d86017c03692e7068204b4745854f247d034e3118627000a187430a8ee1008e173469440698016011400086230c4e001430e86151dc2011c007800d000e00443908375070201a441c85cd1b2e52fc44a406980160004002800f000e00440f488a306ea0e0477c871b13960c0c6854047800a165c2ce859f1df254f47614001801e001c008800506ea0e040008e930602342c00f800f0016004445088a303d2001c00086ed0d8e3a4c311861d0e3617340228047273a3c5c16b8eb2808f01a47934001803e0034007800b000e07a439088a31142000437486c70e362252000c00f001a1b44005804500221c840238f211e923ddc37d930705b2277c4ee928d249622540fb932300023b4c21285972a79011e002838106ea003c181800d0da2002c02280070022011c0b680710df64c1c02c89df13ba2794946924b266a07d499180d31ce63b24096943e81a70b644cc8ed71cce020c0524047800a0e041ba800f060600446854045800e0044006800f000a0dd41c08eed1e361b4411d80451e8a4c1c4ef928d116e3adc7498303039e342a003c0110016003400780d31e664d6c0028eed008e3c6c11d86d1114222747a29267260e0b4c0e789df24424a34003827b2226157c41b86e71eca43f43b08765051a3d4a069c01100160034007804503ae1b440698f151e5608ec37d930713be27744f2928d24964cd445b932313323ac4765891b1c99034e368889d113e034c78b86fb01aa08f472491071e46085439287c9022d085637d89df13ba4884925897b26463abc48d8ec881ab1bec3688327260e051472489df13ba3abc10a924b01a9034e368823b01a6086412383271e9a0a0402386d111422274910928d000e09ec88981f70abe0b4c41b86e71e9243f43b087651e820a363fb8df6848f1b44450861d113a188c7288e6724ce4c1c16989df24424a34003827b2226157c41b86e710da398c2e68e690eca16746fa42198476034c36882191e9a091c140c9df137a21b47a7424781a63d3402388a1113a4884946800704f6444c0fb855f0956096416988370dce30747a4421980f208ec9a480d30da2499c98382d313be4884003855f0b2a06b4450889d1d7e39b441b8a230dce3aea10ac12d009624720ebc0050c4e187430a86231dba3b7c77086fb1db2002410a81d71c81085611f832683af1b3c00281ad220e39bc77a87c9013501169ad800a8023002c0068011001e00340058045000a0854776823b26b61c847a286fb2a46111c0eb8f5304324a344ef9525235a3d9a10ccf450e42548c0028eed0c4e187430a862303ea06b473e4215808a0014231844b08ba4d6c7718e511e8208ec4d58f49235a3d2c37b952513be4a340fa81ad1ced01169ad951c80234d6ca89400b801a003c0028385070e0dd41c081f3015a08541ac8219048e01141468e411cba399c22b8e4d0dda3a4c0058011060238ec7318e37050e0a02146c005070a189c1c383750c3a18541c0862308c6116c7768f691e661bb4749800b00220c0475b8f65050e39f4140c2d704c233fa123cf1b08c6392210cce4508c63c1a022c00507020dd4407830303e60dec0228e411cba0b6422581611ca2108c1a18e3d06223422022c00507020dd4407830303e6118c2278eed1e8a00e40e783f7008a24c421187bf24563b3a10ac00f001a084660181f3800a08440f98edc8423001411d82351db5081647c835125d907ce11d82311df9073e78d82d91ed105b67a682d91e2d0036056800c81670c54763404587020dec1a28f1b1e0e02cc7b5400d801a1fcc007800506ea185444e83810c4601147248e41111a397443a88811cd20c0c73382d902c21c443f4873d1cc61b8c2c58e4d0aca12bc6d441619cd200147208e4906f60e047228345016708b44b64045801a003c022406785b227f2022c7f3111a21d444080b30a160584022891708be11549318f32808b00141c083750606189c30a862300ce011493184870b1613840b68239045e4d6c77e416d913a34b469790bb1a461d747bb4067800a0e041ba83031e363da411c8426808b188c30e85cd000a0e041ba8303008a08e46858d2905b23e142ce8f4c808b188c30e85cd008a3c9c78b80670ef10116002838106ea0c0c2af80451e4a15a42b28eaf1e2a0164a3f4045913a08e485d8d471f0a01147a64161800a0e041ba83030c4e187430a889d0c46)))) (q (q (ReplayFast.packedGroup 6 0x23545a9454d884e16ba263c2b5084e131c5848af514b62d742a682fb12e225dc510899b0daa00743638b568dab1bbc591863d1b16085c407875303ce068c0d581ed15f6121459e93bb095a2d1c5ab852320f1131e53884271536109c36a948b12de471c36e86cf098d1b760ee82b50dba1bbe072877d03cd1b7636a8a7b291625dc4cd863d02ba2a3236ac42714b2292c17d896f2386052c52846cf83a60072366c52329410d665788abf165619a41ac46c78d8a2cc235bc6b7149112263628489157d1b1631983d68d8703e4875453b8a762a0235fc52d29d51af62ed90b683d70e847d941e783d6079c1d382868d6f292c4188a508d5f15442f685d08d570804354c64d00be4eea327d4012965166632785988083010411c89328d4f1bc44c746a593d6281234fc857059a0d1a348c3ab29351a3e1ce946311591a26666848519951a1e1da865d12f119f61c890b686430e3419041d786ba075a25ac649096909ce00282728533194414c43f5800a0fd2325c19326a10416226810481cf114c073415b8c96056a114c5ed04510ca633a832887ef0f241fb432780360c9a1f1c64307c507661ae81d88cdf1b74a72411786f2045a05dc4cd0175195e3bb932e8c7f0014720461d800a3bc21c1c1930705098e1ca8262813b0f0404e432186a20c82068c3a301a103ae90080ea83af0f040eb45638762158a30bd12927290dfe1bf947286470e3419140d586ba035230ac34f21cd045e1c2811688e711cc60345e5859a17522f1c3ab01221e0c0728cef268e4a9a2eec633182106c61d886030c0a141c0d889a306c64bfa197c32f0cfd172644e94528b5f00740ee458387920e222bec65d051d153e1c889c0884f23640ee854f11ae109a2b9c34f07a915ae1c682aa8acf146c6dd4561910216622adcae915662324598454f91b2076a1cbc3970c7d15361da83b115e914f61e0834c8a774dd49cb8ac2884f109c299c3c7057906e63198216803b12b40dc801d0742297454d8a6511ba14ca0dcca5d03722a6a293c17f28b106e646984ad06ba23741a7864114da2a841d78527037114ce54a89bb148114be9af82a92159149e1d0852683db07b40f393208a4f2994a688a948a4b0c2444583008a230ebc10b41b9876a0e440f681e70c82363498481b88a1f08c472244ff93e21eaa27ec393128e22aa27cc6330edd13660c984d889ef0e8c0f681e702ae0c2227ac1c9252d13ce1d1933a89e318cc6c544d9913e0f2c8fd44c794c22a8467c8a6889770ec485b42038ca6080a25ac53726f112ce46187c70d0112be1a883d4895b236454d8a6b073223745388a9511a62a848de8a8089172a041d980f9061e2952244ca6103a6297223cc3b3076a2b22232d0af2156440a0adc827277500b63399438803b007401681ed03ce0c0c180882f02b5109e0c8889d075647ea212c85307a9104628782ae87ef1ec493e43f387e62ee428c8bb687e714a4293851317810fc61f8852d0a322dca1f8cb7b0a36329a1f2c67907ca283464d43e58a32148464943bb820a3f5a1c3c2c5098d0d9e32183fb245217e4310858c86b30ecc47683ba868b177c2948682868318c429194ec867b0bec8e48830866f196416b43298ab205e42e843278052008c00f431d92b2006c90643198cbe0eea18ac0cb1246232a10bc393067a0f4a0cec5db0a9619f40ce857283730e440dc8216862711a444a4283924228849e791eb115500e601c822f00ca42449e1427384e60a0c1c443118102496a178c7470e2a00fa039c803207220da030c061006a01ca16dc39328d90b5e317867e85330ffc07084e2845319b4114428d80aa43ec20986ed0b3102ee3a480bb0951007e00f94708503007ca64427b803e4d5a129c01f1c39091e00f93828433007c3794215803e519a108c01f13b1080600f881e83eb007c9ff41e9803e384a0ebc01f2811073e00f8200835b007c415416d803e153a0b0c01f19c5045e00f825281ab007c96440d3803e46aa059c01f2431028600f84ac813b007c95d409b803e1eb2038c01f253501b600f890880d3007c3b8405f803e48da023c01f25b1011600f8822807f007c3634031803e00c2008d2570d7212a2007c57f26350036a9080b31df9001e2bf84b08003000443b8011008e003c00680070002227444f80530e420dd430a804509763c140408461007e3912022c88305e207cc002889d113e1bf402287c30fda1c9c4ef89dd251a1efc02f80031df23d7c0fa84611d121224734405f87020dec1a281f3000a4d3402f8edd1e4a3b242ad807d038648fc757405f913e227402287c30dfa0bc4002838106ea0c0c0f98615244a028402f803f02c2399c16c8e408023011c006800106ea18741bd8615113a227c34b805300221aaca8b81d103b5004634b81db03a201dc48d8010808f003c0068007042100fe2ca801187e606bc0d94007800a0e040078375000e0c0402380010bb2227444f888300e2366c6ce86971b320fa46c74007801e000400283750702242c00388830605001e007800d000200440238069113a220c178935b113e1a5c0298045279a1f0c3f687e310ee001c39289df251a01b401f8f1706523c6201fc2f1047600fc01c83f724263a1c1308f7680db001476f8009013639ba034c37b070201642bf93c50d6212c4011812d248221dc1a34047801a) (q (ReplayFast.packedGroup 6 0x2f548f08cb69057074c5ea48278a6a17e497847ab8c724a823d1c667061e230c24f879f0f46507c3fd880c84af1eac4f982569047228495742098792227c1258cef01ca0e9c0c8881f050e1ad49d180570411207e0c883a701ca33bc1c494f7050d206e42787eb93721faa3b5c76b101b27ac12b47ffa216478a12bc25713611ff612b89b68fe3095c86047eb84ae26d200ac25700291f7e12b88e68fb7522c8dc814a8fa709340fa47c18932139a3dcc48d0e324dea0f5c1eb19691ade1fd85fd0d6d1eb62fe92f084c7288444c92a104c649b21c1c39307620f344b8889929a21d7c12191c104c7182413141eb83b62ddc0ee8cb90c6631e40f58cb7070630f4651851b0566309430188d119750e0e31982fb12ee266c1eb8ca283d70e4c2598cbb070630f4651865b0d8a1dbca7e89cf184a325c47c81eb07aa314c1ab8c0a87070d8c6514219859605b20f5c3c7113e253412583a703264e8c0f583890cee0394677865125aa1d3ca7b837f02da0a1c25284a3215a1e0410c808307051ea63a783a3058a0d742369415064e08440b688a886c71e741b147a791d628cc0a547a18932030ca2542938d8a03ec4e2895105251e5e1cc94fc88f7146c23d46a5a83e1a9440d46fd8dfa22aa3cac257073a0efc3198681209627144e391c7238628840cd922d297a22b43fd86ff0da61d644e942e9858a0ba23c9c8a900611e1e069935e88df0ed48dd846e826704cc3c3478d876a0e3c8dd814a8f130ec483847878106061a3bcc50d0f4a525a3b8c5190f32525a3b7c51929d51da633c83348ecf053c91a44b38966522a39fc7190e7d1d56376840a8e8b20bca03474387224f7239fd231207e0204856473790be215401f43f790d20fda363c3b12581095e12b86c68e6719d403681d087bf036c070803084af0f7c12b472fa41e138a201c64d02fa01b402f84028d1f1d7c34743df8e5e0f7a1f0c39320e10f7e5518a7314862a0c1c9863311320f841ef865b07ae27144b3836b0556234454b47318ea606e2397c72f0cba18cc34089cf11f2522c539472f9506146c521472b91061a4205dc0bb0d211ca61e588691f811b1e3638a8e8e4f05f438a8201094a12b2391c55902f205348884257953a233446b8aa314e62a5c541851904ad0a361d58653051a080c02c917d08261ba4348470d863e279a384c4a3007d1abe33686ae80ab01548ed43dd800218aa12bc66707ba0f7c12b4705a63a496c3588017081d1c0604292568def1034205801726d11bbe3cc94108d8f1bdc53186f70dde1c0438288cf14e6074c5238ab511b61b1a382cac703a62ac2363caaf076a1b1c554440388062412380c705119e236c53983910e022a8a382c6ef15391c063808a968ddf1bbc46e8a73152e0e4c380d1bd15051bee162934e8d8f0c3c51986fa81db0fec363880f25e2483c3a980ed21251bf640788ad0ea64bc237dc66707ba0f7c3cc94368def236437b42138f3214741094257a72e1e6412b46f7953a29cc1d9839311da29cc1d98a4326ea2a0a379c96f29151bbe4698aa28adb19d4176436381f60ec428d865b036241c41eb83630ada271236ec16d03a11b563558c3284e34ca40ab83a3281e09c418046cf8a3632a2344c68919911816261938b096111ee355860508f50e5e31b921b072d1b1e3248835087204ec513892522111ade39d8537092d02de15680b715b91aae1de851b0d531e9482546378c620572301c38f294116be2d0859d2191156e02b94328a9b092c158453b86ee47f2259c977133625bc8e183b50cba18cc25981b8837f1d740df44f7a192433c2ce90ca89db0b7427644c785ba131a26cc7fb25c1131e96581f6896b175448a86110c42139c396401d803a1aaa256c01d0d510bc600e82f089170074a1a4281803a0a02123c01d048d084600e82108403007410041f5803a07d20f4c01d03d1075e00e81d6839f00740e741ad803a06b20b6c01d02d9035600e80d4870700741c140d3803a034a059c01d0165028600e80a0813b007404e409b803a026a038c01d00e101b600e806c80d30074034405f803a017a022c01d008900fe00e803e80630074018406f80de4ef2244c05b214911e625a86212469109e1c694a086b3216c9af43418c6e0d0489f822f20010d0611e82311f910c6647c948a837f18f410b401d948229c41ac8341063206fc159842708f2007452e86410912522c1da8977236e266c57386c515c512262ad8b5688f329c41ac847915022a8421386cf0682522c4bb899b0d8a2a3223cca7115020d041c9835908f20f4c4bb899b12de471c0cc93750911109628d907086b323440df4341884e2a6a0f3c75f239906fe0df81dd037e109c46f889f06320f241a082be837f109c54d842711a612b4538801d0d9e11e415f81e70c7206fc59e882f09ed06fe21381e70c060e4c1e9896f2386471c3678359091606fa1acc53b149107b607c86690849079e00e82171b161d4c40781e7034607b42564319857a0c64538434183220e9c8fd4319898e227c15a84270a9a06441d384d923f60eb41e285af07260f4c4b791c70d6e109c15a84c70a9a0e9c26c889f032247ec1e285af11aa227c0c883a723f60eb41c983d312ee266c4b791c709b21bbc1ac86c506322bb41a08ab686330c6455d45af94b22bcc5708ac5160203dc1aa84250cbe) (ReplayFast.packedGroup 6 0xe40228cef03b605e4484c4b1120f039446f877d00a6139247ec03911c317c40c8867903b619d43288551119203949278cef029e207446ad4590ada1c6444348c99222195a443c55104021cdc20394d8903b05f40e1806d0b03011c84a404599de03940ed804501fa009a2b0c6750ac1009e04887830cea009c436856186521744258921c81fb33bc0ed804510de02443c180e50ca20e9c0c8817f02f207148cd89030962359448384e50fee1a6c2b08027103a20942498429007d0116048889d19de194433a81910aa2493c2c0862b094a128c036805f008a10bc2b640398cf2076c46480fd0c6218cc64e80390aa219e40ed8675074e221a467cac111bd03f633c81db01fa23260bc817f032200e4927817d008e07141d381c300da036406086270712201433a8d110c9a15442f888b18b9a162c50b86ab86be225207ec67903b619d407e81d1078e0eb401c85510cba17c42e88839118228d44cd86370d55221e2f890670ba206263bf87750e6d03f633c81db007219d407e81890226206e2f8856c822719342a883a70322020408980bf0c562284002800125ca17bc21480a112a906262a88675021a042c2f884ad10da174207ec67903b600e432685510cea064444e862b017e12a43ba869101fa0acc089808103121b5201cc0390c5e18c464a46cd81be01b2186c6232a2200020aec5572892174201cc5970072057436c89cf11f2271c51082b3061a312463b848518fd0c361da948b07a60e346d287711b59057636c89cf11f2271c51089c5238619740ae88e1076a529436688c911861bfc1868393115a13e417d86d30e821fec575881a8db318dc1eb8c928313175c0c485ce8073235c329889d0cf2076c33a83a7032200e46ca86d902f205f40e289030032037c1018057057a4a9c125877512111b6601c88d70cf2076c33a85338a66074201cc67911ae150c1468653113a19740ed86750322096407881c90386242c46a88cf13922434443869111fa1dfc3ba8019002e037c48384a90226080c315824b00ae155c2e482a1001200fc04f81250dea0c349fc8891111e125ca63916f232644d436c8038910f070c1d388870032005c06f81130406092c9a388b1050d242e0e181c90cf2235c2a1828d0ca6227433a819112261a443ba88fd0032005c06f89070952044c101862b0496155c2e482a1013e4fe41a78891111e242a47ec6910efe1dd439b88d70ca6227433a819111fa1ef4a278903010201fc2eb85d30aae223438f803e9227070c0e4867911ae150c1468191103a221c00c801701be241c089820304961724150809f27f20d3c448888912170f5424b897707a2519247ec675021623f40b64887910e21b4441832902d9242625485c90c56155c04f490781be241602582029207057c01880d9040523c64248690917721bc459c8b302bd221e1d3888310da22c42e983290102044c97280d924e2080a0aec15d110e11ec4788dce8d9b1b3445d41898bb220e40c448ff805223f62ac816e91db146c47648fb8566178a3d8cdcd0cf21ec46e2488b81b2222a478c4851ba9232e31788ca917b509c6638c9f18b632cc29188bc82bb509c6be8d6d1af605746bc48ed8a46324a1f0d4c3284e32ac663865b0a360f82475cc45196631bc9378cc69177313445d8c5891cf0e4ca5048a7939e23e4453948b1885229e23d82fb19511b36a1388e70d9a32744538c6091c3509c47048e78d9a362423d8dfc91c31b34355cc930d5630da366c38d0d991b5636a8c7491ab18dc63948cf8a36148c6e348cb8c623832464cda51ade1de46cf48bd82ea1a0245dc3930d99057624289ad02b9229e1a8881709f91ec62a388a68cf7147c33d43f98f620fe2453c5e1277d221e6c88d6d0f4e364a437c023002e057a29ec21f0a7920d6379885311b620d465b484f8cd2221a41acc79106a213c5ea839110de32ea44bc53507f617e4247483598f22ddc41a8897109e32ec45385e30de5229e45391d71945229e67d928319d90eae1d5809101ca1e0c34c87dc906b32dc63c8b77114e213c65d83b51069229e5bb8853109e229c6ff8e0f23ae33da453c84f16ee214c0e98cbb1946229c5f748b78d32421245ac51d09dd22be10e907c914f03e4334819b0f32494244bc1d310a7214c46b86f29117037c0184887871e4caa429ccb710a631e44278cbb184a0e3c437d1bd19451d9e2aa8766898342b445481f484cf0e3c2968631019e1d8443792610c1613044ce88f9129e099a437c38f138e273c4a588f904cf099c1b493f084cf033c3b0826690a7077465a86f30bc6213c63c8cb7192e32ec31887711945213e46686f290931dfc3ba803e907f0e34237483597aa4b0464b4205871a0812418c7610f9d0c961928a3090571d4c90e480d93360f5a3fec80d283d005600a87fc8f0f073c3c347a38c661a044d685308ec7029c274475784d609d41c446f399722ddc0f58c7911a632ec3ab8bef0de6471c0cd8ca28eaf0ed43ab8c2527e225c449087628eaf1d5c12c81d317aa19041da8a892916085c6c5896f0da6470c3d18ca28ec71a84415475790622fbc1d989f5184a20d461e81bf056632da2e3c66b076606fc31e8393042e362c1e987630eae25bc8e391c30336127c2e386ff0ff6095a41ac83117de0cf46514831906232ec1da81d325822f52418c1d311aa))) (q (ReplayFast.packedGroup 6 0x2ee05d802701fa01040d581a30cf2076c39180d901be00c414294270cea199412f80810ba64f1c0ae425f81760e9c01380fd008206ac0d1867903b61c8c06c80df00620a14a1386750cca36540e88377060207f4784830d0856174c0aec83904be0572186c67903b619d43328d95251e07441d68379284e4f2c0189481015a022421790f1061a097c82588390f2209a42cd430d8cf205740ed4301861222141804285a79620a4a54877f0eea21241428737085e0c1c17fc8910ba50a36296851b0a46380a0b9c153074e06440408429008e4e8c0f480a1050d040e209872d0dc61ba49c3404181fa02ec33c81db004e010408181730bee0a32179c3a70ee6185a146c5d929021a0c33c9427074e237c4418891056611b41f088a70da905ce1d381030366184433c81db004e02ec07e80410cea173c2e881730519097e470825e82e7020442f882510ea1cb49a1805302e50a3633a83a7036618442e888390c26509c39181d106ee0de41d680c1051a097c0ae428d874e07ec9d888730611040e05d867903b6009c07e804102060bcc0e4867911060a34448826b0af50bce08185d90bee009c07e80bb0cf2076c02086751b2a1c8c0a9866507c2509c36a9481114e1a0a081c67903b619d407e8027017601049e5810303920bcc040827b8ba6173c42f8623032221e4146837d19fa09ea146c3a703220a32179c67903b6009c39181530206072407e80bb00820e9c0c88047051b07a446742479aca1e120f4c0052769057636e8c808207009c0a980fd0cf2076c33a81d106f20e9c3918665024a057412380bb08260eb41bd8d95034e01040c888df119e0bfc179928f020618ac02988b1015a02242df8e288207509c33a86790c4209a42e7883903d210ac29f825f0dba3734a63810284bf197482486d882bb030413484a70e6d04961bc877b057901069e587230cea194c1468203105252a446b81530efe1dd442486650e6e05742fb8891111a494c1e8825f0f7a0104217807f0e3d01063de80f10bb21a0c4e4890d0406194c44e81910422165405f82790b6a04944288009076e00d425c90db22b201048ce425f83a23beca51415d8ca652a43ba877f0e6e4f2c424820302a620a444e87230cea06440ae8269085e1c3c1088047112a13d406040fd8cf2076c36681c3004e1c8c1d3825f1196097c33c81db0cea03f42dd85bd061a1b340e2817d004e1c8c1d3819102a6011c1c482e7119d097e07e85f70b76176433c81db0d9a05f40bf80bb004e194c14682032952235c2ca888d0ea6151c1e88683139e23e41db8c9104be37246e094cf1b85097e1da83d5236631ac12f8db2876f1a4c07383b722d123861da88bc81fb19e41d3802703b61b34391817d038a070c07e872b8e56232e0d986130fde07ec41243e187c2320245ec3bd1ae1209646f8ac106fa51d40dd47ef82fa01b402380c08e574f2c391817d0d9a03f40bf83a70322054c10880470182189c253929707120b9c8cd82870e5607a446f472b92c22254089927e8d9b036436640fd8ca652a43ba877f0e6e4f2c4248829113a064410181530422011c060929712c21c3c44a40bba7c2009a01cc6330c623272013c67903b600e43f780bb01ca33bc07e8027190224644598d950e5503f63f780bb19de19e40ed817901fa24223f7c8e10175151e3f785468e5723ac62d441f8c22156420f45338962012c24941138e6a1ce401f40bb822602ec01c85f10a651b7633a80310cca0f846ca8081278d19961e386dc8b6f155c2e84113807202ec0898533917a196c6554113817619e408981da83131a9c143416f874e06440bc817d038a070c036942f008e036433241138c9a154433a83a711be056ca2c856d10da163c2c581a30566044c0e88379014e2b020add24f0c9a15441d3817902fa01b402380d9158203be05393710b1502ee33c81db0176194c44e867503221cac3ba88ff01761cac1d3865302b603bc0af8dca81df02ec46b8679074e194c448815b03b603bc33a801901be06cc02b8533039222cc125816f05424fe20adc5f1017503be329889d074e06440bf817902fa07142db85f11206006425486c105a2359205dc67903b606241d386530366036406f806d0cea056c46b89231206057404080bb01de07420aec5d31c5621b442f88f08177036406f806d0ca6227433a8191085e02040e8837706f2057443680bb27f50576134815d10921a442cd882521e122c6215848d0f6321d42e941899162068c01c867903b619d41d3819111ae0624437828d1246240c9ed801900ae0f1c125816f050e07449e388230efe1dd4150803f27f210a41a783d10f62235c1e888cb07aa242c4bb865b1336385c6f985e10d05248e329889d0cea06440148559065218ac43684a90eea1a423d8c7b11bb924764bb899b122f0f5c6554189a8b2062483348b1834619e40ed867502fe05e40be81c51162240c00c805702de092c9ed416f8ca622741d381910b920a1c16887750aae05ba489c0110c5522c633c81db038607140be817902fe194c44e8675074e06442a8924f008e17246888805116123f6310855909624874271877d0a8900e6489803919de23f433c804503b6245c45989198566237a459c86f289e22ca48bc6750cf224560e883c711c70de407283a711be1df456080a711c61392489c8fd0cf2) (q (ReplayFast.packedGroup 6 0x1fe413d8285191a1f44179811b047e42ec81542f39fe63f647fa8c831f410a167e8811b203509ee81d908720da53c4839425f8f220e9c0c881a70c5624442548019049a057c1c481e9008a37843a987cf1a5905be3c881790d9a33bc40e891b00b2015c1db84e50ea6391c3e78de11a5905762fb800f10b619e40ae81db01574d7c05590ac82bb003c0b780e50cf217dca4081db018617640ae90ac82df19cc42d85d70ab218441d386790366076c85688d102de14bc459416f82a6199415e415b821a0af2044cfed1fe21f147f74027a15a05bc3f1935e801f009c5bf8027001e02240ad88d702e618c45b841fd85a21aec781417396e61dc45bd415b804e2db2044c02716fe19e40ed817302b600040078027074e064433a80890aa2193492785f112a618ac0fe83d91072053ca2c85cd02fa0714023925707121aec1684089804e2df4044815b004e521c1f440898cf2076c01381730cba003c9c28ba902b62e9c28f8681138e28840e485510be202244a982b304bd05ce013817316fd09ce5e18bbf17760fb42f0827a82e7056c00793e105e6009c33c817304e614fc142427382e6009c1394285a90e0fa45e18bbf17760fb413dc51f22dd09ce2ec83e916f905ce32e815b001e4f840138679175a2e9c5d4867b138a470c0b9426b86ba1bea0b9cbab0296237c1598b9882b7009c5bf867903b605cc9f085510bee009c007867912a607f441c945902b6237a12fcba9175622f45cc850d0d5107f632e938503fa529451a899b03561a020fec65d17522e845d583b920920cb20b9c0270cf22dfc0b981da835743dc5b84173804e2df45b685f7074e0ed40b981ab10c636544a9817f065218449e380811116107c0d98f9900ae092c3988286835705cc0138b6d16fa17dc33c81ab11be1ceca458971144213e440786aa8357009c5b683b50cba07f45be4173804e2df45b6867902e6097c0d54173804e2df45b6867902e6097e1da865d03fb20e42f441c9975a2ec42428b9a835717dc0d581c50bee06ac3668329074e1caa0d5c3290cea0e9c0e885d304d204941bc842b111606cc060821082e71c8c2fb83a70392070c2e981250102222c0d9817311bd0496308936a813f1b340ed408997662ebc5d88b9b175219743cb404586fa4ac2007c679001e0244022400f8cf2003c0ed407f8f021ddc01f40418b0200c2007c04119de039433c8675001e01fc927814f103a199447181d080ff01040078cef0cf207f40968908801f003c020867519de0394328819125aa1d3c0a6881d0cca07441bc9095042210bc21593cb024a4f1401f8777243a2322007ccef01ca003c0d58cef0112010433c807f01ca194401380bb290e2dfc04f812d0962097a007c6790082022403f8cef01ca194401385d90be202ec5bf809f001e241a12fc679120d027e33a867903a20eb48f3883911fa175a03fccef01ca17dc0d58cef1b2a19d42fb8e2b013e03941d3819103fa04b440e81c500fd08966b2811283fb19d448a40898082365433a8cef01ca19441d3867925aa1d3c0a6881d0cca07441bc8125212a022410841aba49e053c40e856c817718cc3178bc2808319e402080450cf2076c05d80810cf233bc03a80410356237c15992571166217ca2241ab99de039446f82b30efa231c459412f85ee1d8a05dc67903b602ec000867919de01d402083a7032207240d580571036057c097939a835702ec33c8cef00ea01040728651074e206c459881b0cea092c14388fd0f021ddc39b85d681b3129402f40bb8cf2076c33c80750082072433a8cef01ca0e9c0c885f70ada174c9e385cf1c5616942ac841f00ff3594089853280eb070c0ed40418cf2076c33a81c900a60244020405399de05343a783a70322014a020ccef0cf2076c0e483a703220104677814d0cf2076c3a78675038619940e480e50ca20e9c0c880bb000201d410892e5094a1df406c4075804e4b5433c81db0392070c05d948719de05343a786750cca01d403f81ab11be1fcc6f088911f6d06ae5c98b83170a2e2c5c385dd0f4a144ca4b40bba796076c33a8cef01ca17dc13d4053810206ac02393a2808309ac0f440278cf2076c33a804101ca009c391874f103a199496a8cef0ca24f2c02981d106f2049484a8211017610ac21793c521e21ddc25184e881770104677802701ca014c33c81db0cea1c8c3a7881d03a20de484a8211074e19940928d9525aa1944044c091017607f42fb85d30b9e4a3c39b862101121ddc273847d09d107f605686ad011208942eb921d0efa237a05dc0bb050d014e013804101224f2c33c81db0e4619d40e481ab00a50246414809083571d3c67780e50ca20e9c0c880810422011c25281e9050e1df43c08777007e10a400080d98a8a03f2029c67903b6009c39180410e9e072433a80e5103a014c96a8cef01ca0e9c0c881fd05ce09cc6b287370ba6175c2fb929880a719e40ed80270e4601043a781c9279619d4072881d19de09ec2fb80010cf2076c013872300821d3c0e493cb0cea039440e8665074e014c438887f0606218c06c4053800219e40ed86750082039401387230e9e207467786510322175c310805301fb138c8ec84e681b30df440f80bb8efa0af2020c67903b6009c020867501fa068c06183a7017617642fb948101b20576078885081b307441bb82770a49) (ReplayFast.packedGroup 6 0x18cc1c9832e8863148c0d5441f9926146c5b844118a62306a202c75d254110063ae81b887ef31cc63f87a318350fce1d893f087db19d43b68d950f2203c415743e18c66239a1ecc60319550f469e5882d007d0ee600782b482fb05f44d943ad8422080a1bdc04912090bfe43c82fe86f321e444885d0855b19cc3b6886905590dde2f79358855f196c15743139b2a05fc156c2ad06910c363cc8c388603183c9bb42eda43a5362052c55105ee0bb405242f7809e012c2c642ed80ee01ec17642e58aae0b92179d2e70b9d0bae5f180f918710b9643285e4854700a400d944f0e6508e600482391fa208bc89242398472536a146c009051a08ec1169136851b45541189124850b0d2c2e6427b8d62440212fc19524e503de07b80fb17d9093e1278031094e097a139c4010925097e018888b018108962eb88770b9d07fe23184571fb1040e20a810283f731d48eb8be883f312340278494839315442e6808526b106261da83af19e105be1d78c3082b714b42be41038cb6126c286850281fb14645cf40bf92e2106205dc5510be2254a055c67307ed027e2f888d480eb17c442f888680cf16e405540539012009a026c19527e5003e00794688083010406e8030808f43945ba40338d5a10c41434027913e092c2c1400f8cf2003c013803311a2003a019c67903b6011c00780330cf2216c03a804d0bee22341f9854501561a0c4e2899f00a6039406f893926fe0edc5b740538ce602ac2eb86210c2219e42a283f326be1e4485680f1113e0e9c0c8806701fa21340ad8595076e2ee45db8bb50cb61042026c85b00a6013203ac0470066003c33c85d900a6521a023c00f11a219e40ed800f10b600cc44f83a7032219e446683cb02f21b340be935f00ea17642fb85bb111a22441f985450d06271c4e78a2111f2027c48d80bb02a6011c1c481e9008a391c2188de1076e2e1a05dc5bb02fe05e400380bf0391027e00780751122220c44685bb0bee17640bf86cd02f2216c0198679013e184c4ed87ef276633bc1f98683139e23e44e38a210cf215149af83cb119a227c1d38191039202ec20580bf815a0edc1ea91b3174502ee35880be80eb003c42d935f02f20f2c4668673113e06440c48075020602ec38a84b108d2478c17582e5112902ee0198b6d001e23345be885b26be19cc1e5818900ea040c33c816f0f2202ec0be817f0d9a05e444f83a7032207fc112872109ca1d4c9508a25037227ec1d787cd174901d601980bb001e4d7c0be86cd02f219cc44f81910cf2521c1f98545123626cc7f58683204e460403a81a712c2271c3f780fd1442054c02c81c904e645bc9508443097a2ed20c4c03316da003c4668b7d10b64d7c677879103560e4c5b88a1b16f502fe35a86b305a24312019c00f0cf200cc013c02d0be2216c33985510b9a02140c8889f0c9a18ac9f0924f074e23340fc8429013e053c02f80471116129405f84a703b6009c10089550b160624189409f874e027c0d941f98ce615442e680850322227c326862b07b226cc0a7876d26be06020aec65f1251019e33981b30c2240dc05585d68067003c466803280bb40b47fa811b211100ce33c81db00ba003c42d8673074e4d7c19488d100660134366817f02fa26cc71585cd12c218440e187ef03660f2c44f83a70322054c168929d0711013605585d28067003c468885b00ba0ca49af83cb0ce6227c1d381910cf2014c366817f02de040c0338cef03660a3430981c30fde00cc396840508d2013444a815d106e201486181fa82bb4f2c17892b8809b06441af871527960bc43ff403390b64d7c38a85c102fe10ec4688329079619cc44f8033111e220423b815d0ff209ec14282f3023640ac816901d19064042019c0330876096424b804d0012193c953874727a61e1412586c90d6a1b9c1c482d105a607e449b928d24d2277c15193a504be427c93a919284bf159412f42a3a25a45c411894f484bf46548b784ed2135019e007885b26be19cc02e83cb0cf2014c081871502de05f436688d10652227c1d3819100ce08948be84b100b2285c44a82e523c50896468885b06524d7c1e5889f03fe1ce423b815d0d824f2c3c2855b254d07fe24b804b008e057c94b838905d62252033c679001e0174029816f0d9a10ec468885b06524d7c2cb84ab103a0ffc0e1804b00ae139424b8e47111e22041f894170012019c7f99087023640aa033c1ff228e45d489680671fb107fe36d85650bcd040e0bf86cd06520e9c0c885cd12c218440d981c30fde054c081416f82fe1b34468885b06524d7c1e58673113e0e9c0c885430ca233bc40e874f0206170438a88c90c564cb42628208820738ac29982d10449014e468885b06524d7c1e58673074e04942e885d3215a155c38a842b111606cc02985430d46057402c86650205057624b8739039e0af2029c3a7024a06cc2e885570ba6014c03f856080bb19e40ed85f7001e234402e852d0a524ad202ec6790bee003c468854511220574366888d10b64d7c2dd85d9074e1a0c4e489fb02de01743969129254d01762ec8683139227ec33c85f7001e23442a2885b1122220c0ae888d0b7616cc0e180ad00b907ee35d86c1265901769af816f02f205fc36683cb0ce6227c1db805d04be0a8c046405d8d9a4d7c3c88179074e06cc30987ef00ba07ec0ff82bd039e))))) (q (q (q (ReplayFast.packedGroup 6 0xc6604888cd185233143c68ca685c3235c5be8c4311a2331c23d8ca883d718d433e40ed85c20e4c31988a50cf203b462b8b7b188209ac17d83b103d641e44b889770cb2142c25e85291442266c85b8c9b191a0cdc2ec86fd195d03b6452867911a20f5c6178b67188a09ac0f580ed0632273a076c65d0c6618dc9088681066e30dc2ec85df0a1630ec61a8b8901da2f221ebc3d716d213c491789ce89e319e4452826b03d60d744688b7f0c66484419b85d9290a2dd439d882f29c622521ebc3b10c660bec4bb899b07ae313c278880f07b20ad229fc7410ff90b861708b7b18820bec4bb84fd933618cc1eb8ca685c323441708c3116d631bc23d8c6285c3234417084fd075e0e4c83544fd96ce18cc1eb8c3884af19741d783930c660db497684fd28221b4c4b789770e82470c4cd94a507ae1fec421825685c30ebc17083550a7e158427883e9101e17642a38bf88ac312c42abc84529bd151e1a783f312de470ca5288391c5114fe3198b7f123a0bea170c39325da25bc4bb91c313360b840e684b105690b86319891716fd0976161839512e209744ab82e084bb22644b7897112c6288412e4533846e4142297c753169514962729291080e1c2211fc23f1f7a447411b90f28a2307fc288423f847e08c411e8fca847f45041179004846714941198235047e3f22119d13f046640020ffc52f03fe0c32297c45108ba117c7ee4525a2c23f5411b912a8a433fb494f844b1fc11446a608fea89af0164207441f9ff2467c11b913c878b02140c142eba252107a131c39306a2098c26b42b9876a4752113c3c5289907961e28e9b0572089c93e41e383c607944b140f781ee0baa281c6630cce328a263c399073e2f2a24dcc63108a328a23ec47d06aa2ff223ecbff06ae311a218cbcd06aa2f1a141c39f05050f360e98bdc84cb30441aa8c6c828f099446e814684cb11f463d8c99028e0acc6138431181a0e3c4688cc1076a0d5c0f883cd12e2252c5bc826511ae32fa23ecc99028e30fc4688cc116f21e9c652443198aa02f45bc4147886232f40a38c7b16f202f462a838d119a1954660446d871a510a218c8d9028d07ee0fd8b6c883f1cb4143441d99022f743638b7e8777103c00c801700210c368b8918d08b23fb20ccc199061a31121d9d4ad016a0eea145cbcf037f31dc0a18c4883331e743cd8caa828f06640a388d3197d051e0cc81bf076632f464c841f194a2de420e8a1f238e32f41c9814705162fc442e9360883f18f43ae851118d10ece4698198804f06441d38026856f074c5ec41bf8332234c63d40cf819e31ca0ccc41f033233046408c9f198a331c0df83b303a62fda0ccc41f056e066465f843103a62fd2218cb7d055f475c6544199856e107c0cc82af18f648f45b691d718e90abe15782b7883e326c65e8b7b056e074c5f942b7998631f454982b70b8d107e20f8c9f17ba331466391e116fd107e236841f193a31fc5ed83b525822df220fc2af083e31ca157c39308620aba236cc9b18fa2f641da92c116f510c63ae863d076a085a20fcb6d23c22f3a20eccbd197e03d463d441b8db6131a202c41b083a00520b3c85d26be059c38b82c503260f1444f91e285d30d7417443f9842206ca1ecc3a103260f0c1ae82c508da4fd41818d6519fa07a403883d887ef07d433243ad8032005c06f83ac82a7054c9d943ed9122223c7db436b858a0f0c0c985c9049a0e846b2836a87b31f4c3d743b984be057a1b5c35d105233f49fa807103ea0ae21b2c89b09361e6445f830f0a02168c1b5896485f3208c04d418b8cb2196c70d40ab831602ac4668038815702ac639800f183e0e3c5b8818b07720be464d852d29da2fac649865b05560ebc2978c6085f3062c1fc83b8831702ac6398c9f001e307c1c7818b19360abe8de8c92831702ac64f88d7015631cc64e841f07c1040e1da83af1b7102ae21880ab23a2040c0c582af06ca196c17c89c5139e267c47c83ed07b2099c23e93f087b3140c5b5436596e6099c65342af820602ac3188c750cb60be44e3899718fa2db43b093388317040c05586310316180c5bf82671989062e08180ab18ea196c17c89c913f6320463e87991061040e055800f23a218c46148c21236a27144e391c3133e28840818c2d183610144668c2a82071e646d882af1c4a3062067cc7516da062c63f40ab91a202ac31880cf02060e3c1ec865b0c0614946374103819e02ac0078b65183230b431b89cf11f247a45fc40cf801e148446b83f68157474431883b91b2a02ac07880cf02060f6432d82f913922434301933116fd040e0bf800f078e18c45b28c2d184218dc44d865d294e126c4e28839133e040c2a4896706ca5282067d1d11b2a03c41dc80ab001e2db46408c1b0c6e033c425452f9b2a070c434852e8a6352748da4525875e41c2081c67503a2175c07881028a43196c32e8dd68a3f0e4ca7e450d8f463042281c3af27e113e6026803089eb1e94289904a89db1fec3f584d880e701cc44a44e98eba1d846ac42f385e6173225ec5210a462dea0cac1951c210cb6318877885f318c4196419d8cb20672157c50d055d019e2dd806683d30be40f440458742011219bc5db066d12e632d876e84e30df4138418987660622258c00f106901ce3768072833b18bc0ce439b8086263218ac39b062911f61d78c6a865f) (q (ReplayFast.packedGroup 6 0x4cc15881610f662d3c25481a706fd06761c583d504ca0e4c1f0859907a5056616981e50326035412c801f0156090c45288cd105205641d68691052a1d4c13f80090b1a080c31785db05ae152c09d89c5138e273c0ce91c3004a23e436d838b0ae20f543378935140e20643fd94a503b3304c1aa8c6e82b3336c34089c5139e470c47c838b07aa10c41c894ab29421662081c01f035603440558243032651a408183a300720c6c3408211138e273c1c983e1144223e41e988ad075e06ec7d982148207007c055824303560344a348835113a0e9441492fd0d2223343a9858d0c5e176c2cd82d681a30b4c0f2824b003e06ac0ec88d102b2040c1ae80d0842b31842748c6a842332746618b7d04ce30aa0ecc2d303ca092c15f41bb985a327c3d18cc682b302ac16988350f86056446b8039022e03b20acd4af17f2304c3018c00822f196434089cf11f227148e1838b23d2180c6374103803e02ac16981e5106a23443e1880f1052040c15980ec820702ac41a865900721a044e38a21297a331c3018c7e81db2d946158c1b01da30b2068c1d9003e02ac16981e5106a196446883c7032619e41be8373070a092c12881dd11ae159401c8681138a271c4e791c3129623e42c1838b071e0f541e993e304ca1d9408140918a1a3012047c4492311007e16981e501220acc46b88d1078e51a41d184f10e9e20d420e87f70fe61f8c3f6801f069e224444280d1022e056405680a30b86088c4ea807b03a20ac4246843306fa2694047830882b3224416981e5083a1d3c27883c702b2000410881bb0216043414d821484234c74a0086b1040e3eda0ddc2d303ca22a420e815910f2221444884f1106a1d3c0dd89a507da0a040418465042208f48d091890b52437a108cfff1f5616a47f141bba95a323c64883e918e105664488497092a2694a0083ec822f19e40a494770632176c1c982b918c9034632c86790bba056433f89cf11f20f54600401f81221fb43f187f705a60794a34841d0e9e13c415983c70802007c2e1822303a20ac40688432803f0b4c0f294690e9e024415984010fda1f8c3f987f7083a13c446883c70cf2007c08b81bb112a12f410393c5060e4f3427241bb91521d3c32883a3105a20848ed87dd040e1a142b6803e822f22a424a8497280226941fe82b1037615ec1088821085a045a00fc74f080222a420e84f10746220c3008327003e0884248830127ca1992110c3c7032626941fe857b05624e8c2f5822081a30df406843398c220ce220ec2c5078e064c1d187a906b6075a200c3a302160434108840083b30df41b993f4829b20b4410886d0ac1024616981e50cf202440ec814d03b907660ec81dd03861d3c260414d8f5220a446f409185a607941e381930cf207741d184f10e9e0afc125809101ca33bc9d181e911be05349538677004e199403f8133083a1ed442c8dbd0e3d166e4e289cf238623e41c5858327e2180c2ccc3af18dd16366578c77196613bc650458398320734616438b87163202034c0db0e9e0acc14a80690fb215b22b2c2c5074650542b241ab91da06aa2c0d0d50b5246022becb8903b90b1e1e383a30e9e503c13882c702da199409982b08adb068c06881bb27be094a2b2c2112819158e3a781dc8ac3073c9af4547894a1cca20ec085083913c61e387230e9e05b44548732897b1ad4358886a82034ca40ab8aac81ef03dc08044818d9e2df223fd393060d0c6e63e8c1b18fe53ac2968b6c85e70c6c179446f8c6618bc65841e5a3a200f60f2803d18650b4640582d083cb00f40f28c4882cf14b40b34435882e460220ec73f24864d7a200c25328190dae8f28f7f018620aa149c51b01f6141a107c0f10e6507961b5867703ca00f41078c5c83cb0d7442e81e4841f00f41b588d1119a31d4600820f16da31fc63e879d05250fce5d58dd31baa1afc6ad43d7838647d20b7c16f19190ea61ec838b839a31721b5c03d06d62db423d8c8086d700f463a43198bb632ca18ac6d30ed50b868fa8151026a10d2147c24d212905be2fe86fc82cf146c6d140ed876a18cc1f483e10bb6148c076415b90ae50c2076c3930cb20f4c6c581b912de470c36994df118620ec352403d81da00f40ad8c2f02ce12c4048836b0cb230dc6189261138a470c0e688cd1889059e60a88cd071e31148de8c3882b700f407687c302ce056c5b4809116e212f4318847f119a2dfa0adc03d119a00f40b383a901da05bc62d848102b618bc3a9906718a105be1b18cab0902056c31687532951059e01e80ed119a059c5bf8b650cba0e3c237416782ce0a3c62d41679052059c0b782438cb220d20b7c3a502de1d4c41985990d22336c240841d193d05be1d8815b185a0e3c1218563062a0aac0618bdd0c5e4ca4659416790520e941b180ab119a16643a9815b195500f60768679007a2d9c5b48b7d076218cc17d94d1080225dc5b28b71133612c419b92dd16e900f607687c30a5a00f46218c2f096631141708c150962059c0b7907885c312cc622863329a21afc34783af0cb20d3c6188729106900f61d883630a5a00f42589079195100f61b18c2106c60fcc4b88a21007a32a2147c52d0cba1204147846f0c5e1d4c1c5838f20ce354a076c0ed05c2315c6208cc307620c6464d80ab097a18c441a8659119a41c4662838f294e30a4422836b18d5) (ReplayFast.packedGroup 6 0x176447c85731129034e0828025119a034c66140a9a3a22334012846f015220d442d835901a6310c6548531069e0d441898c6c81a70d8c65440a9919a32c401285db022d007641a885b254a17c41ac81c9094612944b087150039003e468800f249e12c432c91d10cee00941c68679029218cc0548cef01ca0fc434089c7139e288447c88ab115a1064407875328960b4425184a5080e0fec2bf84c301a64d7c0be8027059608220becc390f7630d438a8186815312c4319865904221a044e788f902fa02a4607417d8f2e0f541ab8c048293041400784b10cb24744466802505a6330c296814919520d8c621816103750526661852d00721a044e788f904a1003e46891d1096219640078175033e00940a48633071a0b4c657852d0d021e244e4817d1875067e64a8797195d0526258817516e9003e468800f020a23340a4802482fb27ec1324149a8ee330c08bc30506ae3042082c8cd16f900960c8889f23a219dc012885b06b202ac08292a5005a17c42528961080605f2082c8cd004a2344007811728fa04141108485144e203463a402591a231f401288350cb2474446682d3063605240b0819f0a5a06ec11082f58d7e306a175c16105a2068c17a92bf0c421514a374221919a31fa0ddc3cb0cee064444f83a719de092c013924f029e05b42608d1103ce08249af875309b61e44a6c85d907dd067e0a491d1119a20d432c831b0f8600945d8811717560e64677924f0a3242cc0a7816d0ea613041044149919a20d432c87c302920fcc08b851b18fe53ac60d4149a3a2233441a865906361f0c012867901ca05242968c7f0c660e6434090b3138a271c3a9899f1442512c45584990946203c168840701a64d7c3c88c75044230ca0a4c7c30cb219e45d88b99175618cc1cc879d0a3246d485989c5138e1d4c4cf8a21289622ac24c880f0a020b4420b8316804b20d4466867902920094468819e804b4744466947d0cb219fc4e489fb063219dc16987c3063614b401281bb04cb0f2c44f83a719de0394125825f02be015c14387530f021ddc3e780d326c100963e180250377099408240258cb20c6c328852d28fa19fc4e489fb121a27144cf819105a6227c67780e5027600941cc81752166373c6bd875301f60bac3ce850703761f02012c52d28fa196433f89c913f624344e38025138a267c44f8ddb1baa35f42a5857107d60baa18dcc730f2e31fa18ccbb102ea2eb218bc3fb174d083e06180e101b6083c0914307803e305c62c8c570972313a165c2cb07ed0bf65bd84b916e50bae3ce856704421f3c06184990ea6487431542e1803e2da211bcfb70b423e948588237214d0b5e39d85370d6e0fec2fe8767091a01ec1ef909301b22522168d44b0d3617f490742c7a11242042ce9074857301dc0c1429382863282147c33d19550a0662b84b318b109fe2598c6a84e331dc132c17518fd09460548c1084930e343c442438cee089a0c3c5df030d0536422814c8233190408c42218cb60a4a10ac93905d508461f2814683ff17640ff4203800a1d5a0d5c1ab028d00e601c814683cf04dc16841cd81ba0a3a0e3c66b0f2906ee26786048087010c20d41a7a2f242842b791a2833f37646f1817582ea0cda0cec81728f1062e1b881b2820b376c0828d5c83130ef427a41878a2610d20b3c3692689058643681ad26bd045e5ca811717610576324858f0b221554204866481fb059c07e4159a1ba46542cf918682af007c6ab84ba82a707348dc84ae81fb03f45ce415199a633940e68ce6829b0c940e64133873a079a08cc39f1242288490a819e822f2ebc25c8baa820b376425c8dce820306241e940f98a3603e40ae40eda76e0ac2075c2fd062d007e00f91d081a3104463940cf89362302048c96109c501a634287b680a30a8410e8792803f014416981e5003e01a4258865905660f9433c8091069e07743269329018609fca5480390d02271c4e7899711f20f546398c7d18ea31fc3ae82488123007c028882f020251a2034c051003e19e496e405185a60afc3e188d111ae01a4055803900a20d7437980ed0cb206ac08b809080a301a400f882f0cf207749948b8900a20b4c0f280690156007c41783c728d21934994815701d604641834069803e0b4c0f286790ac6034433c82d303ca007c15f8069078e033c0e881dd0c32224473f40cf857e0b4c0f2801f0cf20f1c417806906ba158c067810505c2061c0418133134a101ca3481571cfe51ac2a9809b056104ce30f8590820b19e416981e5003e0afc44880698afa20bc0828563019e05b403441058c9215540a882e1020a164a034c649105e0f1c03481d10c3e186423f4069878e20bc2b1920100d22694082857b05c200c404187e3056101a61e38649032607741d1932902ae09c49d181c70b2601a416386210fca138208cc9a5026504164d2857f060d02d6a5683b3016a041408c4133896e164a081c65d031503461eb816c819f20bc1e381930cea17c43a282e1000205b42a392a4803f007c055824305a607940d580d10f86234415988d7037620d401c80ed0c06033a068c01f03560344055824303260b4c0f286790a86040c06a84b102b200e434089c51392273c8e189fb11f251a40ce8133069e4f241ea879118e631f41f38c7e82670f1c0c9814d113e2534013867701aa054c0b686652402))) (q (ReplayFast.packedGroup 6 0xd44a08879112ee266c8e386f301560b0c1da802b1136007434086830c1211bc2ec89630aa20b5c1208ca903362fd41e3867528b217349ad9354801f00f40698149073218cc01580250152197401e801d0d02271c51088ab090a203c00784b10de602ac0688651032231dc5f49407277619d4000814f02aa4a9433284a500d90346319865d0d0227143e1889b003a0a240c783bf01f2078c0e38c20801f27148e18039001e0e2a01cc025015200f401c80d101e618cc213851b0a5204cc37988630ed22fb433a817f190a0ddc0824133807a02a401c80d101e618cc21385290a36148c01587c302ea04cc65082d7190904ce31983b50cba00741448a79183e4fc4a3c81b929be25bc40a88130eb221048e187f109fe230a079c0a9076a009432e8c2b27e225bc4bb91c72386266c24f8481004a00f405488390cba1a04341846f0bb203cc3798ca90336149c5fa40f3804a00f40548637193a00ac1a2813281a300f406880d38a3631d2068c039183629bc01e802501a21bcc0a483990c6600ac3e180a90cba00741448681038e271c5f48a211b2a22ac242810d0216203c2568c7681a300f406885230a5231cc015802501a60b5c63840d18072052431980a90cba1a044e38a2101a2009400f800f1836034c600820b03e203ca01cc01d056600ae01280a9007a0074144802b007205ac0c3835102e6330c5498256830f09fc63640398152009401e865d007200ac63e803d096202a432e800f0a5a05243198681138a05f68e1838a8293009463f402b804a02a4015814902d505ce054838d004a46f42598ca882d7007c140414987e200ac01280a902920f846614149871a02a401291bd07c232a2015c03d01521974012802b0071040e1578bf4807331fc17a8c7c8057007c624802b19de039401e84b1003a0f0401280a90cba19e40698c7f18fa076c927814f073214b40b690b311521d4c0fa861b289500ae01280a90cba007c01c82110d02271c5108103084e316462b80f51899009646b801d02e6235c01e8211029202a400f80250c62313464d945b1925009632e801f0d02273c47c802518ae1dc46274025876a00940158c0e8293235c00e8173020731f4108803d015620d4054865d18e631d431881490c6d02a600f803d001e316c0818cc7015232ac0b586c48207235c081801d02e723ec15f416b939e23e40b54103801e32040078c9f0c6200f405581030a461a044e788f9003e05be62d816b87aa055e1ab8c12829327144e391c3133e0d9208bc3510ddd034e00f8271189100f60078b7f16da0ed401e8b7d0c66034c2588b7716ca02aca688b7b16e6045c16b8b6f0a260f8208bc633001e2dfc170819d16e9034e01e8b7d0c66003c5bf8b6d076a1974170859701a62dd408b8b6529a22dec5b18357065e0db4a42876505ae2dc208bcb6d001e2dfc01e8b7d0c6600741598172807b003c5bf8b6d007a2d9446b8b7b01fb4a0c5b940d3801e2dfc17083b5071a034a01ecb6d05c2003c5bf801d056623ec5b882110c62109a00ed1d1003a00f40078c4518722d9c619851b071a46f462088d707c2310a069c62f0cba1af2012c65d076a15aa00ec01d01a60ef432e91d1007a0b4c07e847b18ea2f4c0128635072e46dc0f594ab0a9e324c61085d90a5204ec149877d08f2321207ec01d01a6474401e8b6d022e2dcc5af87a50d0d007606980fd08f619748e8803d05a6052463a838d004a00744b88a2102ae328446b8ca90c6622ac45683e1101e1d4c28585290f5a32120abc48511ae32a20a4c0d301fa11ec32e91d1007a31d40d58c930c620922099c2d7191d04160ce8ca081fb045c31980d323a200f407e8105026605d40a480e50efa2dcc5ba88c703122dba0a4c0d316da2dcc1968b70826712c4082411781fa235c5be410596ca2db43c68b7281fb034c32e91d1007a2db441f8b7a81a7474401e80fd073202a4319800f16fe034c65540fd801e331c5bf8cab01520d8c46b8cc481a7196c1d884248153003c6404025994e20fc627401d871a1062007c8d1003e003c62b9469119a003c18380a9001e007401288cd096219e432c80d303b6313c07e8c5920f21b141d789c9188e27ec08b826481a7316428f8c4c8153003c5b44025801e312200ec1e5001f003ca344015908e05ac00a400f91a2474433b8191113e034c326800f106a216c0558551254a00b42f8835912221c9c2e6400f81a6474400780250152007431988cd071a19e432c8105185227d464d8133188205841f890790d020ebc4e38c6b1442217412192f9115a073c3a9840705d504ce61489f51936196431982fb0762055c4b890790bbe2884285816e820b034c8e8800f004a02a400e8633071a14b43cb86bf05561e2460f83af182a045c60c40d3a3a2003c054801d01a620d41ac8791020a04cc657848509fa289a099c6330a5a04ca082cc23090a289c4cd86c51841034e32c817518461afc65740a9803a003c17e8b64803b041400791d1119a19dc0128191113e30ac6618267193a02a400e810523a2003c01288cd198602a46158267193a194429683cb071a0644169889f0cb2034c6218161022e31b416183af06a212bc155830512de181c30485d90bbe258c647824107f64afc2c581e7034a0e2208bc1610cf2217412192f90f22073c20382eb0ea61b7c3e783ef13fe) (q (ReplayFast.packedGroup 6 0x5160c881e881f31f5407c41258dc6079a07ac8d90409031e1d78262817b190414140b788fa0924600402d91a600b2055c45102fd019e6ec8c571bc64f4466b402d83b6019c19380bb06be0c9c03381b901760bac339885b0be215442e681c906b226cc38a83290796064c0a788d1031e4d64466889f015600b491a81ad0402220440292f30a860abc9c8874d22aa425c8ad915304060a3481c86f9028a451a055c5f10aa2173438a81c9015608042c38910815726cc0c785f1029e2254a03855b08ee4a0497993fd047203d2033c1b9029e076c468818f06b21e441e588cd064e216c44f81dd00ce42b46ca82eb07aa25c44ba8a21121a27ec055851d0fa21f3c39080bd06be05e46ca81dd0326053c05b81a525de012c17985450bee225415e8805275502f610786cd018d02de0ee818f016e0e9c05e875f030d02de3a9814f03ba06cc3288543018e0c14179406783ba076c1e5835903720c9c42d81c3024a019c1a782eb27f20ab41a381eb016e062a033c1db038603c40dc814f11a2063c1ac8791119a0c9c42d83d512de25c44ba899f144227ec055851d11ee1f4439080670ba61054112c5090c161412033c8d1112217dc033817f0a8a0942092c67310b6184409282250bee019a015c2eb0356071c0dd819f102e00aa193c8d304090c766f08174850b4d642a88284863721542db431791ca04b42ff8327010a1a6424b805900620c6c85c82d50c8e074c97d83190cda0c5c44a431b91ca0c9c042812d0bfe1a6424b805900620c6c2c4831d11290c9e2ff83258d32023a18ec01900421e3c0e98318863723942ff92790d3240fc0474319825a060443192fa862f20b40cb84290b820f4407984a70c550c4e02d907b07e90c3699481d483d30e8c0f481b285e7508c1798dd120190c1e2a889610c550c1603b894526864a9a181c6250c424fec2e0834c85fb1c7438880e6807b00f424b817e85eb001405786ad09864a92138c7f3011d0946128827122950bce08f811d1f150bbe0ce88530356054c0cf42ab855606e2175c19f06a206aa047c495011e05fa073c49101ce05fa05ac0b502fd0b4610281ab03720e3446b82d1119a0672168c18f237a0522165c3a307f109c62308449229d06863248641073e2484510828303423dfc310852e82ff31c413888d302fd09c6648817f05a20ed413882ca85c3102403642cb97a21d0c4b791c3061e3212138c0d302fe0bbc1d582cb05c2475c1388d5e85c30bac0bf83ab05c233aa165c17f07560b2c5cb42ef96de0bbc1758cf523ae37c2177c393237a3212175c1d302fd0b869418cf285974a0c5db4271a50632120a6cfcd0b423e9a082c40f29fe1032046c541020a02340a684210662020ca0d871d0e361c5c04782710cea17342a4855102fe074c0e18c5f192231c45b78bd1190e32141d7818d0c760b2c168c8dd19190b2e333889b0f320c3c28e8a2f230a421427d896484e3060409a85cd0cda05fa082c0ad27ae108498c408d829a0cc40828673010602341798135030109761fe80d2820b053433981050a81053643e814d0662020c9fe82ef26be4b4a0a6c42104e2125412e8331041a05941a78c8918be053464842c9879213aa138c3310b850976210833108760c740474257814602b403d848c805b1544339885b005a17c444a85cd0b2211a41a5408f84ae097404782711fc50b0e5ef847318250abe3c580c722ad0aae0d5835702e90a8e4aa828685134bdc14491650f96458a144d2f705121f248b042898f8e4bda017ccc51882329c0178bf285030e8416488210605099e3c0826684ff09fc7ce9063045e416213fc27f1f2e08c47ca427f847a14ca138c25d088e3fda133c3fd2615099600494b128823f0a12ec257011e11742228fe4811f118422f808e84af148494f8463089a460a128c4491699092623e930d1891091e2d79150848b31fc624881718ed08861b7824481cf08841db80e708e9090e04288e884430edc1108455087a3f92110cfdd089245b210cc27d048d08461da860c841715442ac815e8313063c4dd8188840b00940a741ff8d625012034d24d00d107ae1e18d95054622ea0f3c483009e4f120f2c5690735003e0078352818f003c06341e3801e2fc20e3c00f184d07060078c3e8377003c65641b9801e31ea0d5c00f18a9067e0078c68833b003c660418f801e32f20c4c00f17ad061e0078cbe82ff003c6454175801e30320a7c00f16f105260078ca4828f051c0a4814f046243342cf914e82e73b447b1859f1e8d05ae9bd842b091903d60078d4d1a42353c69c946301e9053e891859f216905268ae8231224d051e87c90a921e904ce1da84be820b219c76240f98dbe26a2079c8a1114600fa069c00f028d02f600780bc81a3003c6d588ef1c5902f66aa8d6b090a359a055c00f1c3e38546d040a989a624e201ec51103fe00f4186845522ed00f623094948073003ca2a402b875e0e641e781c10c120972012c00f0179007e3de92f4801f003ca34401d878e07d410f907d04320d32007c01d007a007c05480250056003c62c863318920acc60b86030a36313a007c02b0f8602a401e801d0072003c05586330566034428d801d0512318c53f835104ad034632e86810c06273c1028c1881570094240800f0152197401c802518da12bc4b791c3093e20e401e8153071a) (ReplayFast.packedGroup 6 0xa840b6893f288e17ac01f83d512e228840688e19042220e438f801d08ce1aaa0bdc3c70cea17dc399806d0cca4d4c0ca84cb0079053e0698149057e0b5c0ba400f81a6074c328817702ea05240bd81b306e20dbc00787ed057d003e4808433067213941ff82b5001e070c09c816c801f053c0e881f50d1a003a0bdc149057e034c0ba817b07f60ffc977815f034a05240bb86510fda10cc2738627056a0f1c12f829b03a1003e007835f05e501c6038834c82f705dc06984e50fda0afc0a4c1d3029105d60e9817502930b440dc818700be007c46f82b303821f6c0a4417581a6074c0a781770b0a05d40048337029105d60e9817503e206aa0bac1d302e905de3fb81d30a8a074c1be82d100be237a0b7c6451201059e09e920c82cb1c1c1b9416182c245bc7ec828322d105860b0817f041e46020b0cfe103d23faa0aed3fb04b502fe26b930100431ac405f802124ad055e2e68875011d050e43a828482833d440c58f608277050409d8327060a3f4a0a0d1471fa20d148aa413b9f9e062c8a441238d3200f2085c5ff091d040e8588fad045e42fa07dd2c500c103d633694010c9e03a2065c0cb22f206b48bd40cb868a05fc8cf40c7864e0abc8bc40bf8d66101c25440bd91f6034a05dc32d16e501ae251806a805f009401780bd198500be6538b7b18fa02ec635802f1526063c06984ab03a62f640638667076a25bc4b891c31242288424f88c3107a1bfc3cf80be818f522c63e40bb98fa0ed4017818f018e09ac05d81d318ae32bc2368bd8818f00bc653866718fa0ed40c78a9301a612ac65b80bd19862deca4594df12de25c4420883b2386248451088c30f3e0adc05fc4391efe1a8418a40bd91b2063a017c02511722fcc6538c7d01a600bc5bd81d50336213c8e38c2912de23eca458cc280bf22e4012402b84960f044c483b8804f040c5be4025803e234c0ed801f11a6007c01288d101a600ac466818702920f440a7851d037208141c981ab00be03c485681dd004e33bc1d380e5058250bc09d935f02ea1e441ab83d512e225d44ab89fb05be07bc3e7405f804a034c0a78205035600ac0dc88cd030e05d41ab83d511ee243c4b883630186288424281bb0bfa0fec0b094d905da154c3bb87810f0d009646888d301a6053c0a481c101f600b44298661119a061c0c7851d0f3a06e401282fb076206c40d5896f12ea085c6c5899f121a1d4c40b850702461e840dd402b8056234c0e3402b91a623440a788cd030e08140d5818f0ebe06e4015879100be1f3c28e814880bf063c3af839513f227fc4a58a2111f249b41e983d505b2059a015c0d3029e06e44668187031e1d7c0c48205035619dc1e583db044e4d7c0cf802b05d620e443680c707060c8c19082410382059410682b10216043402f815c803f06740a1828f17ee06741e68c8116fe0f5c66280bf18b6007c078828f17ee034c0ce864527a232cc2fd80f512de25c44ba899f124228840a081a1017a27ec28585350aaa0dac47b840902da032a07acc8102de02fe640819d03b20a3c5fb81d317ba0e4407a8cc70326055c61680d50742311417480be82af03d4663819d051e2fdc0e98bdd16fe26ec46e8cc481972dfc1968c45003e03c4655819923620ab4112401f83b232041eb8cc507ca331c0ce80d307c214d40658b7f051e2fdc3388193078607440e9817b02ee2f744dd8c2d0082038c1ff9229003e189c4c4815687cb23640ce43e1819632041f0815782ae316a1f0c001033a050c0ec828f17ee06740e98bdd16fe0f5c6628193137630b44c482bc83b332040ec80ca803f31146628b7f003e32aa065c19d0196050e46c8cc6819732045bf819d051e2fdc06980cb185a074c5ee83d7198a0f544b88a2112421a5c34c81a123ca4f3c7bf8cab1966050c06187530a3a046462d91531ea60af4885864a87af23740ce40cb99022dfc12c819d051e2fdc0e983d517ba25c4065892123ca331c46d82be851f06d40ea83e5198e0a3c66281b507c230b45bf819d01a623ec65580f70a3a0f5a1f2c3e519010a3e1f08c2d051e0acc622428f9902067446d828e87cb32ac33486c316fd0f861f08c80851f0a3c66343e196fe213c65543d78f8604543de8199116d0f46159818e879f2fb45f48be125062fda1e4c49b1955050e659814317b90efe196832f16e50ef646c82d084030fec2fe82010c921cba1dbc66d0bea53121d9ccef01a505660ac85810b42167486943af875e0ecc2d085a920ed0ece8239042875f41fc846859f209d0eb632581d4875703940ea43a5878e19c457f439f9f1e05e47c8439da04e3e340d6902887333a5c0734397918a459a1c7c07b036d0e1633692a486fb14dc069437380de0c7c9f7436d834650721b4c01727890d9628e88f6848f13dc123914d0b52457a123c59f048d095e12b803c83e307c40e34363812a05d21acc43701cd07be3a981ef254d0d5629a909286a7168480940138c86004a1a8c43b0e4905fe22c817e868b116c0bf433d88ae05fa04ac09502fd024e049817e866f145c0bf432f8a2a05fa196c52b02fd0c9e22a817e860b114c0bf42af88be05fa156c44f02fd0a0e226817e84c7112c0bf4251889205fa124c44702fd08e6222817e841f110c0bf41eb888205fa0f4c43f02fd079e21e817e835b118c0bf418b88c205fa0bcc45d02fd)))) (q (q (ReplayFast.packedGroup 6 0x34202bc503061e033a029c2c901a10146068866d0285010606886450e1601a2019c10f01a100ae35893c4804f0ecc0688647074e01e49fb8041004e092c015835f00a617fc019889300a1014e06883a70496064404c821f03a6504c07980050322092c1e083a710460acc143807f012e1ba407c402b81a2074c020807925f6191c1d393f7004e092c0c8807d016e0f04411821f0056014c19f825f11160a8402b82870d32050202bc0d10c8e064402b803f0e92093c0aa855d0d1618aa02bc6df0dce2252029c38101e60d1c43a800104ba014a015c0d1004e01f405b821f0782074c020807925f6191c1d393f7049617ec2ff803300560e0406683468057034401380411d2e191c1d3807927ee092c0c8802b01be015c14386950fd2039a03ec0d10c8e0e9c03c93f70082009c125807d0bf617fc0198e97010e020c781869505f9021e78b8e49041e3c52041c0d10782191c1d3807927ee009c125819104be00ac4458057050e1a543f4813a80fb03440e9804100f24bec1d38835004e092c0c8887d048e1c6c781833f1e2e3c6c2cf8ec880f303440208835004e021c10e808300f20d7c05b83b310de17ec123887502e901061d980d1004e010400b8087010621bc10585ed01d10106068807d004e092c44582b3054217d4048815f00822364077409181a206441d3802700fa222c14f866d012217d4125815500ae0a1c05e926b0b92188c45080f50ba21734a2e8331013a225205ec24b050e07f4166821f00fe034a048c71b10c63c0a03ec02700461564096807d1e06218c068866d0bea174203ec0d10cda1c6c38e85d680a721f403e40518d2a0e62013c0d10122014c05e805103a6034c01282b301ca00bc34c802717ca2fa41c691bd17d9009e0a9802703f619ac1c9816916e6045c5b441698cd643aca4580f112de40d4179412381a201440e9883505660094017812302d2054e5b591d718c5048e5f28be702a62fa2048c05106bd00ce06885ff0bf60e9c048805901ca00ca076c69701a1014e0688053015a17e4a2b83b280a7034405e8051074e074c323819101da048c41a82b306be50b49fb807b016e091c029835f106a091c0bbc839025f00bc00f81fb29be009a091c0d100a203b41d386470cda0ecc025820b0b9e044603d93f681db03440e9937c816b1a540684051817a01441d9409181a217ec2ff821480fb124c05a405181a2064412583c1074e208c0e9864700a2005c0aa80df00ae012c02c82b3050e517404880ed00fa223c07c86950bfe496c073407d81a20f042fa88630ba603e4387807c81f3048c06840ed81a204f419585f50712188c1db8123013b1b7c245409181a2016402580170782027409e83190bea225434c807d04f61c3c048407d849601fc03e409d802e00641e0824b06924fe44308111013a0336068869510f617fc1ac409d802e04bc03ec0f901d90146068818925de17ec46e80510322092c1e083a71046074c04e9433019a15dc93183b725f601f4158870b02fe504c0c340cd81a222040c8824b07820e9c41181d307c64bec03e82b10e1605fc07c8176813b034447285fb074e092c0e98191013a22542c480cc813b03442fd83c110460cec18c835b07120274042827300010626028819104960f041d3882306920d0c4308381005605fc069418781a20e9c3238191030e0a1a0bfc0d101ca01fc34c85248143051c11d822d217d014606883a703220284028802b0bf6223c066c69904ad014606880a1019a0f041d3824b03a6191c0c88623070200140bf85fb0b16504c159805082ff228c1c0945710de4bbc038834d0d6221d443f8863025f496421b80b48143034406683a70496074c05380a108261ba40bb40a181a215dc2fd80a7019a064412583c1074e208c323812f02fe02840c3c68b12a905fe068824b074e029c0e98177a8260a1a097c0d1074e074c46e827b28264a9a066c0d10322092c1e083a710460394097828700fe21840bb80cd07f615dc000868b09b505de01592ef070214f2066c0d104960394066862702ed05ee31f850f1cc1033606885fb074e0394143864702f622242bc825701a2191c0c884c5019905ee06885fb0d321cba097c0d101ca0e9c3238191000a4294053812f005617ec9074111849601fc0888713056105d60ba80d082ef0d5400041758d2e05b619280d0829f225c06840ef81a20e9c32381910cda082c07782a2829301ec03b82fe8283029c2ad803c821b005c88c40d1866a03440f140158cc210142d680150b550206040925e81c30abc11c80ab1fad036e06d80e11eaa06b472940e1855e05e472f40db82823962039c0730079034600781dc8167198c1da91bb093d014614386e7043100e69cb87991455003e0e9820503a60aac0698149057e0ad40e9800f01b603840d181770b0a05d4328873b02f600e4028935305520a8408680e724621c6400e835f0639014601c81d301a6052415f865102ee05d400781a301c2036c15a873b02f606e446883c705de07d40e886190602443c05987d900a241f201cc1d30292034c15f82d1029e19440bb8175001e068c07080db056a1cec0bd81b9007223441e381a903220ff426f84cb01a20bbc0fa81d10c32443c1ef805102da05fc14e82f882ff21e4457416d878e1a7ca0a809b0a7503461fe88d10e760f1c0e5829b0552) (q (ReplayFast.packedGroup 6 0x53411882371f7d01569ad81091c7e134c26884c3012201e407382bf04424a9c1b883750c560c0c6f0835f07424a9a00cc0030986001409d86f100b6029c10380ed0cae00fc38c801901ce06640e4898280330c44048935b057a00441e384d30619000e03c80cf00061bc402d80a70d5a4a1499480ed0a4a139c21987190032496c011812b03aa1994028c0990579006600c832903a9000e06780ed02124d6c13280011f6e05e4157900300c604241f580030e824d6c13287c71f6e0abc0bc8fc70e063ee436b8de11c7e039c06f80550b7e1c6426e830b00a202645bd405584ca3edc0bc810301ce0abc7dc81df1f8e071c9ac85d1063e0ce402a84ed047d037e07387c70dae077c1578179021212ac2e585c1038e13747c882610a7e1fec4429004819f04249ad8eef04ca1fb401a406384b604ac031883481971ba417840c78132498a05fc1f302e502f607983fd000102ee0db803c8173123c07040b380f203cc918803f0046128c0de40b1a42e008c2d340af9f6e040c2d09007228608bc88f40a9810a023a048c09101a5029606f80a4801700f4005808e813b1aec380831a805703b40c381bb275e0d2c015409399be388471181331ba501be04b81d480cb019403780b9204501be2ce835280cb405c818859f2049018e157819f02f216847d64061873a0174a0b81a50b42046c7d4405184ca09fc08e811f073d010e02e811d02423e7a01bc0b329be0e446704035835602ec01740218cca1ef200cc4a3094a00fc217803080230afc2a682bc800f2dac00f8b7d0aae2db2001c0d3000e0064008935b004200dc89f81e100ca00d4049834104661ab424486a729ce05048519033263a04ac188897f04b61bd4871908f0372000c18f8129016206ca01ad35b227e3dec02195170456438c001831f00de24f44a0928d262e01442cb80e70b62037c4ad84dd0d5a428c819911b11ea00d436486b103ee495c169886e80a3010c115800326b644fca8b90e300de250c99a80b5232e074c188857f211e428c08f895c80874d6c89f80791ef6467c1579197098601840018043025620d42d090e280871c1c7bd859701ce18ac2e090e3063e01bc4a093171372256c26c90a31d2646a201bc02101a6001c00c8f7b275e49fc1a5801728fe00ac0cc4021a6b6001c008917b225e0d2c8688021213200dc09487f50d921b8437280ff21fe0b74117839b03ee07940d3893104561efc03780028043001c8bd870f069643449d7859700224d6c89780d300f200647bd8021012200ac9fd80030e7a1b9407f90ff0ff608bc0b2402b817a21d41344021800e45ec93f93af01a600448b984e5018e037c1b640199eda3cdc371848a8023001c7ef90010dc64ebc93f8017278a002606f8050800f3dec39080071fbe398c0108ff902f23fbc00490091d263e8c0088079098601849ad80031f92010c2cb80e705ea18ac1a085c10e1a3eba008c6ed0eaa103c00c80170e0a00440d1400980423fe40bc8fef1cc63dec01580030b8a018438c825b0012495c00b810480c301e4261815c805700847fc81791fde398c3908f7b0ff600ac03c84c326b63f24021859701ce0bd431583410b8204347d74043906a04ac2d08fae8057398c3908f7b015e3eec37b855f26b60d040218fa30e0a039c0044021817a033a003c0070195002605f884c800f062c0d68721000e463c0048e97083e3a5c89e812b04b61c1418890e10006134c845806f01f640ba004c1ad0316001c8c78f651ef6039c17a9117047a002404e85510c56130c01083ba80131bdc9ad913d015240bc07385971eca3dec03c84c30c564fec2e0800321c20c7c037894112864c5c99a895b00c24284845805900560c2a003c18b016a033c2cb80df0b7216ec356800321b20024a65935b00c61b4411e9139063e01bc49e8941251a4c5c0fb895b02e20b4c84e8127000d033e06781d3a4b64c7435883688197062c39080cb016a45ca0e5c1ff1f69071e0cf9199035a3fd20cfc179055e401a086c7fb02c9004e16782e50301002e005810d24fd002e005870500021544073809d01b618ac010840f09ae005c009400b8ea2102c005840d0d623cfc04740a581ce027405240ab8156067a0ddc0ad01c105863f384e481c30584070816103763f6c0f38fe2838335144228d1483770584128832722d506e689f908f0522469a0d9c7df127a086a0d8c0e70c4209a43a683970b9d02ae0558179036102ae0d98239015645b20d9d17103d2460a0d8c19f04c60cf48b44013813a004c06d8019122506ae197833716f5065e03c819723ed06a6132827f023a047c7c88f8704623e220d2d083035a3e6a0d1c0e72071067e0cf916f22d609248bb419f833e46040f5918c833f079c182918881a3209c068416f82de03420ced01901a1042e08580d083370e9406840e981d20342009c01301a106661c280d0831f0c5c0684189a44603420c3d1ff01a1041608280d082ff099c06841698d5e03420aac4f301a1054e1b380d0828708a40684141a39e034209dd50101a1045e99d80d0821f4c2c06840f5a4520342077d23d01a1039e33680d081bf17b406840cf8bf60342066c5f901a102f62fa80d0816f17cc068409d8c86034204cc8dd01a1025e33880d0812314e406840878a6a0342041c68b01a101f632380d080f3191406840698d32) (ReplayFast.packedGroup 6 0x75400280ed00060024043808f01721b8c39a807900820afc01180dd00be044c32b87bd07fe053c0c98097078e232401d883500da1ec201dc08f0226228c2cb855d026e09b2015c0e500450026020802b0e4200245bd8b7316da00940d5803880130104015800510ea03b40018095005e010c00480690075010e196883500d200467fa8feb0b3a3f82004c0410056067400480ed00063b9438888750ba607540e181c5002100ee01d80b8801301a402080ed000a000c05c808f001251fc02c8cef057d002600280ed0006023c02080b90dc61cf43888009057a0afc96a8122808303b40028003012209c201dc1430066524c19c402b800a000c0ba40058132001415e4007827a1a32002c041000601e40568007000a02dc02181d5020e0114111868d0ba603a4310802b091a00ec273804981ca00da01dceef0fda1f5c43682bf0022528c013402b808200ec0158188808b012c1ff804903f20a641bd8cef00d61392021c0ad008202dc073804313aa070c3d881f880870f1c0cd81d10d1a0ffc02181f8800b02b40208003000a025c1e380530336074434683ff00860112029c0ad00824d4c4ea83ff0312128c0898041015a27541ff8003008b03b4246400581da02b40208005007600ac021c16109ca0afc39a807e80571fcc1d582be800b000c003942d05720104056848d03f2088c02180a307fa01e441a82bf000a02fc12580a7234a4a1413a83870046139c0ea86290bc633bc0a28209008a05dc0154043856626940028834800f001c01bc099057d001e02080ed015a000c1598007012e0f1c021805303a2066c346808d006d014e0e182fe80870104056804313aa223c0fc4043878e010404b82b3015a07440cd85c30d1a0cc401bc17f03f20ffc01b8010800f0104076942d0006041c02188350572001c43c8159075e075408e80e500c9010e03c81d5074e05249fb4007906a017c1de81d5004e0d740034041810e02b201dc483015900de04d81cf008100ae153926b0e3d007602e8043201e047c7c94005828e001411d823521da4aa48744005800a0284116913b0b3e44ca002d115220a167c8584003800600dc1fe802b0132021c0028023057d00160018037005602640378109000a1c7421683ff0e321c5401d801d0f060afa00ec08700f2007201dc003085a1c7438c8715006e0ffc084802b013201bc002808700f200ec00ec9010062014c15f8de100c6088415e81d5003a25341af4053857e0e9c953403b806e0424001802b013201bc002871d1bc2018c21683ff13060fec0ff803b001e0e9c08b8053006204c4033c08309b5014e12681cd05aa4a5c023c2a5022900ee04c81ff000600ac037803702121c74031842d07fe260c21486b907f6001401d80290aba019a01dcde100c60ffc01881d507fa025c26d8135026204dc442932106be0f0c0384037800600ac04c806f000a021c07a810f0946024c38a871908521c7421680ed007a00ec14682bd057e1a8c029878319de443444a945d03ae20d4017801f000e147463a83c9006d00ee07a8087007a043c3138621093249241a7808b0ea601e405182bf057a1a8c17b826f0f0609f40298cef03aa0f1c008838901e200ec1628047015e2f146ee8e1706ca389a057c02f16ea32849b78c64808f20d40238c7f07aa25bc8e18151072200bc00f91f91951011e31c8047015e22b47bf83611702335c66c821319a902be0be8a1e808f0f548ef87aa807707540da8047005e007c057803b098e03bc8fc8bd2815f32a463f88b516f9011e023828b11ee0f544b88a21005e14746548f7f0f563372049c0030056043c04c807f057d01be23480f50946044a033c06f09b500ae04c82bf0006021c03c802b00ce1c3c03f86850225019e1c7802b0006021c076803c805703740718003010e01e4084846707fa11a4265801910fa00ac031c17b02c618741178f0a80570424002800308d201e404380e301ba119c1fe84cb003221f471f83fb0056016e2168055810602ca015c0e500de01e4001808701c60374084846707fa11a4265801924621bd49198031000a137c43e834104ca18546f08e3f106a0fec0728259018612ac3158135026204dc05786cb0f9600ac1de809900be0d440338b7b0126277c1ea81ed13d225c434e82bd04da248451083c723ca1a22015c005074251d200cc0e7283610ac07984f8800b0064a738019134a000c1fe8087004610a42168004804701e401f807f29d1001600c8003004600141ff923113061a9c4d28cef014e0b8c1ff808700f23bbc19c8901006204e40ea81c5040500660018023010e006421680ed268600f200cc003010e0064011803f0dd6043c076816b0175006603c80188047021c03c870f08d21b9401f801989461a147848188800b0ccc07680050006021c03c803d06260ff41ff80a7134a390c94282950672240421988c9007e10b4165825301320eb415e401784f209dc087400381da005c00180ad01f1005e0348003090e00aa001c0c70006032c00c801700f2139c4d9808512fe1f8c07681b0802f26cc0428017004625fc07388010fc60afc33283aa803326cc00b897f01ce04249ad801902760bd472190a50d4e050200cc7e1098602444d9801712fe04249ad8e3f03324f140169204800704249ad8003003202d47db805504b604ac41a80af035a))) (q (ReplayFast.packedGroup 6 0xe441de8bda8013001400780d3004a00bc5e983b507224f744b78971238628841de8ca9015a10e4610880f0012313c1ec8c0700ae4f2c001400992424f3c0768293000f01a40d0400581a60754076802f011601a41de80110012001401e806100f612842ca84e519de033a002c009001600040768005077a017c034819100fa001c01d810900ce18842a88063009601cc1d18772800f0004076805f00d2001c12d8034800f002c1df80ed000e012c06b81d30aea019a004c00500d2064403e80130036007400f801707fa1324004842d085602f402a80910156201c02540098992137c1fe846b003e03b41de819100fa00640068429018e02f401f800900e61d2c02581550182011c075400d80521d4c1de805f032201f441a923110fa48cc35d83490006157404880cd0382003404684ef1a39006626484df07fa0ffc235801f01da0ef40c8807d0032010c05d92330095005e076800500d2004c00e801b077a01f401e807b002e504c07284cd07be02fc05b937a802f03b401e807b003e0ef40c48621094a010c010937b0f721aec3588016804303b41de805f0852031c050807f1072218c6ab810112de470c012922d079d007e1fd806f00ba01ec1ef818901b2054a00ec023069e0f544b791c3000a03b40348021110a004c1d1874f06ba451412b804507fa00ac0aa898f003a1aeca00805f2752007c029401d87aa25bc8e1805f0006014a00dc01301da00140348191003a009c00d888500420344011874f04ae0ff4015816f00b6010a015c3a300fa504c07284cb134a02c4184402780be026c144888510f2034416780490672043c26a85d507fe057c1b88116803b004c076800500d20d3c00d80c7006e20d436086bb077a017c0728cef067201c4918886f1042135441c80cc8037004c1de8069006e03940bf802b02de043c38c842d00860fec00bc8370095004e076800500d201841fe8013015e174c42f806a802703b4002806903f2004c41c8835077a017c0664013906a03b4047800700260124032401381da20d404b89d5075d00460ea8069111e21d444080110e721cd401b80e519de00ac028802705020b9c00e80168023022c01781d5000a03b40348875077e004406380030e42009401c8c0680234ebc003c1590ba620d2002c0ed000e00b40348005003604d490680c90061001601680ed00220014238816c802306441df802d002218840098167014a049403b81af0311004e076802d017221d4000819100fa00c4061947f00264c9a018c001009900460768001019647c40188875006620d40b380b901660042018c059000a05b40278030805b002c000807d01da0214211806d078a0f7c01685c10196010c1a59257013a01a402586b1077a019c052883680db0004076801b026a48341a5805f00d2019a003c007025a33bc01b400781da021c003805903060604036807903f21a3203cc3df010e04240c48627002501b60438059007a023c03683ff0b8202f4065803080b301dc0544007810e03b439c8735000e11a402c80af00d700ac01b40598e6a1ce4079804d830a004e0288079006d001e0438013000e0202009c7350e7203cc4408875077a021c03e80ed00b2020c009807f022601ac251804d07bd020e2158077017101664408875010e03b402c8187022625840428012810303b4121810a803b3bbc25a401180220b1c05a801d012616748104067807a036c1df808300ce02cc2518081073a02d40d2809301121c5404a40238132008a041c08307b9033e04c81ca813b020c04e40cd813204ba065c083032d007e0d4801e80e7020c03940c98106055a063c0830635031604182848187020c18340bf813207fa05dc083127d007600e801e809b020c02640b78106065205ad417003d02ce04184dc8163020c1bf40af810638aa056c9bb003d02ae0418802814f031400f40a38192007a050c0830ba1026e04c9206812f047400f409581321eda049c11b003d0246041862a811b147400f402f813200ba045c099005e07ec0124079832201e200fc01f01a501e64c4802680d7043c03580f4803f017c04c807916f62db400f808d01162d845b99397238a28dc07b88f911f60b6c5be408d96da02645bd80fd16c9022e0ea807996da003c5af809907222dec00f91bd16e5014e1618052808315440204071810e0802037c0871e6101b605b941a80c716fc0584061891a02aa02ec0cd0ecd016603c868480a70264607404b81da2252022c07d0221010e03e82ca8083025c0cb82e080470afc01382bc8043039c00582ff0132034c1bc855901da21e41bb831b085610a4016834f008600f41ff83fd006200fc0108023004a01040ea866505750086018825507be43ec0ea80210bd5010e00582ff01a603b443c826900f210ac23581b709c5010601f8255005e034c00783df005607ec84a83cf01e20a5a005c88f001600ee076803580d202b4047400b80d203b44478041007a00ec0058025106a04ac4bf831104b6010c3a984df013200bc01a806116e613bc5b6404381da02640178035232202240e385a1035a435a005c0ed111e002c020d0bd007701a404c83bd01ce03b401d8041013a000a020c02f004a300460893ed180d00ee076888f015a002a004d3fb2465001607680aa8007001407680030012021c04780b90dc6010439a82bf0056) (q (ReplayFast.packedGroup 3 0x3e069800d077a000e63b8c7f27a231249e58002801b06d4077400b801a21b4a034007801200140da80ef077a002c0048c7f106a034c02f8007145e0e2c0ad800380063002003c0ed000d002e0028009036a03bc004800b077a31fa005c02f000a20d40048193001647949e780a3014e06fc32080ad113206343308a6f183631dc1d0854b027e003c5178a3114420ba44b2811911e63dfc21c8c5d093a1d6c4088014801f009445c814b07160354619400b805e02b44528005106a002448f8927238628a421c880f004a306c1d4824480130014007800b00110036a03941902d22214440818e8017009401791bd0726) (ReplayFast.packedGroup 1 0x1231d40048005000e00340698001077a002c001400181a603b40c98001001e02940cc84a300ea027c062804101f1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40715 : (runProg 6 (evenMask 217) (s40715,get4 s40715 0) p40715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h84 h88 h103 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2921 113),Z6869,(R u1 Z3 1)⟩,⟨Z929,Z3842,Z929,Z929⟩,⟨Z1752,(R (R (R (R Z4941 u12 12) u76 76) u84 84) u96 96),Z1752,Z1752⟩,⟨(R Z2290 u76 76),(R Z5791 u103 103),(R Z2290 u76 76),(R Z2290 u76 76)⟩⟩,⟨⟨(R u65 Z127 65),(R u128 (R u124 Z3089 124) 128),Z7145,(R u65 Z127 65)⟩,⟨Z1138,(R (R (R Z4090 u12 12) u76 76) u103 103),Z1138,Z1138⟩,⟨Z1859,(R (R (R Z5011 u12 12) u76 76) u96 96),Z1859,Z1859⟩,⟨(R (R Z2459 u16 16) u64 64),Z6080,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z320,Z3357,Z7531,Z320⟩,⟨Z1354,Z4506,Z1354,Z1354⟩,⟨Z1998,(R Z5317 u84 84),Z1998,Z1998⟩,⟨(R u49 Z2587 49),Z6416,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z559 u76 76),Z3635,Z7769,(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z4757 u72 72) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2178,Z5545,Z2178,Z2178⟩,⟨Z2779,Z6692,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u124 Z2976 124),Z7001,(R u65 Z24 65)⟩,⟨Z981,Z3874,Z981,Z981⟩,⟨Z1786,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1786,Z1786⟩,⟨(R u109 Z2322 109),(R Z5833 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z167 u12 12),(R u109 (R u93 Z3150 93) 109),Z7273,(R Z167 u12 12)⟩,⟨(R u88 Z1180 88),(R (R Z4118 u12 12) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1894,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1894,Z1894⟩,⟨(R u49 Z2493 49),Z6152,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z366,Z3452,Z7559,Z366⟩,⟨Z1382,Z4608,Z1382,Z1382⟩,⟨Z2044,(R (R Z5368 u84 84) u96 96),Z2044,Z2044⟩,⟨Z2628,Z6516,Z2628,Z2628⟩⟩,⟨⟨(R Z695 u16 16),Z3684,Z7821,(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z4838 u72 72) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2199,(R Z5627 u103 103),Z2199,Z2199⟩,⟨Z2802,Z6756,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3016,Z7058,(R u1 Z42 1)⟩,⟨Z1042,(R (R (R Z3974 u12 12) u72 72) u76 76),Z1042,Z1042⟩,⟨Z1821,(R (R Z4975 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u45 Z2339 45),Z5976,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z244,(R Z3234 u64 64),Z7327,Z244⟩,⟨Z1254,Z4236,Z1254,Z1254⟩,⟨Z1948,(R (R Z5050 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u113 Z2515 113),Z6228,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z476,Z3503,Z7620,Z476⟩,⟨Z1406,Z4676,Z1406,Z1406⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5391 u84 84) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u49 Z2682 49),Z6572,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z750,Z3741,Z750,Z750⟩,⟨(R u93 Z1590 93),(R (R Z4879 u72 72) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2230,(R (R Z5709 u96 96) u103 103),Z2230,Z2230⟩,⟨(R Z2839 u103 103),Z6807,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3034 124),Z7100,(R u1 Z89 1)⟩,⟨Z1114,(R (R Z4054 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1837,(R (R Z4993 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u45 Z2393 45),Z6008,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z291,Z3317,Z7378,Z291⟩,⟨Z1329,(R Z4306 u84 84),Z1329,Z1329⟩,⟨Z1971,(R Z5170 u103 103),Z1971,Z1971⟩,⟨(R u113 Z2550 113),Z6366,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z510,Z3586,Z7718,Z510⟩,⟨(R u29 Z1468 29),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2144,Z5471,Z2144,Z2144⟩,⟨Z2750,Z6630,Z2750,Z2750⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3795,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4922 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2253,(R Z5746 u96 96),Z2253,Z2253⟩,⟨(R u128 Z2874 128),Z6848,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u113 Z2934 113),Z6875,(R u1 Z7 1)⟩,⟨(R Z933 u84 84),Z3848,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,(R (R (R Z4945 u12 12) u76 76) u84 84),Z1756,Z1756⟩,⟨(R u45 Z2301 45),Z5798,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z139,(R u124 Z3093 124),Z7150,Z139⟩,⟨Z1148,(R (R Z4097 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1863,(R (R Z5015 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u80 Z2470 80),Z6096,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z326,Z3382,Z7539,Z326⟩,⟨Z1358,(R Z4550 u96 96),Z1358,Z1358⟩,⟨Z2002,(R Z5340 u84 84),Z2002,Z2002⟩,⟨(R u49 Z2591 49),Z6426,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z563 u76 76),Z3642,Z7776,(R Z563 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z4790 u72 72) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2182,Z5552,Z2182,Z2182⟩,⟨Z2783,Z6718,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z2985 124),Z7010,(R u65 Z28 65)⟩,⟨(R Z986 u84 84),Z3879,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1799,(R (R Z4962 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u109 Z2326 109),Z5853,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z3180 u64 64),Z7309,(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1184 88),(R Z4159 u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1920 u103 103),(R (R (R Z5034 u12 12) u76 76) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2500 49),Z6172,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3460,Z7582,(R u1 Z408 1)⟩,⟨Z1388,(R Z4628 u103 103),Z1388,Z1388⟩,⟨Z2048,(R Z5376 u84 84),Z2048,Z2048⟩,⟨Z2651,Z6534,Z2651,Z2651⟩⟩,⟨⟨(R u80 Z711 80),Z3708,Z7834,(R u80 Z711 80)⟩,⟨(R u93 Z1535 93),(R (R Z4850 u72 72) u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2209,Z5636,Z2209,Z2209⟩,⟨Z2809,Z6771,Z2809,Z2809⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3020 u60 60),Z7062,(R u65 Z62 65)⟩,⟨Z1065,(R Z3982 u72 72),Z1065,Z1065⟩,⟨Z1825,(R (R (R Z4980 u12 12) u76 76) u96 96),Z1825,Z1825⟩,⟨(R u109 Z2360 109),Z5988,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z258,(R u128 Z3246 128),Z7344,Z258⟩,⟨(R u93 Z1287 93),Z4250,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,Z5060,Z1956,Z1956⟩,⟨Z2522,Z6252,Z2522,Z2522⟩⟩,⟨⟨(R Z483 u12 12),Z3527,Z7691,(R Z483 u12 12)⟩,⟨Z1410,Z4692,Z1410,Z1410⟩,⟨Z2083,(R Z5399 u84 84),Z2083,Z2083⟩,⟨(R u113 Z2713 113),Z6584,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z758 80),Z3761,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1594 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2234,(R Z5718 u96 96),Z2234,Z2234⟩,⟨Z2846,Z6813,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3044,Z7105,(R u1 Z99 1)⟩,⟨(R Z1121 u24 24),(R (R Z4066 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1847,(R (R Z4997 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u45 Z2397 45),Z6024,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3324,Z7492,(R Z295 u72 72)⟩,⟨Z1342,Z4366,Z1342,Z1342⟩,⟨Z1975,(R Z5198 u84 84),Z1975,Z1975⟩,⟨(R u113 Z2554 113),Z6371,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z531,Z3595,Z7733,Z531⟩,⟨(R u29 Z1474 29),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2152,Z5499,Z2152,Z2152⟩,⟨Z2756,Z6644,Z2756,Z2756⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3811,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4926 u12 12) u76 76) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5757,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u88 Z2879 88),Z6853,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2952,Z6909,(R u1 Z15 1)⟩,⟨Z953,Z3854,Z953,Z953⟩,⟨Z1762,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1762,Z1762⟩,⟨(R u109 Z2314 109),Z5807,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z153,(R u128 (R u124 Z3097 124) 128),Z7165,Z153⟩,⟨Z1167,(R (R Z4104 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1867,(R (R Z5020 u12 12) u76 76),Z1867,Z1867⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6128,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3399,Z7543,(R (R Z348 u72 72) u103 103)⟩,⟨Z1368,Z4583,Z1368,Z1368⟩,⟨Z2034,(R Z5347 u84 84),Z2034,Z2034⟩,⟨(R u113 Z2605 113),Z6440,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3649,Z7799,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z4795 u72 72) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2186,(R Z5599 u96 96),Z2186,Z2186⟩,⟨Z2787,Z6725,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2989,Z7020,(R u65 Z34 65)⟩,⟨Z993,Z3883,Z993,Z993⟩,⟨(R Z1812 u103 103),(R (R Z4967 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2331 45),Z5922,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z195 1),(R u128 Z3195 128),Z7314,(R u1 Z195 1)⟩,⟨Z1200,Z4183,Z1200,Z1200⟩,⟨Z1931,(R (R Z5040 u12 12) u76 76),Z1931,Z1931⟩,⟨(R u113 Z2506 113),Z6196,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3488,Z7597,(R u65 Z441 65)⟩,⟨Z1394,(R Z4646 u103 103),Z1394,Z1394⟩,⟨Z2052,(R Z5381 u84 84),Z2052,Z2052⟩,⟨(R u124 Z2659 124),Z6542,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z715,Z3726,Z715,Z715⟩,⟨(R u29 Z1555 29),(R (R Z4857 u72 72) u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2217,(R Z5658 u96 96),Z2217,Z2217⟩,⟨Z2822,Z6793,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3024 u60 60),Z7082,(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R (R Z4018 u72 72) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,(R (R Z4984 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u109 Z2364 109),Z5996,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z268,(R u128 (R u124 Z3295 124) 128),Z7357,Z268⟩,⟨Z1304,(R Z4277 u84 84),Z1304,Z1304⟩,⟨Z1962,(R (R Z5080 u84 84) u103 103),Z1962,Z1962⟩,⟨(R u49 Z2526 49),Z6272,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z495,Z3536,Z7703,Z495⟩,⟨Z1414,Z4696,Z1414,Z1414⟩,⟨(R u109 Z2110 109),(R Z5417 u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2731,Z6602,Z2731,Z2731⟩⟩,⟨⟨Z776,Z3765,Z776,Z776⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4911 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2238,(R (R Z5727 u96 96) u103 103),Z2238,Z2238⟩,⟨(R (R Z2865 u24 24) u64 64),Z6831,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3081 124),Z7128,(R u1 Z103 1)⟩,⟨Z1127,(R (R (R Z4078 u12 12) u76 76) u96 96),Z1127,Z1127⟩,⟨Z1851,(R (R (R Z5002 u12 12) u76 76) u96 96),Z1851,Z1851⟩,⟨(R u109 Z2412 109),Z6052,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z300,Z3328,Z7496,Z300⟩,⟨Z1346,Z4402,Z1346,Z1346⟩,⟨Z1983,Z5257,Z1983,Z1983⟩,⟨(R u113 Z2558 113),Z6380,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3615,Z7742,(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2158,(R Z5521 u96 96),Z2158,Z2158⟩,⟨Z2763,Z6664,Z2763,Z2763⟩⟩,⟨⟨Z894,Z3820,Z894,Z894⟩,⟨Z1730,(R (R Z4932 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u124 Z2271 124),(R Z5766 u103 103),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u128 Z2883 128),Z6859,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2968 u60 60),Z6951,(R u65 Z20 65)⟩,⟨Z960,Z3861,Z960,Z960⟩,⟨Z1771,(R (R Z4954 u12 12) u76 76),Z1771,Z1771⟩,⟨(R u109 Z2318 109),(R Z5823 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z163 u12 12),(R u45 (R u29 Z3115 29) 45),Z7252,(R Z163 u12 12)⟩,⟨(R u88 Z1175 88),(R (R Z4108 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1871,(R (R Z5024 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6136,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z352 u103 103),Z3422,Z7550,(R Z352 u103 103)⟩,⟨Z1375,(R Z4592 u103 103),Z1375,Z1375⟩,⟨Z2038,(R Z5359 u84 84),Z2038,Z2038⟩,⟨(R u113 Z2615 113),Z6504,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z671,Z3675,Z7806,Z671⟩,⟨(R u29 Z1507 29),(R (R Z4815 u72 72) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2193,Z5612,Z2193,Z2193⟩,⟨Z2795,Z6737,Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2999,Z7044,(R u1 Z38 1)⟩,⟨Z1003,(R Z3942 u103 103),Z1003,Z1003⟩,⟨(R Z1817 u103 103),(R (R (R Z4971 u12 12) u76 76) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2335 45),Z5960,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3211,Z7323,(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z4220,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1940,(R (R Z5045 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2511 113),Z6212,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z455,Z3496,Z7607,Z455⟩,⟨Z1401,Z4660,Z1401,Z1401⟩,⟨Z2070,(R Z5385 u84 84),Z2070,Z2070⟩,⟨(R u124 Z2668 124),Z6556,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z742,Z3733,Z742,Z742⟩,⟨(R u29 Z1566 29),(R Z4864 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2223,Z5679,Z2223,Z2223⟩,⟨Z2835,Z6800,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z3030 124),Z7089,(R u65 Z70 65)⟩,⟨Z1095,(R Z4042 u72 72),Z1095,Z1095⟩,⟨Z1833,(R (R Z4989 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u45 Z2383 45),Z6002,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z281,(R u128 (R u124 Z3302 124) 128),Z7372,Z281⟩,⟨Z1322,(R Z4288 u84 84),Z1322,Z1322⟩,⟨Z1966,(R Z5147 u96 96),Z1966,Z1966⟩,⟨(R u49 Z2530 49),Z6350,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3575,Z7708,(R Z506 u76 76)⟩,⟨(R (R Z1437 u12 12) u60 60),Z4708,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2122 109),Z5452,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2743,Z6612,Z2743,Z2743⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z3773,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1659,(R (R Z4917 u12 12) u76 76),Z1659,Z1659⟩,⟨Z2242,(R Z5734 u96 96),Z2242,Z2242⟩,⟨(R u88 Z2870 88),Z6840,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 (R u124 Z3085 124) 128),Z7139,(R u65 Z117 65)⟩,⟨(R u88 Z1134 88),(R (R Z4085 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1855,(R (R (R Z5006 u12 12) u76 76) u96 96),Z1855,Z1855⟩,⟨Z2435,Z6070,Z2435,Z2435⟩⟩,⟨⟨Z309,Z3339,Z7515,Z309⟩,⟨Z1350,Z4464,Z1350,Z1350⟩,⟨Z1989,Z5280,Z1989,Z1989⟩,⟨(R u49 Z2577 49),Z6396,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z551,Z3619,Z7749,Z551⟩,⟨(R u93 Z1490 93),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2172,(R Z5533 u96 96),Z2172,Z2172⟩,⟨Z2772,Z6681,Z2772,Z2772⟩⟩,⟨⟨Z908,Z3827,Z908,Z908⟩,⟨Z1736,(R (R (R Z4937 u12 12) u76 76) u84 84),Z1736,Z1736⟩,⟨Z2279,Z5785,Z2279,Z2279⟩,⟨Z2893,Z6864,Z2893,Z2893⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2927 113),Z6870,(R u1 Z4 1)⟩,⟨(R Z930 u84 84),Z3843,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1753,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1753,Z1753⟩,⟨(R u45 Z2297 45),(R Z5792 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z128 65),(R u128 (R u124 Z3090 124) 128),Z7146,(R u65 Z128 65)⟩,⟨Z1139,(R (R (R Z4091 u12 12) u76 76) u103 103),Z1139,Z1139⟩,⟨Z1860,(R (R Z5012 u12 12) u76 76),Z1860,Z1860⟩,⟨(R (R Z2460 u16 16) u64 64),Z6084,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z322,Z3359,Z7532,Z322⟩,⟨Z1355,(R Z4515 u96 96),Z1355,Z1355⟩,⟨Z1999,(R Z5318 u84 84),Z1999,Z1999⟩,⟨(R u49 Z2588 49),Z6418,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z560 u76 76),Z3637,Z7770,(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z4785 u72 72) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2179,Z5547,Z2179,Z2179⟩,⟨Z2780,Z6696,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2978,Z7002,(R u65 Z25 65)⟩,⟨(R Z983 u84 84),Z3875,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1788,(R (R Z4959 u12 12) u76 76),Z1788,Z1788⟩,⟨(R u109 Z2323 109),(R Z5834 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R u109 (R u93 Z3151 93) 109),Z7278,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u88 Z1181 88),(R (R Z4119 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z1905 109),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2494 49),Z6154,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3455,Z7579,(R (R Z377 u16 16) u24 24)⟩,⟨Z1383,Z4618,Z1383,Z1383⟩,⟨Z2045,(R Z5373 u84 84),Z2045,Z2045⟩,⟨Z2647,Z6520,Z2647,Z2647⟩⟩,⟨⟨(R u80 Z708 80),Z3688,Z7824,(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),(R Z4839 u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2203,(R Z5628 u103 103),Z2203,Z2203⟩,⟨Z2804,Z6759,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3017,Z7059,(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z3975 u12 12) u72 72) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,(R (R Z4977 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u109 Z2356 109),Z5978,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z247,(R Z3235 u64 64),Z7328,Z247⟩,⟨(R u29 Z1255 29),Z4238,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1951,(R (R Z5052 u12 12) u76 76),Z1951,Z1951⟩,⟨(R u113 Z2516 113),Z6240,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z478,Z3505,Z7621,Z478⟩,⟨Z1407,Z4680,Z1407,Z1407⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5395 u84 84) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u49 Z2687 49),Z6574,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u80 Z755 80),Z3756,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1591 93),(R Z4887 u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2231,(R Z5713 u96 96),Z2231,Z2231⟩,⟨Z2840,Z6810,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3035 124),Z7101,(R u1 Z90 1)⟩,⟨(R Z1117 u24 24),(R (R Z4055 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1838,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1838,Z1838⟩,⟨(R u45 Z2394 45),Z6012,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z292,Z3318,Z7383,Z292⟩,⟨Z1335,(R Z4338 u103 103),Z1335,Z1335⟩,⟨Z1972,Z5173,Z1972,Z1972⟩,⟨(R u113 Z2551 113),Z6368,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3589,Z7719,(R Z511 u76 76)⟩,⟨(R u29 Z1470 29),(R (R (R (R Z4735 u12 12) u72 72) u76 76) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2146,Z5474,Z2146,Z2146⟩,⟨Z2751,Z6632,Z2751,Z2751⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3797,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4923 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2263 u60 60),(R Z5748 u96 96),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u128 (R u88 Z2875 88) 128),Z6849,(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u113 Z2939 113),Z6876,(R u1 Z9 1)⟩,⟨Z934,Z3849,Z934,Z934⟩,⟨Z1759,(R (R (R Z4946 u12 12) u76 76) u84 84),Z1759,Z1759⟩,⟨(R u45 Z2303 45),Z5800,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z141,(R u124 Z3094 124),Z7153,Z141⟩,⟨Z1160,(R (R Z4100 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1864,(R (R Z5016 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6116,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z340,Z3385,Z7540,Z340⟩,⟨Z1359,Z4556,Z1359,Z1359⟩,⟨Z2030,(R Z5342 u84 84),Z2030,Z2030⟩,⟨(R u113 Z2602 113),Z6428,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z564,Z3644,Z7789,Z564⟩,⟨Z1500,(R (R (R Z4791 u72 72) u84 84) u103 103),Z1500,Z1500⟩,⟨Z2183,Z5580,Z2183,Z2183⟩,⟨Z2784,Z6720,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z2986 124),Z7013,(R u65 Z30 65)⟩,⟨Z988,Z3880,Z988,Z988⟩,⟨Z1800,(R (R Z4964 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u109 Z2328 109),Z5864,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z3181 u64 64),Z7311,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1186,Z4164,Z1186,Z1186⟩,⟨Z1924,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1924,Z1924⟩,⟨(R u49 Z2502 49),Z6180,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3462,Z7583,(R u1 Z415 1)⟩,⟨Z1389,(R Z4630 u103 103),Z1389,Z1389⟩,⟨Z2049,(R Z5377 u84 84),Z2049,Z2049⟩,⟨(R Z2652 u60 60),Z6536,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u80 Z712 80),Z3719,Z7835,(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),(R (R (R Z4851 u72 72) u96 96) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2210,Z5646,Z2210,Z2210⟩,⟨Z2810,Z6772,Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3021 u60 60),Z7063,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R Z3994 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,(R (R Z4981 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u109 Z2361 109),Z5990,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z261,Z3263,Z7346,Z261⟩,⟨(R u93 Z1292 93),(R Z4253 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,Z5066,Z1957,Z1957⟩,⟨(R u49 Z2523 49),Z6256,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3528,Z7697,(R Z485 u12 12)⟩,⟨Z1411,Z4693,Z1411,Z1411⟩,⟨(R u45 Z2084 45),(R Z5401 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2714 113),Z6588,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 Z759 80),Z3762,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1595 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2235,(R Z5720 u96 96),Z2235,Z2235⟩,⟨Z2852,Z6815,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3051,Z7119,(R u1 Z100 1)⟩,⟨(R u88 Z1122 88),(R (R Z4070 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1848,(R (R Z4998 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u45 Z2398 45),Z6032,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3325,Z7493,(R Z296 u72 72)⟩,⟨Z1343,Z4369,Z1343,Z1343⟩,⟨Z1976,Z5212,Z1976,Z1976⟩,⟨(R u113 Z2555 113),Z6372,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z532,Z3596,Z7734,Z532⟩,⟨(R u29 Z1475 29),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2153,Z5501,Z2153,Z2153⟩,⟨Z2757,Z6648,Z2757,Z2757⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3813,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R (R Z4928 u12 12) u76 76),Z1712,Z1712⟩,⟨(R (R Z2268 u12 12) u60 60),Z5759,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u128 Z2880 128),Z6856,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2953,Z6923,(R u1 Z16 1)⟩,⟨Z957,Z3855,Z957,Z957⟩,⟨Z1763,(R (R (R Z4951 u12 12) u76 76) u84 84),Z1763,Z1763⟩,⟨(R u109 Z2315 109),Z5809,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z157,(R u124 Z3098 124),Z7175,Z157⟩,⟨(R Z1171 u24 24),(R (R Z4105 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1868,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1868,Z1868⟩,⟨(R u128 Z2478 128),Z6130,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3413,Z7544,(R (R Z349 u72 72) u103 103)⟩,⟨Z1369,Z4584,Z1369,Z1369⟩,⟨Z2035,(R Z5353 u84 84),Z2035,Z2035⟩,⟨(R u113 Z2612 113),Z6444,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3651,Z7800,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),(R (R Z4798 u72 72) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2187,(R (R Z5600 u96 96) u103 103),Z2187,Z2187⟩,⟨Z2789,Z6729,Z2789,Z2789⟩⟩⟩,⟨⟨⟨Z35,Z2991,Z7022,Z35⟩,⟨Z997,Z3884,Z997,Z997⟩,⟨(R Z1813 u103 103),(R (R (R Z4968 u12 12) u76 76) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 Z2332 45),Z5938,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z206 1),(R u128 Z3197 128),Z7318,(R u1 Z206 1)⟩,⟨(R u88 Z1231 88),Z4186,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1936,(R (R Z5041 u12 12) u76 76),Z1936,Z1936⟩,⟨(R u113 Z2507 113),Z6200,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3489,Z7599,(R u65 Z446 65)⟩,⟨Z1395,(R Z4648 u103 103),Z1395,Z1395⟩,⟨Z2053,(R (R Z5382 u84 84) u103 103),Z2053,Z2053⟩,⟨Z2660,Z6544,Z2660,Z2660⟩⟩,⟨⟨Z722,Z3729,Z722,Z722⟩,⟨(R u29 Z1556 29),(R (R Z4858 u72 72) u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2219,(R Z5664 u103 103),Z2219,Z2219⟩,⟨Z2828,Z6795,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3026 124),Z7084,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R Z4024 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,(R (R Z4985 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u109 Z2365 109),Z5998,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z269,(R u128 (R u124 Z3296 124) 128),Z7362,Z269⟩,⟨Z1307,(R Z4280 u84 84),Z1307,Z1307⟩,⟨Z1963,Z5136,Z1963,Z1963⟩,⟨(R u49 Z2527 49),Z6276,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z502,Z3538,Z7705,Z502⟩,⟨Z1415,Z4702,Z1415,Z1415⟩,⟨(R u109 Z2115 109),Z5436,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2734,Z6604,Z2734,Z2734⟩⟩,⟨⟨(R u80 Z807 80),Z3767,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z4913 u12 12) u76 76) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2239,(R (R Z5728 u96 96) u103 103),Z2239,Z2239⟩,⟨(R (R Z2866 u24 24) u64 64),Z6833,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3082 124),Z7129,(R u1 Z104 1)⟩,⟨Z1128,(R (R (R Z4079 u12 12) u76 76) u96 96),Z1128,Z1128⟩,⟨Z1852,(R (R (R Z5003 u12 12) u76 76) u96 96),Z1852,Z1852⟩,⟨(R u109 Z2420 109),Z6060,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z302,Z3333,Z7498,Z302⟩,⟨Z1347,Z4414,Z1347,Z1347⟩,⟨Z1984,(R Z5269 u103 103),Z1984,Z1984⟩,⟨Z2574,Z6384,Z2574,Z2574⟩⟩,⟨⟨(R Z537 u12 12),Z3616,Z7743,(R Z537 u12 12)⟩,⟨(R u93 Z1486 93),(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2159,(R Z5524 u103 103),Z2159,Z2159⟩,⟨Z2764,Z6668,Z2764,Z2764⟩⟩,⟨⟨Z904,Z3821,Z904,Z904⟩,⟨Z1733,(R (R Z4933 u12 12) u76 76),Z1733,Z1733⟩,⟨Z2273,(R Z5767 u103 103),Z2273,Z2273⟩,⟨(R u128 (R u88 Z2884 88) 128),Z6860,(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2970 u60 60),Z6984,(R u65 Z21 65)⟩,⟨Z962,Z3866,Z962,Z962⟩,⟨Z1782,(R (R (R Z4955 u12 12) u76 76) u96 96),Z1782,Z1782⟩,⟨(R u109 Z2319 109),(R Z5827 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z164,(R u45 (R u29 Z3121 29) 45),Z7265,Z164⟩,⟨(R u88 Z1177 88),(R (R Z4114 u12 12) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u45 Z1873 45),(R (R Z5025 u12 12) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2490 49),Z6138,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z354,Z3427,Z7552,Z354⟩,⟨Z1377,Z4596,Z1377,Z1377⟩,⟨Z2039,(R Z5361 u84 84),Z2039,Z2039⟩,⟨(R u113 Z2616 113),Z6508,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z688,Z3677,Z7810,Z688⟩,⟨(R u29 Z1508 29),(R (R Z4827 u72 72) u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2196,Z5615,Z2196,Z2196⟩,⟨Z2796,Z6740,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3011,Z7045,(R u1 Z39 1)⟩,⟨Z1004,Z3946,Z1004,Z1004⟩,⟨Z1818,(R (R Z4972 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u45 Z2336 45),Z5964,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3228,Z7324,(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R Z4222 u103 103),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨Z1941,(R (R Z5046 u12 12) u76 76),Z1941,Z1941⟩,⟨(R u113 Z2512 113),Z6216,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z459,Z3498,Z7612,Z459⟩,⟨Z1402,Z4668,Z1402,Z1402⟩,⟨Z2073,(R Z5386 u84 84),Z2073,Z2073⟩,⟨(R u124 Z2671 124),Z6560,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z746 u16 16),Z3735,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),(R Z4866 u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2224,(R Z5682 u103 103),Z2224,Z2224⟩,⟨(R Z2836 u103 103),Z6801,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z3031 124),Z7097,(R u65 Z71 65)⟩,⟨Z1101,(R Z4046 u72 72),Z1101,Z1101⟩,⟨Z1834,(R (R Z4990 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u45 Z2384 45),Z6003,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z282,(R u128 Z3304 128),Z7373,Z282⟩,⟨Z1323,(R Z4292 u84 84),Z1323,Z1323⟩,⟨Z1967,Z5158,Z1967,Z1967⟩,⟨(R u49 Z2531 49),Z6352,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3581,Z7710,(R Z507 u76 76)⟩,⟨(R (R Z1438 u12 12) u60 60),Z4716,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2128 109),(R (R Z5456 u96 96) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2745,Z6616,Z2745,Z2745⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z3774,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4919 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2243,(R Z5736 u96 96),Z2243,Z2243⟩,⟨(R u128 Z2871 128),Z6841,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3086 124),Z7140,(R u65 Z118 65)⟩,⟨(R u88 Z1135 88),(R (R Z4086 u12 12) u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1856,(R (R (R Z5007 u12 12) u76 76) u96 96),Z1856,Z1856⟩,⟨(R Z2456 u64 64),Z6072,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z310,Z3351,Z7516,Z310⟩,⟨Z1351,Z4466,Z1351,Z1351⟩,⟨Z1990,(R Z5286 u103 103),Z1990,Z1990⟩,⟨(R u49 Z2578 49),Z6406,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z555,Z3620,Z7754,Z555⟩,⟨(R u93 Z1492 93),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2173,(R Z5535 u96 96),Z2173,Z2173⟩,⟨Z2773,Z6682,Z2773,Z2773⟩⟩,⟨⟨Z926,Z3829,Z926,Z926⟩,⟨Z1749,(R (R (R Z4938 u12 12) u76 76) u84 84),Z1749,Z1749⟩,⟨(R u124 Z2280 124),Z5788,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u49 Z2895 49),Z6865,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u113 Z2928 113),Z6871,(R u1 Z5 1)⟩,⟨(R Z931 u84 84),Z3845,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1754,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1754,Z1754⟩,⟨(R u45 Z2299 45),(R Z5794 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z129 65),(R u128 (R u124 Z3091 124) 128),Z7148,(R u65 Z129 65)⟩,⟨Z1140,(R (R (R Z4092 u12 12) u76 76) u103 103),Z1140,Z1140⟩,⟨Z1861,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1861,Z1861⟩,⟨(R (R Z2461 u16 16) u64 64),Z6088,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z323,Z3373,Z7533,Z323⟩,⟨Z1356,(R Z4528 u96 96),Z1356,Z1356⟩,⟨Z2000,(R Z5320 u84 84),Z2000,Z2000⟩,⟨(R u49 Z2589 49),Z6420,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z561 u76 76),Z3639,Z7772,(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),(R (R (R Z4788 u72 72) u84 84) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2180,Z5550,Z2180,Z2180⟩,⟨Z2781,Z6704,Z2781,Z2781⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 Z2983 124),Z7007,(R u65 Z26 65)⟩,⟨(R Z984 u84 84),Z3877,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1789,(R (R Z4960 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u109 Z2324 109),Z5846,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3158,Z7285,(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 Z1182 88),(R (R Z4120 u12 12) u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z1906 109),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2496 49),Z6156,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3456,Z7580,(R (R Z378 u16 16) u24 24)⟩,⟨Z1384,Z4620,Z1384,Z1384⟩,⟨Z2046,(R (R Z5374 u84 84) u103 103),Z2046,Z2046⟩,⟨(R Z2649 u60 60),Z6524,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u80 Z709 80),Z3689,Z7825,(R u80 Z709 80)⟩,⟨(R u93 Z1533 93),(R Z4845 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2204,(R Z5630 u103 103),Z2204,Z2204⟩,⟨Z2807,Z6765,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3018,Z7060,(R u1 Z44 1)⟩,⟨(R u29 Z1056 29),(R (R (R Z3976 u12 12) u72 72) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1823,(R (R Z4978 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u109 Z2357 109),Z5980,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z249,(R u128 Z3242 128),Z7329,Z249⟩,⟨(R u93 Z1281 93),Z4246,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1953,(R (R Z5053 u12 12) u76 76),Z1953,Z1953⟩,⟨(R u113 Z2518 113),Z6242,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3506,Z7625,(R Z481 u12 12)⟩,⟨Z1408,Z4688,Z1408,Z1408⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5396 u84 84) u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u49 Z2694 49),Z6576,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u80 Z756 80),Z3758,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1592 93),(R Z4888 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2232,(R Z5716 u96 96),Z2232,Z2232⟩,⟨Z2841,Z6811,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3041,Z7102,(R u1 Z91 1)⟩,⟨(R Z1118 u24 24),(R (R Z4062 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1845,(R (R Z4995 u12 12) u76 76),Z1845,Z1845⟩,⟨(R u45 Z2395 45),Z6016,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z293,Z3319,Z7390,Z293⟩,⟨Z1336,Z4344,Z1336,Z1336⟩,⟨Z1973,Z5181,Z1973,Z1973⟩,⟨(R u113 Z2552 113),Z6369,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z512,Z3591,Z7723,Z512⟩,⟨(R u29 Z1471 29),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2150,Z5476,Z2150,Z2150⟩,⟨Z2754,Z6636,Z2754,Z2754⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3799,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4924 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2264 u12 12),(R Z5753 u103 103),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u88 Z2876 88),Z6850,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2942,Z6890,(R u1 Z10 1)⟩,⟨Z936,Z3850,Z936,Z936⟩,⟨Z1760,(R (R (R Z4947 u12 12) u76 76) u84 84),Z1760,Z1760⟩,⟨(R u45 Z2312 45),Z5801,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z147,(R u128 (R u124 Z3095 124) 128),Z7156,Z147⟩,⟨Z1161,(R (R Z4102 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1865,(R (R Z5017 u12 12) u76 76),Z1865,Z1865⟩,⟨(R u80 Z2474 80),Z6118,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z343,Z3395,Z7541,Z343⟩,⟨Z1360,(R Z4559 u103 103),Z1360,Z1360⟩,⟨Z2032,(R Z5343 u84 84),Z2032,Z2032⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3645,Z7797,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z4792 u72 72) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2184,Z5593,Z2184,Z2184⟩,⟨Z2785,Z6723,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z2987 124),Z7014,(R u65 Z31 65)⟩,⟨Z991,Z3881,Z991,Z991⟩,⟨Z1801,(R (R Z4965 u12 12) u76 76),Z1801,Z1801⟩,⟨Z2329,Z5868,Z2329,Z2329⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z3182 u64 64),Z7312,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1193,Z4172,Z1193,Z1193⟩,⟨Z1928,(R (R Z5037 u12 12) u76 76),Z1928,Z1928⟩,⟨(R u49 Z2503 49),Z6184,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3464,Z7589,(R u65 Z434 65)⟩,⟨Z1391,(R Z4632 u103 103),Z1391,Z1391⟩,⟨Z2050,(R Z5378 u84 84),Z2050,Z2050⟩,⟨(R Z2653 u60 60),Z6538,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u80 Z713 80),Z3722,Z7844,(R u80 Z713 80)⟩,⟨Z1553,(R (R Z4852 u72 72) u96 96),Z1553,Z1553⟩,⟨Z2211,Z5648,Z2211,Z2211⟩,⟨Z2817,Z6773,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3022 u60 60),Z7064,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),(R Z4012 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R (R Z4982 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u109 Z2362 109),Z5992,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z262,(R u128 (R u124 Z3291 124) 128),Z7347,Z262⟩,⟨(R u93 Z1293 93),(R Z4266 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1960,Z5071,Z1960,Z1960⟩,⟨(R u49 Z2524 49),Z6264,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z491,Z3531,Z7698,Z491⟩,⟨Z1412,Z4694,Z1412,Z1412⟩,⟨(R u45 Z2095 45),(R Z5408 u84 84),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2719 113),Z6592,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z767,Z3763,Z767,Z767⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4909 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2236,(R Z5724 u96 96),Z2236,Z2236⟩,⟨(R (R Z2862 u24 24) u64 64),Z6816,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 (R u124 Z3079 124) 128),Z7120,(R u1 Z101 1)⟩,⟨(R u88 Z1124 88),(R (R Z4074 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1849,(R (R Z5000 u12 12) u76 76),Z1849,Z1849⟩,⟨(R u109 Z2409 109),Z6036,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3326,Z7494,(R Z297 u72 72)⟩,⟨Z1344,Z4386,Z1344,Z1344⟩,⟨Z1978,Z5216,Z1978,Z1978⟩,⟨(R u113 Z2556 113),Z6376,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3613,Z7735,(R Z533 u12 12)⟩,⟨(R u29 Z1483 29),(R (R (R (R Z4740 u12 12) u72 72) u76 76) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2155,(R Z5510 u96 96),Z2155,Z2155⟩,⟨Z2758,Z6656,Z2758,Z2758⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3814,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1723,Z1723⟩,⟨Z2269,(R Z5762 u103 103),Z2269,Z2269⟩,⟨(R u128 (R u88 Z2881 88) 128),Z6857,(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2964,Z6925,(R u1 Z18 1)⟩,⟨Z958,Z3856,Z958,Z958⟩,⟨Z1765,(R (R Z4952 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u109 Z2316 109),(R Z5818 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z160,(R u124 Z3102 124),Z7207,Z160⟩,⟨(R Z1172 u24 24),(R (R Z4106 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1869,(R (R Z5022 u12 12) u76 76),Z1869,Z1869⟩,⟨(R u80 Z2479 80),Z6132,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3417,Z7546,(R (R Z350 u72 72) u103 103)⟩,⟨Z1370,Z4587,Z1370,Z1370⟩,⟨Z2036,(R (R Z5355 u84 84) u103 103),Z2036,Z2036⟩,⟨(R u113 Z2613 113),Z6496,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3668,Z7801,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z4802 u72 72) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2188,(R Z5603 u96 96),Z2188,Z2188⟩,⟨Z2790,Z6734,Z2790,Z2790⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2992,Z7029,(R u1 Z36 1)⟩,⟨Z998,Z3885,Z998,Z998⟩,⟨(R Z1814 u103 103),(R (R Z4969 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2333 45),Z5942,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3202,Z7321,(R u1 Z207 1)⟩,⟨(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),Z4187,(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96)⟩,⟨Z1937,(R (R Z5042 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2508 113),Z6204,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3493,Z7605,(R u65 Z447 65)⟩,⟨Z1396,Z4652,Z1396,Z1396⟩,⟨Z2067,(R Z5383 u84 84),Z2067,Z2067⟩,⟨(R u124 Z2662 124),Z6548,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z724,Z3730,Z724,Z724⟩,⟨(R u29 Z1557 29),(R Z4859 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2220,Z5666,Z2220,Z2220⟩,⟨Z2831,Z6798,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3028 124),Z7086,(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),(R Z4034 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1831,(R (R Z4986 u12 12) u76 76),Z1831,Z1831⟩,⟨Z2381,Z6000,Z2381,Z2381⟩⟩,⟨⟨Z270,(R u128 Z3298 128),Z7370,Z270⟩,⟨Z1316,(R (R Z4281 u84 84) u103 103),Z1316,Z1316⟩,⟨Z1964,(R (R Z5140 u96 96) u103 103),Z1964,Z1964⟩,⟨(R u49 Z2528 49),Z6280,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z503,Z3543,Z7706,Z503⟩,⟨Z1418,Z4704,Z1418,Z1418⟩,⟨(R u109 Z2116 109),Z5438,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2736,Z6606,Z2736,Z2736⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z3769,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4915 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2240,(R (R Z5730 u96 96) u103 103),Z2240,Z2240⟩,⟨Z2867,Z6834,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 (R u124 Z3083 124) 128),Z7137,(R u65 Z115 65)⟩,⟨(R u88 Z1132 88),(R (R (R Z4080 u12 12) u76 76) u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1853,(R (R (R (R Z5004 u12 12) u76 76) u96 96) u103 103),Z1853,Z1853⟩,⟨(R u109 Z2421 109),Z6064,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z307,Z3335,Z7513,Z307⟩,⟨Z1348,Z4418,Z1348,Z1348⟩,⟨Z1986,Z5275,Z1986,Z1986⟩,⟨Z2575,Z6388,Z2575,Z2575⟩⟩,⟨⟨Z538,Z3617,Z7746,Z538⟩,⟨(R u93 Z1488 93),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2170,Z5526,Z2170,Z2170⟩,⟨Z2769,Z6676,Z2769,Z2769⟩⟩,⟨⟨Z906,Z3823,Z906,Z906⟩,⟨Z1734,(R (R Z4935 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u124 Z2274 124),Z5777,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u88 Z2885 88),Z6861,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z2973 124),Z6993,(R u65 Z22 65)⟩,⟨Z979,Z3868,Z979,Z979⟩,⟨Z1783,(R (R Z4956 u12 12) u76 76),Z1783,Z1783⟩,⟨(R u109 Z2320 109),(R Z5828 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z165 u12 12),(R u109 (R u93 Z3141 93) 109),Z7267,(R Z165 u12 12)⟩,⟨(R u88 Z1178 88),(R (R Z4115 u12 12) u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u45 Z1885 45),(R (R Z5027 u12 12) u76 76),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2491 49),Z6140,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z357,Z3430,Z7554,Z357⟩,⟨Z1378,Z4600,Z1378,Z1378⟩,⟨Z2040,(R Z5362 u84 84),Z2040,Z2040⟩,⟨(R u113 Z2617 113),Z6510,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z692 u16 16),Z3679,Z7812,(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z4830 u72 72) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2197,Z5616,Z2197,Z2197⟩,⟨Z2797,Z6742,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3012,Z7054,(R u1 Z40 1)⟩,⟨Z1005,Z3950,Z1005,Z1005⟩,⟨Z1819,(R (R Z4973 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u45 Z2337 45),Z5968,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3229,Z7325,(R u65 Z232 65)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R Z4224 u103 103),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96)⟩,⟨Z1943,(R (R Z5047 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2513 113),Z6220,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z465,Z3500,Z7613,Z465⟩,⟨Z1403,Z4670,Z1403,Z1403⟩,⟨(R Z2077 u103 103),(R Z5388 u84 84),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2677 u84 84),Z6564,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z747 u16 16),Z3738,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1568 29),(R Z4872 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2225,Z5698,Z2225,Z2225⟩,⟨(R Z2837 u103 103),Z6803,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩⟩,⟨⟨⟨Z87,(R u124 Z3032 124),Z7098,Z87⟩,⟨Z1102,(R (R Z4050 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1835,(R (R (R Z4991 u12 12) u76 76) u96 96),Z1835,Z1835⟩,⟨(R u45 Z2385 45),Z6004,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z283,(R u128 (R u124 Z3307 124) 128),Z7375,Z283⟩,⟨Z1327,(R Z4296 u84 84),Z1327,Z1327⟩,⟨Z1968,(R Z5165 u103 103),Z1968,Z1968⟩,⟨(R u49 Z2532 49),Z6360,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z508 u76 76),Z3582,Z7712,(R Z508 u76 76)⟩,⟨(R u124 Z1443 124),Z4730,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2133,(R Z5457 u96 96),Z2133,Z2133⟩,⟨Z2748,Z6620,Z2748,Z2748⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z3793,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4920 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2244,(R Z5737 u96 96),Z2244,Z2244⟩,⟨Z2872,Z6842,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3087 124),Z7141,(R u65 Z125 65)⟩,⟨(R u88 Z1136 88),(R (R Z4088 u12 12) u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1857,(R (R (R Z5008 u12 12) u76 76) u96 96),Z1857,Z1857⟩,⟨(R Z2457 u16 16),Z6074,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z314,Z3352,Z7523,Z314⟩,⟨Z1352,Z4488,Z1352,Z1352⟩,⟨Z1994,Z5303,Z1994,Z1994⟩,⟨(R u49 Z2579 49),Z6408,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z556,Z3632,Z7760,Z556⟩,⟨(R u93 Z1493 93),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2176,(R Z5540 u96 96),Z2176,Z2176⟩,⟨Z2776,Z6683,Z2776,Z2776⟩⟩,⟨⟨Z927,Z3830,Z927,Z927⟩,⟨Z1750,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1750,Z1750⟩,⟨(R u124 Z2282 124),(R Z5789 u103 103),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u49 Z2902 49),Z6866,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u113 Z2933 113),Z6872,(R u1 Z6 1)⟩,⟨(R Z932 u84 84),Z3847,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,(R (R (R (R Z4944 u12 12) u76 76) u84 84) u103 103),Z1755,Z1755⟩,⟨(R u45 Z2300 45),(R Z5795 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z130 65),(R u124 Z3092 124),Z7149,(R u65 Z130 65)⟩,⟨Z1146,(R (R Z4096 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1862,(R (R Z5014 u12 12) u76 76),Z1862,Z1862⟩,⟨(R u128 Z2469 128),Z6092,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z325,Z3375,Z7537,Z325⟩,⟨Z1357,(R Z4532 u96 96),Z1357,Z1357⟩,⟨Z2001,(R Z5330 u84 84),Z2001,Z2001⟩,⟨(R u49 Z2590 49),Z6424,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z562 u76 76),Z3641,Z7774,(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z4789 u72 72) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2181,(R Z5551 u103 103),Z2181,Z2181⟩,⟨Z2782,Z6717,Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u124 Z2984 124),Z7009,(R u65 Z27 65)⟩,⟨(R Z985 u84 84),Z3878,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1791,(R (R Z4961 u12 12) u76 76),Z1791,Z1791⟩,⟨(R u109 Z2325 109),Z5849,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3176,Z7307,(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1183 88),Z4152,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z1917 109),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2499 49),Z6164,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z406,Z3458,Z7581,Z406⟩,⟨Z1385,(R Z4624 u103 103),Z1385,Z1385⟩,⟨Z2047,(R Z5375 u84 84),Z2047,Z2047⟩,⟨(R Z2650 u60 60),Z6528,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u80 Z710 80),Z3691,Z7833,(R u80 Z710 80)⟩,⟨(R u93 Z1534 93),(R (R Z4849 u72 72) u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2207,Z5634,Z2207,Z2207⟩,⟨Z2808,Z6766,Z2808,Z2808⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3019,Z7061,(R u1 Z45 1)⟩,⟨(R u29 Z1057 29),(R Z3979 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1824,(R (R Z4979 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u109 Z2359 109),Z5986,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z251,(R u128 Z3245 128),Z7330,Z251⟩,⟨(R u93 Z1286 93),Z4247,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1954,(R (R Z5056 u12 12) u76 76),Z1954,Z1954⟩,⟨(R u113 Z2521 113),Z6244,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z482 u12 12),Z3517,Z7689,(R Z482 u12 12)⟩,⟨Z1409,Z4690,Z1409,Z1409⟩,⟨(R Z2082 u72 72),(R Z5397 u84 84),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2708 113),Z6580,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z757 80),Z3759,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1593 93),(R (R (R Z4905 u12 12) u76 76) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2233,(R (R Z5717 u96 96) u103 103),Z2233,Z2233⟩,⟨Z2843,Z6812,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3042,Z7103,(R u1 Z92 1)⟩,⟨(R Z1119 u24 24),(R (R Z4064 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1846,(R (R Z4996 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u45 Z2396 45),Z6020,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3320,Z7490,(R Z294 u72 72)⟩,⟨Z1341,Z4350,Z1341,Z1341⟩,⟨Z1974,Z5192,Z1974,Z1974⟩,⟨(R u113 Z2553 113),Z6370,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z528,Z3594,Z7725,Z528⟩,⟨(R u29 Z1473 29),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2151,Z5489,Z2151,Z2151⟩,⟨Z2755,Z6640,Z2755,Z2755⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3800,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4925 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5754,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u128 Z2877 128),Z6851,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2946,Z6899,(R u1 Z11 1)⟩,⟨Z941,Z3852,Z941,Z941⟩,⟨Z1761,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1761,Z1761⟩,⟨(R u109 Z2313 109),Z5806,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z148,(R u128 (R u124 Z3096 124) 128),Z7158,Z148⟩,⟨Z1165,(R (R Z4103 u12 12) u76 76),Z1165,Z1165⟩,⟨Z1866,(R (R Z5019 u12 12) u76 76),Z1866,Z1866⟩,⟨(R u80 Z2476 80),Z6120,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R Z347 u72 72),Z3397,Z7542,(R Z347 u72 72)⟩,⟨Z1362,Z4576,Z1362,Z1362⟩,⟨Z2033,(R (R Z5344 u84 84) u103 103),Z2033,Z2033⟩,⟨(R u113 Z2604 113),Z6436,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3647,Z7798,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z4793 u72 72) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2185,(R Z5598 u96 96),Z2185,Z2185⟩,⟨Z2786,Z6724,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z2988 124),Z7017,(R u65 Z32 65)⟩,⟨Z992,Z3882,Z992,Z992⟩,⟨Z1811,(R (R Z4966 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u45 Z2330 45),Z5874,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z194,Z3183,Z7313,Z194⟩,⟨Z1194,Z4175,Z1194,Z1194⟩,⟨Z1930,(R (R Z5038 u12 12) u76 76),Z1930,Z1930⟩,⟨(R u49 Z2505 49),Z6192,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3465,Z7592,(R u65 Z440 65)⟩,⟨Z1392,(R Z4636 u103 103),Z1392,Z1392⟩,⟨Z2051,(R Z5380 u84 84),Z2051,Z2051⟩,⟨(R Z2654 u60 60),Z6540,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z714,Z3725,Z7846,Z714⟩,⟨(R u29 Z1554 29),(R (R Z4855 u72 72) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2212,(R Z5653 u96 96),Z2212,Z2212⟩,⟨Z2820,Z6774,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3023 u60 60),Z7066,(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R Z4016 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1828,Z1828⟩,⟨(R u109 Z2363 109),Z5994,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z263,(R u128 Z3293 128),Z7351,Z263⟩,⟨(R u93 Z1299 93),(R Z4276 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1961,(R Z5078 u84 84),Z1961,Z1961⟩,⟨(R u49 Z2525 49),Z6268,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z492,Z3534,Z7699,Z492⟩,⟨Z1413,Z4695,Z1413,Z1413⟩,⟨(R u45 Z2096 45),(R Z5410 u84 84),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2720 113),Z6596,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z768,Z3764,Z768,Z768⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z4910 u12 12) u76 76) u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2237,(R (R Z5725 u96 96) u103 103),Z2237,Z2237⟩,⟨(R (R Z2864 u24 24) u64 64),Z6829,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z3080 124),Z7122,(R u1 Z102 1)⟩,⟨(R u88 Z1125 88),(R (R (R Z4077 u12 12) u76 76) u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1850,(R (R Z5001 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u109 Z2411 109),Z6048,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3327,Z7495,(R Z299 u72 72)⟩,⟨Z1345,Z4396,Z1345,Z1345⟩,⟨Z1982,Z5253,Z1982,Z1982⟩,⟨(R u113 Z2557 113),Z6378,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z534 u12 12),Z3614,Z7741,(R Z534 u12 12)⟩,⟨(R u93 Z1484 93),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2156,Z5519,Z2156,Z2156⟩,⟨Z2760,Z6660,Z2760,Z2760⟩⟩,⟨⟨Z883,Z3818,Z883,Z883⟩,⟨Z1729,(R (R Z4931 u12 12) u76 76),Z1729,Z1729⟩,⟨Z2270,(R Z5764 u103 103),Z2270,Z2270⟩,⟨(R u88 Z2882 88),Z6858,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2965,Z6930,(R u65 Z19 65)⟩,⟨Z959,Z3857,Z959,Z959⟩,⟨Z1770,(R (R Z4953 u12 12) u76 76),Z1770,Z1770⟩,⟨(R u109 Z2317 109),(R Z5822 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z162 u12 12),Z3105,Z7240,(R Z162 u12 12)⟩,⟨(R Z1173 u24 24),(R (R Z4107 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1870,(R (R Z5023 u12 12) u76 76),Z1870,Z1870⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6134,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3420,Z7547,(R (R Z351 u72 72) u103 103)⟩,⟨Z1374,(R Z4589 u103 103),Z1374,Z1374⟩,⟨Z2037,(R Z5358 u84 84),Z2037,Z2037⟩,⟨(R u113 Z2614 113),Z6500,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3672,Z7803,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z4803 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2189,Z5611,Z2189,Z2189⟩,⟨Z2793,Z6735,Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2997,Z7040,(R u1 Z37 1)⟩,⟨Z999,Z3886,Z999,Z999⟩,⟨Z1815,(R (R Z4970 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u45 Z2334 45),Z5956,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3209,Z7322,(R u65 Z221 65)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u96 96),Z4198,(R (R u88 (R Z1249 u84 84) 88) u96 96),(R (R u88 (R Z1249 u84 84) 88) u96 96)⟩,⟨Z1939,(R (R Z5043 u12 12) u76 76),Z1939,Z1939⟩,⟨(R u113 Z2509 113),Z6208,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3495,Z7606,(R u65 Z452 65)⟩,⟨Z1400,Z4656,Z1400,Z1400⟩,⟨Z2068,(R Z5384 u84 84),Z2068,Z2068⟩,⟨(R u124 Z2665 124),Z6552,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z741,Z3732,Z741,Z741⟩,⟨(R u29 Z1564 29),(R (R Z4860 u72 72) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2222,Z5671,Z2222,Z2222⟩,⟨(R Z2834 u103 103),Z6799,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3029 124),Z7087,(R u65 Z69 65)⟩,⟨Z1091,(R Z4036 u72 72),Z1091,Z1091⟩,⟨Z1832,(R (R Z4987 u12 12) u76 76),Z1832,Z1832⟩,⟨Z2382,Z6001,Z2382,Z2382⟩⟩,⟨⟨Z272,(R u128 (R u124 Z3301 124) 128),Z7371,Z272⟩,⟨Z1321,(R (R Z4284 u84 84) u103 103),Z1321,Z1321⟩,⟨Z1965,(R Z5144 u96 96),Z1965,Z1965⟩,⟨(R u49 Z2529 49),Z6284,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z504,Z3564,Z7707,Z504⟩,⟨Z1424,Z4706,Z1424,Z1424⟩,⟨(R u109 Z2121 109),Z5441,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2742,Z6608,Z2742,Z2742⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3771,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4916 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2241,(R (R Z5731 u96 96) u103 103),Z2241,Z2241⟩,⟨(R u128 Z2868 128),Z6839,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 (R u124 Z3084 124) 128),Z7138,(R u65 Z116 65)⟩,⟨(R u88 Z1133 88),(R (R Z4084 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1854,(R (R (R Z5005 u12 12) u76 76) u96 96),Z1854,Z1854⟩,⟨(R u109 Z2424 109),Z6068,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z308,Z3337,Z7514,Z308⟩,⟨Z1349,Z4444,Z1349,Z1349⟩,⟨Z1987,Z5279,Z1987,Z1987⟩,⟨(R u49 Z2576 49),Z6392,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z550,Z3618,Z7748,Z550⟩,⟨(R u93 Z1489 93),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2171,Z5531,Z2171,Z2171⟩,⟨Z2770,Z6680,Z2770,Z2770⟩⟩,⟨⟨Z907,Z3826,Z907,Z907⟩,⟨Z1735,(R (R Z4936 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u124 Z2276 124),Z5784,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u128 (R u88 Z2886 88) 128),Z6863,(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z2975 124),Z6994,(R u65 Z23 65)⟩,⟨Z980,Z3873,Z980,Z980⟩,⟨Z1784,(R (R Z4957 u12 12) u76 76),Z1784,Z1784⟩,⟨(R u109 Z2321 109),(R Z5830 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z166 u12 12),(R u109 (R u93 Z3147 93) 109),Z7269,(R Z166 u12 12)⟩,⟨(R u88 Z1179 88),(R (R Z4116 u12 12) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u45 Z1886 45),(R (R Z5028 u12 12) u76 76),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2492 49),Z6148,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z360,Z3451,Z7555,Z360⟩,⟨Z1380,Z4604,Z1380,Z1380⟩,⟨Z2041,(R (R Z5363 u84 84) u96 96),Z2041,Z2041⟩,⟨Z2626,Z6512,Z2626,Z2626⟩⟩,⟨⟨(R Z694 u16 16),Z3680,Z7818,(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),(R Z4834 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2198,Z5623,Z2198,Z2198⟩,⟨Z2801,Z6746,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3015,Z7055,(R u1 Z41 1)⟩,⟨Z1009,Z3970,Z1009,Z1009⟩,⟨Z1820,(R (R Z4974 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u45 Z2338 45),Z5974,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3232 u64 64),Z7326,(R u65 Z233 65)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),Z4234,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96)⟩,⟨Z1945,(R (R Z5049 u12 12) u76 76),Z1945,Z1945⟩,⟨(R u113 Z2514 113),Z6224,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z466,Z3501,Z7618,Z466⟩,⟨Z1404,Z4672,Z1404,Z1404⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5389 u84 84),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2681,Z6570,Z2681,Z2681⟩⟩,⟨⟨(R Z748 u16 16),Z3739,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1569 29),(R Z4874 u72 72),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2229,Z5701,Z2229,Z2229⟩,⟨(R Z2838 u103 103),Z6804,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3033 124),Z7099,Z88⟩,⟨Z1112,(R (R Z4052 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1836,(R (R Z4992 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u45 Z2386 45),Z6006,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z290,(R u128 (R Z3314 u96 96) 128),Z7377,Z290⟩,⟨Z1328,(R Z4300 u84 84),Z1328,Z1328⟩,⟨Z1969,(R Z5168 u103 103),Z1969,Z1969⟩,⟨(R u113 Z2549 113),Z6364,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3585,Z7716,(R Z509 u76 76)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z4733 u12 12) u72 72) u76 76),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨Z2136,(R Z5465 u103 103),Z2136,Z2136⟩,⟨Z2749,Z6624,Z2749,Z2749⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3794,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2247,(R Z5743 u96 96),Z2247,Z2247⟩,⟨(R u88 Z2873 88),Z6843,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3088 124),Z7143,(R u65 Z126 65)⟩,⟨(R u88 Z1137 88),(R (R (R Z4089 u12 12) u76 76) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1858,(R (R (R Z5010 u12 12) u76 76) u96 96),Z1858,Z1858⟩,⟨(R (R Z2458 u16 16) u64 64),Z6076,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z316,Z3355,Z7526,Z316⟩,⟨Z1353,Z4496,Z1353,Z1353⟩,⟨Z1996,(R Z5314 u84 84),Z1996,Z1996⟩,⟨(R u49 Z2586 49),Z6412,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z557,Z3633,Z7761,Z557⟩,⟨(R u93 Z1494 93),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2177,(R Z5543 u103 103),Z2177,Z2177⟩,⟨Z2778,Z6684,Z2778,Z2778⟩⟩,⟨⟨Z928,Z3832,Z928,Z928⟩,⟨Z1751,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1751,Z1751⟩,⟨(R u124 Z2285 124),(R Z5790 u103 103),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u49 Z2908 49),Z6867,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40715 ok40715)
