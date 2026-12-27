import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s34409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244303) (lf 7305649324896429572116) (lf 57349)) (node (lf 8191210140077751713934) (lf 117653515894819) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745223) (lf 9298167906335885885470) (lf 57730333745223) (lf 57730333745223)) (node (lf 106390194929471084095537232) (lf 1130531059349127182) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 7305658333200028598407) (lf 3178821) (lf 9076680879959936892964) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 1144031961552699459) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097415308) (lf 12080021548) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15638257831) (lf 1153011674963247140) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 3162479) (lf 8781695121958818873412) (lf 12013723795)) (node (lf 101717107859607) (lf 100065759117336) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 7896107283534492270646) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084186217) (lf 1130534361642156102) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7896026205551422750854) (lf 918841536836894748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 954848890426392604) (lf 4228309039) (lf 4228309039)) (node (lf 778315) (lf 1144052852273938544) (lf 778315) (lf 778315)) (node (lf 114852675792889672658419772) (lf 8560117987306438590472) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1204363) (lf 3440925) (lf 7305649325995941199894) (lf 1204363)) (node (lf 1466531) (lf 107214464221236) (lf 1466531) (lf 1466531)) (node (lf 119310502125765) (lf 819754091852234792) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 1130522263658627092) (lf 1925349) (lf 1925349))) (node (node (lf 13490135177) (lf 3375437) (lf 9002983975657512042532) (lf 13490135177)) (node (lf 1482805) (lf 138551552344176) (lf 1482805) (lf 1482805)) (node (lf 1513262256791060552) (lf 1144037459110920236) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15638249700) (lf 1130534359494672422) (lf 15638249700) (lf 15638249700))) (node (node (lf 117108525670547) (lf 3449251) (lf 1153052355081388112) (lf 117108525670547)) (node (lf 31339772813337) (lf 123155503644696) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415255) (lf 8265060189303468556360) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 1130533263338471512) (lf 2007157) (lf 2007157))) (node (node (lf 48929945329673) (lf 107212987236382) (lf 48929945329673) (lf 48929945329673)) (node (lf 2105533) (lf 918821190502776862) (lf 2105533) (lf 2105533)) (node (lf 1663131) (lf 1130511267736879112) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186097745982) (lf 9076861008551869251592) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 8781695096670051434518) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 918844288233209928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1008916274136809512) (lf 1663051) (lf 1663051)) (node (lf 7852597349) (lf 891797948437413910) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217805837) (lf 3424599) (lf 9445561719338782097446) (lf 42334217805837)) (node (lf 101716973740181) (lf 7526974227183351070744) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 14362001454) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722712109) (lf 1130534360702631992) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7822230220957885309060) (lf 3539327) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516147) (lf 86871887822876) (lf 516147) (lf 516147)) (node (lf 53332287348761) (lf 9298113888429124780108) (lf 53332287348761) (lf 53332287348761)) (node (lf 1135041812513849524) (lf 1130534364192292972) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 119309428007049) (lf 89620801781790) (lf 119309428007049) (lf 119309428007049)) (node (lf 97926090784102505085681668) (lf 6715425577628246376478) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101304989) (lf 1153059502443986952) (lf 15101304989) (lf 15101304989)) (node (lf 17249067261) (lf 9445471633052583362572) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 7305739405685070168100) (lf 1543626759)) (node (lf 31338833158153) (lf 13691805772) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947140) (lf 14362001448) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547845) (lf 882795691481792539) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 3473761) (lf 8707908139066776682552) (lf 10671480971)) (node (lf 9002857885867424645268) (lf 918817891967893528) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 7822338320538517733428) (lf 119311307415701) (lf 119311307415701)) (node (lf 138554371817676) (lf 1130533261996294212) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 118207768879251) (lf 10939990040) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 6715425576528734748700) (lf 2056363) (lf 2056363)) (node (lf 119311441666201) (lf 1135023662652325972) (lf 119311441666201) (lf 119311441666201)) (node (lf 140204310192311) (lf 8707538817509052563464) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 103914386137229) (lf 112161125400616) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821732469624815622) (lf 9371846796239801221150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114603743) (lf 1062934733606715404) (lf 17114603743) (lf 17114603743)) (node (lf 3482023) (lf 7231862345302922264590) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3195157) (lf 8707601874500905631764) (lf 548871)) (node (lf 6509797401) (lf 13087146028) (lf 6509797401) (lf 6509797401)) (node (lf 57729796874309) (lf 138549069316126) (lf 57729796874309) (lf 57729796874309)) (node (lf 140752589668572) (lf 1153059502846640142) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9740061028098481635332) (lf 3293509) (lf 8560181053094384680996) (lf 9740061028098481635332)) (node (lf 11142328850567594852366) (lf 15033172035) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14966907023) (lf 13422362668) (lf 14966907023) (lf 14966907023)) (node (lf 16577781959) (lf 882796796832153638) (lf 16577781959) (lf 16577781959))) (node (node (lf 46730922074131) (lf 3408241) (lf 1044943972181082182) (lf 46730922074131)) (node (lf 135801968418983) (lf 7896107267041817853976) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 112162400469046) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577380161132323242088) (lf 138003205521488) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 31337759301653) (lf 1008913529384468508) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341871) (lf 117658213859356) (lf 8523341871) (lf 8523341871)) (node (lf 1810643) (lf 1130480481410842632) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 7305793433487435923464) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597587) (lf 3359007) (lf 8707601875600417259542) (lf 1597587)) (node (lf 29140078338053) (lf 1144013269854871604) (lf 29140078338053) (lf 29140078338053)) (node (lf 119310502125705) (lf 1008905279020367912) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925351) (lf 1130533258775068692) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 3490125) (lf 8781695104366632828964) (lf 2885804043)) (node (lf 64324987412517) (lf 16912449603) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 16912449580) (lf 5839167571) (lf 5839167571)) (node (lf 15638233288) (lf 1153059504457252902) (lf 15638233288) (lf 15638233288))) (node (node (lf 117108525703317) (lf 3391869) (lf 9076861061328427384936) (lf 117108525703317)) (node (lf 11511025036863824265240) (lf 138548666662936) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804116066455) (lf 8265096218100487585864) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781798484) (lf 1130537661385048152) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5973155865) (lf 810734798842003486) (lf 5973155865) (lf 5973155865)) (node (lf 581699) (lf 1134993975837786142) (lf 581699) (lf 581699)) (node (lf 6510321741) (lf 972862740790706184) (lf 6510321741) (lf 6510321741)) (node (lf 141304358887647) (lf 6051207673089068548108) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 9445804904922567524374) (lf 13221568645)) (node (lf 127005875298439) (lf 109964249923656) (lf 127005875298439) (lf 127005875298439)) (node (lf 13758980235) (lf 954875276826345512) (lf 13758980235) (lf 13758980235)) (node (lf 7315693637) (lf 1044920335768289302) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093899) (lf 3178841) (lf 1062940778772955174) (lf 112710479093899)) (node (lf 103916265447589) (lf 9297861658262689251352) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974708232082422267924) (lf 1144037459110920238) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722662957) (lf 891820488761327684) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 47830836387863) (lf 89620398538776) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 918820090991149084) (lf 1564861) (lf 1564861)) (node (lf 48933972287513) (lf 123158993305676) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023543) (lf 1108015258624950299) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667656) (lf 10940039198) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 112713432342661) (lf 98966650126366) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353229) (lf 738675560435449868) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 9445561705045130936332) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3178809) (lf 8707691955289546227748) (lf 4764917767)) (node (lf 1400875) (lf 1144026463994478659) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 1135030259721961512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449944167) (lf 1130512369127571492) (lf 7449944167) (lf 7449944167))) (node (node (lf 1302671) (lf 3195235) (lf 9076861034940148318264) (lf 1302671)) (node (lf 65424767508503) (lf 810731499300421656) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206549) (lf 9298077846437966217268) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856929839) (lf 1130537660042870852) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100615582834823) (lf 1143997876692082712) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094074909) (lf 98966515908636) (lf 4094074909) (lf 4094074909)) (node (lf 123709622395033) (lf 9371954913417183887446) (lf 123709622395033) (lf 123709622395033)) (node (lf 1112522164304265398) (lf 738665111048454152) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990895282651873420) (lf 10939662376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 118210990497927) (lf 7896161313535881281566) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967038111) (lf 1130537656284774412) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 8560027918612425900046) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3211543) (lf 9445561709443177447444) (lf 1138821)) (node (lf 158336117080088) (lf 139646432993324) (lf 158336117080088) (lf 158336117080088)) (node (lf 57729259970569) (lf 112155286667304) (lf 57729259970569) (lf 57729259970569)) (node (lf 876645) (lf 747682760227078164) (lf 876645) (lf 876645))) (node (node (lf 9740205152083657170950) (lf 3227975) (lf 1044925280483409956) (lf 9740205152083657170950)) (node (lf 7717953587) (lf 1144037459110920227) (lf 7717953587) (lf 7717953587)) (node (lf 130855441318030) (lf 1135019264605519916) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129453998121) (lf 137999850012710) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801187861) (lf 3195253) (lf 9076861042636729712710) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 8265060162915189489688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 117659958689846) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1990771) (lf 138004547862608) (lf 1990771) (lf 1990771))) (node (node (lf 5972893719) (lf 10940022812) (lf 5972893719) (lf 5972893719)) (node (lf 2089151) (lf 10469900316) (lf 2089151) (lf 2089151)) (node (lf 1827027) (lf 698140414741495816) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345000124) (lf 7969885227341442498568) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3244321) (lf 8707610882799672016918) (lf 1409359877)) (node (lf 98967120789636) (lf 954863182198366262) (lf 98967120789636) (lf 98967120789636)) (node (lf 128106595131529) (lf 918834384642424872) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990891) (lf 1107970730417373204) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3342673) (lf 9003074047650059616292) (lf 11476787339)) (node (lf 64325255864341) (lf 1144052854756982908) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 12080021550) (lf 14430134419) (lf 14430134419)) (node (lf 16040960235) (lf 1130512370469748792) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 3506557) (lf 9445804952201567518828) (lf 99516339626117)) (node (lf 101717107974297) (lf 711654506118758428) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 1008916275210747976) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936101521842143284) (lf 1071984265065775208) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 101715094462613) (lf 918821190502998046) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630403) (lf 954849988058644510) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 1130533257969762312) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099197104318) (lf 7305649320498383061004) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074183301) (lf 3457325) (lf 747687703466000420) (lf 11074183301)) (node (lf 1035927981061849222) (lf 1135017065582231619) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 1135019264605519912) (lf 44535388921925) (lf 44535388921925)) (node (lf 6778560549) (lf 1107970730551590934) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093893) (lf 3359067) (lf 9003074048749571244070) (lf 112710479093893)) (node (lf 134702591025301) (lf 7526983234382605828120) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771155) (lf 7527091336166825705524) (lf 134704738771155) (lf 134704738771155)) (node (lf 68726792429613) (lf 138001863278660) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 47832447049751) (lf 819738699561877528) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 1134992876326158364) (lf 2056381) (lf 2056381)) (node (lf 12691760790363645214744) (lf 1144026463994773580) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13798732086116386390102) (lf 1153051257381847148) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 253979) (lf 1135014319085289502) (lf 253979) (lf 253979)) (node (lf 7822338331541218279556) (lf 7896026205547059920926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338135) (lf 891789696731144204) (lf 6510338135) (lf 6510338135)) (node (lf 3227907) (lf 9445777877827245113356) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 9445561718239270469668) (lf 11208302727)) (node (lf 24741897609229) (lf 116561319690324) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 16912449576) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927751) (lf 972867689868099620) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171597) (lf 3211625) (lf 7969885260326791331908) (lf 1171597)) (node (lf 93694038668630720082395158) (lf 1134990677302935576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 1008905280094470196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114718443) (lf 1153059506470518852) (lf 17114718443) (lf 17114718443))) (node (node (lf 100615985488007) (lf 107212853018652) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107741) (lf 9297978754052024352796) (lf 8389107741) (lf 8389107741)) (node (lf 977398781112287384) (lf 15033303136) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1040507) (lf 8781388844198808289288) (lf 1040507) (lf 1040507))) (node (node (lf 4228112399) (lf 139648916504616) (lf 4228112399) (lf 4228112399)) (node (lf 1646665) (lf 9371900839435329765406) (lf 1646665) (lf 1646665)) (node (lf 1843297) (lf 738675560569667598) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 9076536752677232869390) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 9445831925420820168724) (lf 1138823)) (node (lf 417827) (lf 954862087988478004) (lf 417827) (lf 417827)) (node (lf 57730333745161) (lf 138546786959400) (lf 57730333745161) (lf 57730333745161)) (node (lf 843843) (lf 891797948303196180) (lf 843843) (lf 843843))) (node (node (lf 110511187370119) (lf 3375433) (lf 1107975676206120996) (lf 110511187370119)) (node (lf 12148170899) (lf 917571) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 14227767340) (lf 53331750395977) (lf 53331750395977)) (node (lf 13282128667113555558440) (lf 1130531060959739942) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86321931657363) (lf 3252619) (lf 1153049056546455632) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 963853890657894424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 9371954895824997842998) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662515) (lf 140754333728848) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893641) (lf 1135014318951071772) (lf 1677893641) (lf 1677893641)) (node (lf 1564857) (lf 9372080982320913285148) (lf 1564857) (lf 1564857)) (node (lf 1728715) (lf 1130494775062216712) (lf 1728715) (lf 1728715)) (node (lf 70927023792239) (lf 8707908112678497615880) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 1071939182068891670) (lf 2483134469)) (node (lf 1368103) (lf 1135007169977540662) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 1135007169977434152) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1990819) (lf 1130494776001740822) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 3473749) (lf 7969822193439333613606) (lf 24740957888523)) (node (lf 93091568025198314593337364) (lf 702645107706527768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 1008918473160097838) (lf 46734814781461) (lf 46734814781461)) (node (lf 15772246187) (lf 1130531062167699512) (lf 15772246187) (lf 15772246187))) (node (node (lf 7822122132367603810436) (lf 3408255) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499763) (lf 7822131141761518780444) (lf 499763) (lf 499763)) (node (lf 53332287348821) (lf 139651399532616) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664330421) (lf 1108013062084804712) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119309428007063) (lf 963857187447791646) (lf 119309428007063) (lf 119309428007063)) (node (lf 46734412161093) (lf 1134993975837818910) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 1130537656016338952) (lf 8389369885) (lf 8389369885)) (node (lf 70927023841377) (lf 8707601870102859120652) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1006706695) (lf 3440943) (lf 8781397866791225835556) (lf 1006706695)) (node (lf 57727112241189) (lf 1008918473160097859) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 14227767336) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241445) (lf 747687706351681572) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750407) (lf 3490139) (lf 8707746009480191049784) (lf 25840603750407)) (node (lf 9002857885867424759972) (lf 86871619387416) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237829) (lf 9371765743541136310324) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104127590605) (lf 1130522266879852612) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84023517546408279848181766) (lf 963877532842246168) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 2056383) (lf 10469343260) (lf 2056383) (lf 2056383)) (node (lf 119311441764553) (lf 117661971955796) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310421719) (lf 1153059509289091182) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269899) (lf 10939121704) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 7527172388865490616350) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 972862741059141644) (lf 6376054815) (lf 6376054815)) (node (lf 3326211) (lf 6051198666989325418510) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 8560172045895129923620) (lf 13355835527)) (node (lf 11068532857727317475340) (lf 1144030862041055299) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 990904631520952460) (lf 376876) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 6912794663) (lf 1130533259848810532) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3342697) (lf 1062957271447371844) (lf 1204243)) (node (lf 101717107957911) (lf 6715425574329711493144) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 12080513076) (lf 1761367) (lf 1761367)) (node (lf 62129856946257) (lf 1044943975603830854) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7895918115861830975622) (lf 810733699330375708) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058205) (lf 109961632350236) (lf 12685058205) (lf 12685058205)) (node (lf 761939) (lf 139653010145376) (lf 761939) (lf 761939)) (node (lf 2056435) (lf 8560036922513145774088) (lf 2056435) (lf 2056435))) (node (node (lf 855771350710796430) (lf 109964249595948) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 40136939708425) (lf 9298122870339612098590) (lf 40136939708425) (lf 40136939708425)) (node (lf 70925010280529) (lf 1130511268139532302) (lf 70925010280529) (lf 70925010280529)) (node (lf 3260685) (lf 6051207677487115059220) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90117) (lf 3260687) (lf 738671708118220820) (lf 90117)) (node (lf 2080612377) (lf 117653516083244) (lf 2080612377) (lf 2080612377)) (node (lf 48933166964745) (lf 9371954882630858309662) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153045214564942040) (lf 1062934733740933134) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1122313) (lf 3195205) (lf 9445615761434799013924) (lf 1122313)) (node (lf 61026049777679) (lf 123156241973344) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 1135006070465789996) (lf 16040681671) (lf 16040681671)) (node (lf 16577847527) (lf 1153059504323035172) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 3244399) (lf 9003074065242245660740) (lf 14161207443)) (node (lf 135802102669479) (lf 9371765728147973521432) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 8265042165009354391606) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695761) (lf 1130537660177088582) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 963856087935901724) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 116558702215196) (lf 4228309023) (lf 4228309023)) (node (lf 680011) (lf 139654889193596) (lf 680011) (lf 680011)) (node (lf 114852675792889672658288700) (lf 8707691939896383438856) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335435) (lf 3473693) (lf 738672807629848598) (lf 1335435)) (node (lf 1351717) (lf 12080930868) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 900818886352863272) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990885) (lf 1044920335634071572) (lf 1990885) (lf 1990885))) (node (node (lf 900803497552822404) (lf 3391821) (lf 9076770951952484466724) (lf 900803497552822404)) (node (lf 31339638579237) (lf 139648916504688) (lf 31339638579237) (lf 31339638579237)) (node (lf 1513271052884082760) (lf 917548) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 128108541542600) (lf 1098969578946330662) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136283283) (lf 3187075) (lf 9076861052532334362712) (lf 117110136283283)) (node (lf 31339772715033) (lf 9298167903037351002136) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116164807) (lf 918844282663174216) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415253) (lf 1071975468972752984) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 48932092846101) (lf 86865915248670) (lf 48932092846101) (lf 48932092846101)) (node (lf 2105529) (lf 1008893184392364062) (lf 2105529) (lf 2105529)) (node (lf 9224371956932425629850) (lf 891797947497889800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 9445804897225986129928) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 9445777883324803252246) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 954873077803057219) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7181279307) (lf 109958679560232) (lf 7181279307) (lf 7181279307)) (node (lf 7047258181) (lf 1130512368188047382) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797112474035109892) (lf 3473751) (lf 8707745999584586399782) (lf 9887797112474035109892)) (node (lf 134702591025331) (lf 7895909108658213191704) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632900) (lf 123152819290158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68726792478797) (lf 1130537659237564472) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1237015) (lf 702645109250031640) (lf 1237015) (lf 1237015)) (node (lf 516123) (lf 9297870667660967264284) (lf 516123) (lf 516123)) (node (lf 48934106505241) (lf 8265105227498765598796) (lf 48934106505241) (lf 48934106505241)) (node (lf 1103514964915290292) (lf 1099008059235991579) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 828746454143238280) (lf 86868935335966) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681079912863791333380) (lf 7896017198347805163550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832804045) (lf 698139315498287116) (lf 14832804045) (lf 14832804045)) (node (lf 17249067233) (lf 8707610877302113878028) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617368583) (lf 3522869) (lf 828752496758816804) (lf 2617368583)) (node (lf 57728185999397) (lf 1135019267223158860) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344237589254090412032012) (lf 1135024762163740712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547813) (lf 882795697320525860) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171595) (lf 3490145) (lf 8781695115361749106744) (lf 1171595)) (node (lf 1499191) (lf 963853888912687128) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 8265060178308352278580) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135037413930598604) (lf 1071964473856475204) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 87421443301511) (lf 10201096216) (lf 87421443301511) (lf 87421443301511)) (node (lf 9224227824150015983770) (lf 7379508363183486566428) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709622493385) (lf 138552693194836) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050111280365782) (lf 8781325793804024987656) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 846763051944411276) (lf 112163272884264) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14430052551) (lf 8265060166213724373022) (lf 14430052551) (lf 14430052551)) (node (lf 15101321375) (lf 1130533258238197772) (lf 15101321375) (lf 15101321375)) (node (lf 3514795) (lf 7305649321597894688782) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 8781388850795878055956) (lf 155659)) (node (lf 158331687895064) (lf 138549404860460) (lf 158331687895064) (lf 158331687895064)) (node (lf 44535120437257) (lf 139648580960286) (lf 44535120437257) (lf 44535120437257)) (node (lf 140752589668568) (lf 698140415546802196) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 9740205143286557491204) (lf 3342661) (lf 8707755005684329529380) (lf 9740205143286557491204)) (node (lf 1466419) (lf 15033983072) (lf 1466419) (lf 1466419)) (node (lf 16040648847) (lf 954875276826345516) (lf 16040648847) (lf 16040648847)) (node (lf 16577781927) (lf 1130511269750145062) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801122323) (lf 3457393) (lf 1062958370958999622) (lf 46732801122323)) (node (lf 105015642742935) (lf 8265042148516679974936) (lf 105015642742935) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 9298077847537477845046) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13577380161132323242064) (lf 127553751547984) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 48929945346069) (lf 89620667564060) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341855) (lf 1008892085954936860) (lf 8523341855) (lf 8523341855)) (node (lf 1810635) (lf 698136016694919176) (lf 1810635) (lf 1810635)) (node (lf 141304224653533) (lf 882780299124572168) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 8781388851895389683734) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 900819991971561526) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147913) (lf 12080021544) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990887) (lf 1071941933398343700) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3178833) (lf 9003056033251550101540) (lf 9597722763)) (node (lf 64324987412501) (lf 16913031292) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430150867) (lf 17046683692) (lf 14430150867) (lf 14430150867)) (node (lf 1925227) (lf 882806692436803640) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190661) (lf 3416479) (lf 9445795942803289505896) (lf 99516071190661)) (node (lf 1405154423445192728) (lf 139648178307096) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9076798002144061571270) (lf 116561655005256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781798452) (lf 1153059507812696152) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48932092846089) (lf 819741998096760862) (lf 48932092846089) (lf 48932092846089)) (node (lf 614467) (lf 1144001175226744862) (lf 614467) (lf 614467)) (node (lf 8389402717) (lf 1044920334828765192) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106334) (lf 6125057699778824273932) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 6789149506826970382372) (lf 10000375941)) (node (lf 100066766635142) (lf 13423108168) (lf 100066766635142) (lf 100066766635142)) (node (lf 1925323) (lf 1008918473160097832) (lf 1925323) (lf 1925323)) (node (lf 7315693605) (lf 1130531059885998102) (lf 7315693605) (lf 7315693605))) (node (node (lf 10537246853) (lf 3211609) (lf 1153012772662542374) (lf 10537246853)) (node (lf 103916265447573) (lf 711652306692849688) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726246480931749908) (lf 917550) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727060930637) (lf 891820486613844036) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47832447000599) (lf 83567380332568) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548467) (lf 1008892084880736284) (lf 1548467) (lf 1548467)) (node (lf 53332287234073) (lf 9298167931624653324364) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975260727) (lf 1108015261108060268) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 972878684850651272) (lf 10603749406) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 125908377247941) (lf 9297969747952281223198) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832738461) (lf 747682759690207244) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 1044912086343876620) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3211577) (lf 8781478931584518651940) (lf 4765048839)) (node (lf 3154485291) (lf 963886874261880867) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 1144037459110920232) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986815079) (lf 90170356006948) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480971) (lf 3309923) (lf 9445795916415010439224) (lf 10671480971)) (node (lf 65424633258023) (lf 963853888912719896) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 7896161325630509187124) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856897071) (lf 1107993268392067099) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118207768879239) (lf 711654507528044572) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107765) (lf 9297969746852769595420) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905638600) (lf 14362214486) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1144050110474928310) (lf 7969732104954111623176) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8117414155484147122316) (lf 1335336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14430036103) (lf 954849989938020382) (lf 14430036103) (lf 14430036103)) (node (lf 2089183) (lf 1107970729880502284) (lf 2089183) (lf 2089183)) (node (lf 3227913) (lf 8707601871202370748430) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 1062930883168305172) (lf 1204357)) (node (lf 303139) (lf 123156241842222) (lf 303139) (lf 303139)) (node (lf 57730333810761) (lf 123151745122344) (lf 57730333810761) (lf 57730333810761)) (node (lf 942181) (lf 1130504671472320532) (lf 942181) (lf 942181))) (node (node (lf 9740205152083657170948) (lf 3260743) (lf 1062939679261327396) (lf 9740205152083657170948)) (node (lf 3691405331) (lf 1144037461594194016) (lf 3691405331) (lf 3691405331)) (node (lf 130856783528078) (lf 1144026463994478636) (lf 130856783528078) (lf 130856783528078)) (node (lf 13282160193960349040712) (lf 972868789379727398) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83418980732527781374738436) (lf 3277173) (lf 1044953867785797712) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 112160387203096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 1008906379606097974) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913395) (lf 138004682096720) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301641) (lf 10469531676) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292319) (lf 1134992876326748188) (lf 12819292319) (lf 12819292319)) (node (lf 1827019) (lf 738675560167014408) (lf 1827019) (lf 1827019)) (node (lf 9445872513899808129212) (lf 8560181037701221892104) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483101701) (lf 3277089) (lf 8707691947592964833302) (lf 2483101701)) (node (lf 125356406513826) (lf 1008906378532118582) (lf 125356406513826) (lf 125356406513826)) (node (lf 128107668906121) (lf 963870381587218472) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925315) (lf 1153059503249293332) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3375445) (lf 9076861023945032040484) (lf 13624270987)) (node (lf 64324987297813) (lf 1144052852273938499) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 1008906378532012078) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906726059) (lf 138001057972280) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525670533) (lf 3539325) (lf 9076897092324469669996) (lf 117108525670533)) (node (lf 12416639129) (lf 6641539521041959993372) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061472918) (lf 123158724870216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 1130534363923857512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119307280507029) (lf 918841536971112478) (lf 119307280507029) (lf 119307280507029)) (node (lf 1663171) (lf 1008893184392396830) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 1071941932593037320) (lf 6241820701) (lf 6241820701)) (node (lf 9408965512754617893054) (lf 738667310071709708) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3506477) (lf 7969741127546529169444) (lf 13221666949)) (node (lf 1035927981061849222) (lf 1144024264971190339) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 1144026463994478632) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906709733) (lf 1130538756467507222) (lf 15906709733) (lf 15906709733))) (node (node (lf 918820095354028164) (lf 3391835) (lf 9076861025044543668262) (lf 918820095354028164)) (node (lf 103915996881045) (lf 7822131139562495524888) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530389) (lf 819754095744565300) (lf 119311307530389) (lf 119311307530389)) (node (lf 68726792233005) (lf 972885277557686299) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84022336846697872777953286) (lf 900803493190197272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564851) (lf 1144000075715117084) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438467608) (lf 138552156323916) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13798732086116386390070) (lf 1153059509154873452) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1286299) (lf 1144003926154002462) (lf 1286299) (lf 1286299)) (node (lf 8412634141899923931268) (lf 8264961087021922041886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523620447) (lf 1130512367516958732) (lf 8523620447) (lf 8523620447)) (node (lf 3260675) (lf 9003074034455920082956) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 7305793448880598712356) (lf 13355786375)) (node (lf 59926403915789) (lf 14228414548) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 17046683688) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927719) (lf 1044925283906158628) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171593) (lf 3228009) (lf 8560181070686570725444) (lf 1171593)) (node (lf 93696104730989123407855654) (lf 954846689523777560) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 123157382692916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114718439) (lf 138001997496390) (lf 17114718439) (lf 17114718439))) (node (node (lf 118208171532423) (lf 107212853051420) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548469) (lf 7527172387765978988572) (lf 1548469) (lf 1548469)) (node (lf 1008925627905540248) (lf 1135030259722092640) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007723) (lf 9445471630853560107016) (lf 1007723) (lf 1007723))) (node (node (lf 34636696838159) (lf 139646432993320) (lf 34636696838159) (lf 34636696838159)) (node (lf 44535120453701) (lf 8265105202209998159902) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510338137) (lf 828747553117241358) (lf 6510338137) (lf 6510338137)) (node (lf 3178765) (lf 8707908115977032499214) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 6125057705276382412822) (lf 1204359)) (node (lf 1351843) (lf 954862082686738484) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877828) (lf 123151745138728) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 942187) (lf 85222083919892) (lf 942187) (lf 942187))) (node (node (lf 10268778629) (lf 3408201) (lf 1153011673150914596) (lf 10268778629)) (node (lf 16308936883) (lf 1597552) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418185) (lf 123152819290156) (lf 62127843418185) (lf 62127843418185)) (node (lf 13282160193960348811304) (lf 1062940781927301158) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 99516071190675) (lf 3277175) (lf 1099008059235991632) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 117657945423896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 12214730806) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880275) (lf 1044953871208480856) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410069) (lf 1144003926019784732) (lf 3825410069) (lf 3825410069)) (node (lf 17248542905) (lf 86864505929758) (lf 17248542905) (lf 17248542905)) (node (lf 2056403) (lf 828747552714588168) (lf 2056403) (lf 2056403)) (node (lf 115457138711704186634747998) (lf 8781695088973470040072) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 8560262110191096102934) (lf 4630618117)) (node (lf 30239724216359) (lf 1144014369366499382) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262138234951729288) (lf 918844280247222312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8929278100447367282850) (lf 1130504671606538262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932939) (lf 3539285) (lf 8560118003799113007142) (lf 42333143932939)) (node (lf 93091568025196665124454420) (lf 6641530511643681980440) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327403610181) (lf 13690830894) (lf 64327403610181) (lf 64327403610181)) (node (lf 1941613) (lf 1062950677531951160) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 3441023) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499755) (lf 7895918118056491204636) (lf 499755) (lf 499755)) (node (lf 48934106603593) (lf 8265096220299510841420) (lf 48934106603593) (lf 48934106603593)) (node (lf 134705544077493) (lf 1130538761970434152) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715094446217) (lf 963877533244899358) (lf 101715094446217) (lf 101715094446217)) (node (lf 55531042086981) (lf 900806791724908574) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305045) (lf 1107970729612066824) (lf 15101305045) (lf 15101305045)) (node (lf 70927023743073) (lf 8781388846397831544844) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1543577607) (lf 3457327) (lf 9076545771971115532324) (lf 1543577607)) (node (lf 31338833174537) (lf 112161125695564) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 1135023662652096552) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443613413) (lf 1130494776941264932) (lf 16443613413) (lf 16443613413))) (node (node (lf 1215988393071165446) (lf 3318163) (lf 8707755016679445807160) (lf 1215988393071165446)) (node (lf 9002857885867424759956) (lf 9297870665461944008728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007239381) (lf 7527172400960118521908) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135037413930598604) (lf 1044942876092203076) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84023517546408279781031942) (lf 1008895936929988632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466539) (lf 1008892084880785436) (lf 1466539) (lf 1466539)) (node (lf 119311441764505) (lf 9371909876321398472788) (lf 119311441764505) (lf 119311441764505)) (node (lf 140204310421687) (lf 1130538762775740532) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286173) (lf 109962102112296) (lf 1286173) (lf 1286173)) (node (lf 12027736550504451858498) (lf 7896107270340352737310) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8523603999) (lf 1130522263121756172) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 6051207674188580175886) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 8707745998485074772004) (lf 11208417415)) (node (lf 11068532865973856059404) (lf 117655261069379) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062962225558880396) (lf 918833285130780716) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040927463) (lf 1071946881670430756) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 3359083) (lf 1153029265336959044) (lf 1543675923)) (node (lf 135802102669491) (lf 7379508360984463310872) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587159) (lf 1135006070466281524) (lf 48934106587159) (lf 48934106587159)) (node (lf 70926084202601) (lf 1130531063107223622) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7896026205551489900690) (lf 819740898585133084) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16980091061) (lf 8265060165114212745244) (lf 16980091061) (lf 16980091061)) (node (lf 761931) (lf 9372081019704308629600) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 8707610875103090622472) (lf 2056427) (lf 2056427))) (node (node (lf 999886538786652302) (lf 112161125400620) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933703852103) (lf 9371909846634584522782) (lf 48933703852103) (lf 48933703852103)) (node (lf 6510288977) (lf 85221681266702) (lf 6510288977) (lf 6510288977)) (node (lf 3326221) (lf 6125057704176870785044) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 7969732111551181389844) (lf 155653)) (node (lf 6509813789) (lf 10939662380) (lf 6509813789) (lf 6509813789)) (node (lf 57729259986953) (lf 10604118046) (lf 57729259986953) (lf 57729259986953)) (node (lf 123709958095064) (lf 1130533258372415502) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 22541666164741) (lf 3227973) (lf 891802891542118436) (lf 22541666164741)) (node (lf 11142112669538808283150) (lf 123158389456992) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13624729743) (lf 1008906378532012076) (lf 13624729743) (lf 13624729743)) (node (lf 16040911047) (lf 828753601303609382) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 9076861041537218084932) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 7527172385566955733016) (lf 135802102669463) (lf 135802102669463)) (node (lf 65427317907527) (lf 109963377180726) (lf 65427317907527) (lf 65427317907527)) (node (lf 70926084186193) (lf 1130538759688732742) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1677910037) (lf 963856087936163868) (lf 1677910037) (lf 1677910037)) (node (lf 8523341879) (lf 9298113862040845713436) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825608356753915930) (lf 129752774959212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672121417788) (lf 8781478916191355863048) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597579) (lf 3490077) (lf 7969732112650693017622) (lf 1597579)) (node (lf 29140078370853) (lf 12080144436) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 954862082686615592) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 1130531059751780372) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3440973) (lf 9445705833427346587684) (lf 1006739467)) (node (lf 64325255864371) (lf 139646433361987) (lf 64325255864371) (lf 64325255864371)) (node (lf 1513271053890756680) (lf 138546787516460) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 128108541542600) (lf 1130537658029604902) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321931657349) (lf 3219847) (lf 8781713156148537688168) (lf 86321931657349)) (node (lf 31339638497305) (lf 9371954879332323426328) (lf 31339638497305) (lf 31339638497305)) (node (lf 118211661586583) (lf 112163608428616) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329300565) (lf 1130534362850115672) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3825410057) (lf 107212987269150) (lf 3825410057) (lf 3825410057)) (node (lf 140750240579768) (lf 86868935114782) (lf 140750240579768) (lf 140750240579768)) (node (lf 1810525) (lf 1130512367248523272) (lf 1810525) (lf 1810525)) (node (lf 141304358953199) (lf 6051171644292049518604) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000343173) (lf 3260711) (lf 8781713111068560949270) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 963880282359513160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328511995280900106) (lf 13422362664) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7047258149) (lf 137998776270870) (lf 7047258149) (lf 7047258149))) (node (node (lf 10537246859) (lf 3490135) (lf 9076680881059448520742) (lf 10537246859)) (node (lf 99517816152213) (lf 702645112269930520) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 15033172014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68726792478765) (lf 1130538758749208632) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47830433718291) (lf 878287699444989976) (lf 47830433718291) (lf 47830433718291)) (node (lf 417835) (lf 9371657643955939688476) (lf 417835) (lf 417835)) (node (lf 53332287332425) (lf 117661435084876) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298262528114529304756) (lf 1099008061853302892) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 972861642219094152) (lf 107212987826206) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681115941660810297348) (lf 8264952079822667284510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980353237) (lf 1130484879725854732) (lf 16980353237) (lf 16980353237)) (node (lf 17249050849) (lf 9445480640251838119948) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 7969822192339821985828) (lf 4764852231)) (node (lf 57727112224777) (lf 1135019264605519939) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827885064449117683724) (lf 123152819290152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15369543845) (lf 882795695173042212) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480967) (lf 3514795) (lf 9445777902016500924472) (lf 10671480967)) (node (lf 31339772698647) (lf 1008889885857480728) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 918833287546896436) (lf 134705007206597) (lf 134705007206597)) (node (lf 138554371768524) (lf 1130534361507938372) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 100615985504407) (lf 13087473688) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548349) (lf 8264952078723155656732) (lf 1548349) (lf 1548349)) (node (lf 123709622493337) (lf 139652204838996) (lf 123709622493337) (lf 123709622493337)) (node (lf 1144050111280365750) (lf 6125057697579801018376) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 990878240020267148) (lf 117653516083240) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503794375) (lf 112160789856286) (lf 15503794375) (lf 15503794375)) (node (lf 1827031) (lf 1130534357749841932) (lf 1827031) (lf 1827031)) (node (lf 3547567) (lf 738668409583337486) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 9076536755975767752724) (lf 77978150488493595035746308)) (node (lf 1297089471254331416) (lf 138546787147820) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 57730333745221) (lf 9372080983420424912926) (lf 57730333745221) (lf 57730333745221)) (node (lf 140752589652184) (lf 738675560972320788) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9740205152082650513412) (lf 3162439) (lf 9002902910864219226148) (lf 9740205152082650513412)) (node (lf 3691421747) (lf 1135030262339436640) (lf 3691421747) (lf 3691421747)) (node (lf 130856783528134) (lf 1008918473160097836) (lf 130856783528134) (lf 130856783528134)) (node (lf 15503777959) (lf 1130512369261789222) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190542357) (lf 3482023) (lf 1153030364848586822) (lf 46731190542357)) (node (lf 135802505322663) (lf 109961363914776) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 8265096208204882935862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577380161132323209296) (lf 138004279394384) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1677910025) (lf 85769423708188) (lf 1677910025) (lf 1677910025)) (node (lf 1564855) (lf 123155772080156) (lf 1564855) (lf 1564855)) (node (lf 2056413) (lf 698139315229851656) (lf 2056413) (lf 2056413)) (node (lf 139104664527037) (lf 8560172030501967134728) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1089541) (lf 3490079) (lf 9002749780780306956310) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 900819985864613942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906181) (lf 1144013269854748712) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892547) (lf 1098963531162615828) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3244369) (lf 9076843009546522525732) (lf 11476770955)) (node (lf 31339638464533) (lf 17046986878) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1144052852273938476) (lf 14295916691) (lf 14295916691)) (node (lf 7449976939) (lf 1130511270958104632) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235077) (lf 3441021) (lf 9445804950002544263272) (lf 117108257235077)) (node (lf 1405154423310975000) (lf 711654505716105244) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8191327264458147414166) (lf 8265105225299742343240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936101522781667380) (lf 1062977065811017832) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 84628054252196339615170568) (lf 900806791724818462) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 680003) (lf 810734797835304990) (lf 680003) (lf 680003)) (node (lf 6510321693) (lf 1130531058946473992) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099734106302) (lf 6789140486433576091660) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 7231871364596804927524) (lf 11074117765)) (node (lf 126456052375714) (lf 13422362691) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663115) (lf 112157702848552) (lf 1663115) (lf 1663115)) (node (lf 7852564549) (lf 1062934734277804054) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758472325) (lf 3277145) (lf 8707908129171172032550) (lf 13758472325)) (node (lf 101716973625493) (lf 711652306961285144) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400518164) (lf 16912449582) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727060930605) (lf 1130512371275055172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 30238650327059) (lf 83567380365336) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 85769423487004) (lf 1548459) (lf 1548459)) (node (lf 12691792317210438565960) (lf 9371954907919625748556) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 65428660084791) (lf 1108015258960576620) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1269787) (lf 13087522846) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 7379517371482252951582) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353181) (lf 882790748511567884) (lf 16980353181) (lf 16980353181)) (node (lf 3195139) (lf 1062926485121794060) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3277113) (lf 9002839860469435924516) (lf 9597689991)) (node (lf 7181033515) (lf 1008922871206674499) (lf 7181033515) (lf 7181033515)) (node (lf 130305886871749) (lf 917544) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274567) (lf 90168208523300) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480967) (lf 3342691) (lf 9445804923614265196600) (lf 10671480967)) (node (lf 65424633258007) (lf 1008889885857513496) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406084) (lf 116560312827956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826572574767) (lf 1107993270875504708) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782161559) (lf 878288799225069596) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 8264961085922410414108) (lf 4094009373) (lf 4094009373)) (node (lf 8265118743802991411352) (lf 138552827412566) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 9372058511608756486326) (lf 8560027915313891016712) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302559) (lf 1597480) (lf 1302559) (lf 1302559)) (node (lf 15503777927) (lf 116558836432926) (lf 15503777927) (lf 15503777927)) (node (lf 1826975) (lf 1153059502712422412) (lf 1826975) (lf 1826975)) (node (lf 3260681) (lf 8781388847497343172622) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3293463) (lf 9445777882225291624468) (lf 1335429)) (node (lf 319523) (lf 1335342) (lf 319523) (lf 319523)) (node (lf 48933703852041) (lf 7516553256) (lf 48933703852041) (lf 48933703852041)) (node (lf 827427) (lf 882790749048438804) (lf 827427) (lf 827427))) (node (node (lf 10268778631) (lf 3293511) (lf 1071946878650286116) (lf 10268778631)) (node (lf 7717969971) (lf 1144037459110920259) (lf 7717969971) (lf 7717969971)) (node (lf 130856783495310) (lf 1008922871206674476) (lf 130856783495310) (lf 130856783495310)) (node (lf 13282160193960349040680) (lf 1130522264866586662) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 83418980840614172431630340) (lf 3309941) (lf 1062977062656868432) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 116558433779736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 123157516910646) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896691) (lf 138005084799056) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945346057) (lf 13087506460) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325175) (lf 138548935098396) (lf 17114325175) (lf 17114325175)) (node (lf 2056415) (lf 1130493675550572552) (lf 2056415) (lf 2056415)) (node (lf 9335178535360133824700) (lf 8707754990291166740488) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 8781478923887937257494) (lf 4630585349)) (node (lf 125355399856260) (lf 12215148598) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874296258756) (lf 1008906378532012072) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1925283) (lf 738675561106538518) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 9445795905419894161444) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 5829873772398985314328) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 1008916274136809518) (lf 1744981) (lf 1744981)) (node (lf 16040943819) (lf 1130522266074546232) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136348821) (lf 3359103) (lf 9445831973799331790956) (lf 117110136348821)) (node (lf 12416622745) (lf 6715326497336932417564) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 13422690376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134706483601589) (lf 1099005862830047336) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101715094462601) (lf 954849988058832926) (lf 101715094462601) (lf 101715094462601)) (node (lf 1728707) (lf 86868935147550) (lf 1728707) (lf 1728707)) (node (lf 8389369933) (lf 1130534357481406472) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 7969732107153134878732) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 8560036937906308562980) (lf 13221798021)) (node (lf 31338833174565) (lf 954875276826345539) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 963886874261880872) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443580645) (lf 1153059503383511062) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3440987) (lf 9445795906519405789222) (lf 1171471)) (node (lf 134702322458773) (lf 7895918115857467949080) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 100067638165556) (lf 134704470319301) (lf 134704470319301)) (node (lf 110016824881924623630630988) (lf 972885282054144068) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 84023517438318590189256710) (lf 918817891968114712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564843) (lf 918820090991181852) (lf 1564843) (lf 1564843)) (node (lf 12691792317210304249880) (lf 139651667968076) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 13798700558169410289718) (lf 1099009161364930670) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1302683) (lf 2953117731) (lf 1302683) (lf 1302683)) (node (lf 8412670170696942895236) (lf 100066161770526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338079) (lf 85221547048972) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 9076861010750892507148) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3440955) (lf 882795692287361060) (lf 10134610055)) (node (lf 11068316684945203691532) (lf 14227767363) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886822541) (lf 1144052852273938472) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798663) (lf 1130531060825522212) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155209) (lf 3260777) (lf 972885277557784644) (lf 1155209)) (node (lf 93696104703966975552176150) (lf 10200924184) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 9298167918430513791028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139654017663206) (lf 972886381565771846) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 118209782145159) (lf 89620667023388) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548445) (lf 7896107269240841109532) (lf 1548445) (lf 1548445)) (node (lf 1008925627771322520) (lf 1144037459111051360) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 2072827) (lf 6789149491433807593480) (lf 2072827) (lf 2072827))) (node (node (lf 86441664369572064459407374) (lf 100060054863916) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 48933166964805) (lf 963857189192777758) (lf 48933166964805) (lf 48933166964805)) (node (lf 6510338129) (lf 882790748645785614) (lf 6510338129) (lf 6510338129)) (node (lf 3195149) (lf 8781695092272004923406) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 6789140491931134230550) (lf 1335431)) (node (lf 1368227) (lf 963869282075697204) (lf 1368227) (lf 1368227)) (node (lf 99135164195684672269221896) (lf 376872) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 106994141370981130044981282) (lf 137998642053140) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490004101) (lf 3424585) (lf 8560262117887677497380) (lf 13490004101)) (node (lf 12282388627) (lf 138549404860528) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 15033172012) (lf 62128917192781) (lf 62128917192781)) (node (lf 13282160193960214593576) (lf 1130533259983028262) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 117108257235091) (lf 3309943) (lf 1108015258624950352) (lf 117108257235091)) (node (lf 1515577) (lf 9298122867041077215256) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 1135007169977909302) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880243) (lf 1130531064315183192) (lf 16577880243) (lf 16577880243))) (node (node (lf 5972893717) (lf 1144000075715338268) (lf 5972893717) (lf 5972893717)) (node (lf 2105535) (lf 819741997224230942) (lf 2105535) (lf 2105535)) (node (lf 1728667) (lf 1130504670667014152) (lf 1728667) (lf 1728667)) (node (lf 115457138711704186634747966) (lf 9445777875628221857800) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 9445705825730765193238) (lf 2483200005)) (node (lf 56628003282983) (lf 918844286085726280) (lf 56628003282983) (lf 56628003282983)) (node (lf 1044953874296258696) (lf 954873077803057192) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1876069) (lf 882790749182656534) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888517) (lf 3359063) (lf 8707691956389057855526) (lf 24740957888517)) (node (lf 93091568025198314593222676) (lf 6715317487938654404632) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972254741) (lf 1135019264605519918) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727060930667) (lf 1130533261190987832) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7822230218758660702340) (lf 3473791) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499739) (lf 8264852999531353325596) (lf 499739) (lf 499739)) (node (lf 48934106603545) (lf 954875278705459276) (lf 48934106603545) (lf 48934106603545)) (node (lf 1135041812513980628) (lf 1153059508886437992) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 119307280490633) (lf 1008893184392585246) (lf 119307280490633) (lf 119307280490633)) (node (lf 46734412128261) (lf 1008893184392413214) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305037) (lf 1130538755527983112) (lf 15101305037) (lf 15101305037)) (node (lf 70926889525345) (lf 9002749775282748817420) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 9445480653445977653284) (lf 2617319431)) (node (lf 57728185999399) (lf 112163273179212) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 1008923970718318632) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676933) (lf 828752501791981604) (lf 15906676933) (lf 15906676933))) (node (node (lf 1215997189164187654) (lf 3375457) (lf 1044936275599687736) (lf 1215997189164187654)) (node (lf 9002839869819446395028) (lf 819738698689347608) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510599237781) (lf 8265042163909842763828) (lf 121510599237781) (lf 121510599237781)) (node (lf 138554371817700) (lf 1130531062973005892) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 87421443301523) (lf 1008889885857701912) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466523) (lf 85769423536156) (lf 1466523) (lf 1466523)) (node (lf 123709622509769) (lf 123159530176596) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323415) (lf 1153059509691744372) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1946329101) (lf 109964249595944) (lf 1946329101) (lf 1946329101)) (node (lf 12027664485213765386246) (lf 8265042151815214858270) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101321431) (lf 1044920335097200652) (lf 15101321431) (lf 15101321431)) (node (lf 3416479) (lf 6125057700878335901710) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 8781532974780047196196) (lf 13355901063)) (node (lf 11068532865973856010252) (lf 14362001475) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062970472097464460) (lf 1008905279020367916) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577798375) (lf 1130537657895387172) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 3457387) (lf 8560262135479863541828) (lf 10134659219)) (node (lf 105015777091751) (lf 98966247473176) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 138550545711156) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856913489) (lf 1062958374113345606) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026202252887867526) (lf 900805692213452828) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091037) (lf 112160655638556) (lf 16980091037) (lf 16980091037)) (node (lf 761883) (lf 16912449648) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 9445480638052814864392) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552459926) (lf 112163272884268) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874311) (lf 1008893185466564638) (lf 57729796874311) (lf 57729796874311)) (node (lf 8657838169) (lf 972862741193359374) (lf 8657838169) (lf 8657838169)) (node (lf 3162383) (lf 6789140490831622602772) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 8560027921910960783380) (lf 286725)) (node (lf 6509813785) (lf 7516741676) (lf 6509813785) (lf 6509813785)) (node (lf 48933703852101) (lf 1134993975838375966) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153045214564942040) (lf 1098963530759962638) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 40134926082057) (lf 3260741) (lf 7969885242734605287460) (lf 40134926082057)) (node (lf 11142328850567594852390) (lf 15033720928) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040845511) (lf 918844280247222316) (lf 16040845511) (lf 16040845511)) (node (lf 16040911015) (lf 1130504672680280102) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 3375473) (lf 972886377069412422) (lf 1220629)) (node (lf 100617327796375) (lf 7822320290746845429784) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 8265060179407863906358) (lf 65426780905495) (lf 65426780905495)) (node (lf 70926084153425) (lf 1153059506604736582) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 13745439023113) (lf 1008892084880957468) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 963856089681149980) (lf 4228243487) (lf 4228243487)) (node (lf 1827037) (lf 698134917183275016) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 9445561702846107680776) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335443) (lf 3522845) (lf 8560027923010472411158) (lf 1335443)) (node (lf 55528357437477) (lf 1135006070465912884) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668906183) (lf 963869282075574312) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876131) (lf 1062934734143586324) (lf 1876131) (lf 1876131))) (node (node (lf 5033271307) (lf 3457357) (lf 8707908128071660404772) (lf 5033271307)) (node (lf 29140480991253) (lf 16912769148) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716473473078755400) (lf 139646433361964) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 15638249672) (lf 1130538757541249062) (lf 15638249672) (lf 15638249672))) (node (node (lf 99516339658901) (lf 3375485) (lf 9003074085033454960744) (lf 99516339658901)) (node (lf 11511025036863824265240) (lf 10201464856) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976533143) (lf 9298077857433082495048) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329169461) (lf 1098997066737025112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5972893705) (lf 89620801241118) (lf 5972893705) (lf 5972893705)) (node (lf 565315) (lf 10603528222) (lf 565315) (lf 565315)) (node (lf 6510321749) (lf 137997836746760) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953183) (lf 6051198665889813790732) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 9076861016248450646038) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 963880277192015939) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679563) (lf 1135017065582231592) (lf 1679563) (lf 1679563)) (node (lf 7852630117) (lf 972862741730230294) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758472331) (lf 3539287) (lf 1044926379995037734) (lf 13758472331)) (node (lf 134702322573461) (lf 85772107743256) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 1135030259721961518) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 59930564993069) (lf 1153059505665212472) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 30238650343447) (lf 878288798956634136) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558540946620442) (lf 900805692213231644) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287332377) (lf 1008918474234003532) (lf 53332287332377) (lf 53332287332377)) (node (lf 1135041811574325428) (lf 1130537662727225452) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 972878684850667668) (lf 10603487262) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 117111747322053) (lf 810734801861902366) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832803997) (lf 1130485979237498892) (lf 14832803997) (lf 14832803997)) (node (lf 141304291885280) (lf 8707691942095406694412) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 2617434119) (lf 3473719) (lf 8560118002699601379364) (lf 2617434119)) (node (lf 57728185999369) (lf 1135019269370642508) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947084) (lf 15033172008) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892455) (lf 891802896575283236) (lf 1892455) (lf 1892455))) (node (node (lf 1171591) (lf 3162467) (lf 9003074058645175894072) (lf 1171591)) (node (lf 65424767508519) (lf 10200875032) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 112162266251316) (lf 121510330671253) (lf 121510330671253)) (node (lf 1957999) (lf 1098986071620747332) (lf 1957999) (lf 1957999))) (node (node (lf 118208171548823) (lf 1134990677303123992) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074925) (lf 810733702350274588) (lf 4094074925) (lf 4094074925)) (node (lf 119311307448473) (lf 123159664394326) (lf 119311307448473) (lf 119311307448473)) (node (lf 1144050111280234678) (lf 6789140484234552836104) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 990895282651873428) (lf 123156241842216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13490512007) (lf 9298077834343338311710) (lf 13490512007) (lf 13490512007)) (node (lf 17114587351) (lf 1098963530625744908) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 7969732108252646506510) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3162391) (lf 9445471637450629873684) (lf 1106053)) (node (lf 158336117096472) (lf 138551552344108) (lf 158336117096472) (lf 158336117096472)) (node (lf 48933166948361) (lf 109955994976296) (lf 48933166948361) (lf 48933166948361)) (node (lf 843877) (lf 1130493676355878932) (lf 843877) (lf 843877))) (node (node (lf 79791760605869319544422404) (lf 3211591) (lf 972867685371740196) (lf 79791760605869319544422404)) (node (lf 3557187603) (lf 1135030259721961539) (lf 3557187603) (lf 3557187603)) (node (lf 122059348295822) (lf 13690830892) (lf 122059348295822) (lf 122059348295822)) (node (lf 1908841) (lf 91269867634726) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3178869) (lf 8560262136579375169606) (lf 46732801155093)) (node (lf 135801968320663) (lf 7896125281440327368728) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511405016791359471638) (lf 8265105215404137693238) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577380161132188991568) (lf 129752774836304) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3825410071) (lf 107212853608476) (lf 3825410071) (lf 3825410071)) (node (lf 1564831) (lf 9371954881531346681884) (lf 1564831) (lf 1564831)) (node (lf 1810587) (lf 1130484879457419272) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131196) (lf 891787498379329544) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 872488965) (lf 3178785) (lf 9076536757075279380502) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 918834384642531382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119310502109321) (lf 900819985864507432) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892515) (lf 1130537656821645332) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3293521) (lf 9445777891021384646692) (lf 13624254603)) (node (lf 64325255864357) (lf 17046683715) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 1008905279020367918) (lf 16309215443) (lf 16309215443)) (node (lf 109412288176133265261412394) (lf 891813891691561016) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 117110136316053) (lf 3473789) (lf 9076870070726705397868) (lf 117110136316053)) (node (lf 12416639157) (lf 711654505984540700) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 117661166649416) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724904574675183108148) (lf 1130533264412213352) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84122774184073) (lf 900806791725080606) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 918821190502809630) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 1062934733338279944) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 7231862344203410636812) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221601413) (lf 3440941) (lf 7305658340891777351716) (lf 13221601413)) (node (lf 126455045701766) (lf 13423370312) (lf 126455045701766) (lf 126455045701766)) (node (lf 1679437) (lf 13690830888) (lf 1679437) (lf 1679437)) (node (lf 7852564517) (lf 1098963531296833558) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758603405) (lf 3342681) (lf 9445777892120896274470) (lf 13758603405)) (node (lf 134702591025317) (lf 7379409281792660979736) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530437) (lf 17046683694) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129722466349) (lf 107762542051396) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832446984211) (lf 810731500307120152) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548443) (lf 10469310492) (lf 1548443) (lf 1548443)) (node (lf 103971162662587912732344344) (lf 13691125836) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 69826975031351) (lf 1130538762238869612) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 237595) (lf 1134993975838007326) (lf 237595) (lf 237595)) (node (lf 8412670172896167502018) (lf 7527091324072197799966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826911) (lf 1130511268005314572) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 1152998479011381260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3309881) (lf 9076626836764408348708) (lf 10134560903)) (node (lf 128654337392778) (lf 116555749425219) (lf 128654337392778) (lf 128654337392778)) (node (lf 112713566560397) (lf 138546787516456) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274535) (lf 137999715794980) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722761) (lf 3178857) (lf 891820483728162884) (lf 9597722761)) (node (lf 65424633159703) (lf 10200907800) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 117659824472116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13503521126143666995246) (lf 1130538759554515012) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171532435) (lf 89620666974236) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 100066027552796) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905638552) (lf 139652339056726) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1024123) (lf 8707601867903835865096) (lf 1024123) (lf 1024123))) (node (node (lf 2080563215) (lf 138549404860456) (lf 2080563215) (lf 2080563215)) (node (lf 8486466154191170060422) (lf 9298113863140357341214) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114587295) (lf 698139315632504846) (lf 17114587295) (lf 17114587295)) (node (lf 3293449) (lf 9002749776382260445198) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 9076861015148939018260) (lf 1597573)) (node (lf 352291) (lf 548910) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 360488) (lf 57729796874249) (lf 57729796874249)) (node (lf 942183) (lf 1130511268542185492) (lf 942183) (lf 942183))) (node (node (lf 13490004103) (lf 3342663) (lf 1098968476817162276) (lf 13490004103)) (node (lf 12282405043) (lf 1335408) (lf 12282405043) (lf 12282405043)) (node (lf 1071978770662473870) (lf 116555749425196) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 108807456308923179341512744) (lf 1044926383417786406) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83418980840616371656237060) (lf 3162487) (lf 1071984262045827152) (lf 83418980840616371656237060)) (node (lf 9076626847213796245654) (lf 8265105198911463276568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 9298167919530025418806) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662547) (lf 138005219033168) (lf 16443662547) (lf 16443662547))) (node (node (lf 48932092846103) (lf 1134992876326379548) (lf 48932092846103) (lf 48932092846103)) (node (lf 17114325151) (lf 139648446742556) (lf 17114325151) (lf 17114325151)) (node (lf 1826971) (lf 747682759421771784) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 1044909887320621064) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1044917583902015510) (lf 1409392645)) (node (lf 1026919682161262724) (lf 12214362166) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 972888033719779464) (lf 12214255656) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990851) (lf 747682760361295894) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3424597) (lf 828753596270444582) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 702645107438092312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 13422362670) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040943787) (lf 1044936279022436408) (lf 16040943787) (lf 16040943787))) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 9445840980998586548332) (lf 6641530511650192507012)) (node (lf 101717040857240) (lf 7379409283991684235292) (lf 101717040857240) (lf 101717040857240)) (node (lf 1777753) (lf 138551887888456) (lf 1777753) (lf 1777753)) (node (lf 139104664461525) (lf 1130537662458789992) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119307280507017) (lf 963857187447529502) (lf 119307280507017) (lf 119307280507017)) (node (lf 1613893) (lf 10603560990) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 1098963530357309448) (lf 6241755165) (lf 6241755165)) (node (lf 70927023841393) (lf 8560027917512914272268) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1105927) (lf 3408175) (lf 8707610890496253411364) (lf 1105927)) (node (lf 22542605918217) (lf 963882476215304259) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140421) (lf 116555749425192) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638241477) (lf 747687708499165220) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750411) (lf 3473755) (lf 9445804913718660546598) (lf 25840603750411)) (node (lf 6936804533563976614036) (lf 8264852997332330070040) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 9297978767246163886132) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104127639757) (lf 972885279906660420) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84023517546404981246148614) (lf 963853888912908312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564827) (lf 1008892084880769052) (lf 1564827) (lf 1564827)) (node (lf 123709622509781) (lf 9372081008709192351820) (lf 123709622509781) (lf 123709622509781)) (node (lf 113039213249465437307715638) (lf 1108016360619688046) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1269907) (lf 10939105320) (lf 1269907) (lf 1269907)) (node (lf 8412670172895966150788) (lf 9297978755151535980574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523604055) (lf 137998105182220) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 9445795892225754628108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 7969876235535350530084) (lf 11208351879)) (node (lf 11068532865973856059428) (lf 1135023662652096579) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1062970472097464516) (lf 123151745138732) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986798631) (lf 1062939682415673380) (lf 7986798631) (lf 7986798631))) (node (node (lf 9530605704) (lf 3309929) (lf 1044942872669454404) (lf 9530605704)) (node (lf 93696104730989123407757334) (lf 1134990677302951960) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834291348) (lf 9371954894725486215220) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856946281) (lf 1130522267014070342) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6715326495144419672198) (lf 85766403637276) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2072765) (lf 8265042150715703230492) (lf 2072765) (lf 2072765)) (node (lf 778333) (lf 138553498501216) (lf 778333) (lf 778333)) (node (lf 2089211) (lf 7969741112153366380552) (lf 2089211) (lf 2089211))) (node (node (lf 105014031999119) (lf 109955995164716) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259987013) (lf 117658348077086) (lf 57729259987013) (lf 57729259987013)) (node (lf 8657838173) (lf 882783600545136654) (lf 8657838173) (lf 8657838173)) (node (lf 3244301) (lf 9076861011850404134926) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 7231862349700968775702) (lf 1597575)) (node (lf 1400995) (lf 1008905279020490804) (lf 1400995) (lf 1400995)) (node (lf 99135754527523827993837576) (lf 138546786975784) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892581) (lf 972862741596012564) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370117) (lf 3244363) (lf 8781623046772594769956) (lf 110511187370117)) (node (lf 8929043885775664726162) (lf 138546787516483) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192777) (lf 1135030259721961516) (lf 62128917192777) (lf 62128917192777)) (node (lf 128108541542600) (lf 1071947981182058534) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516339626131) (lf 3342711) (lf 1153051255569743952) (lf 99516339626131)) (node (lf 31339772813353) (lf 9371909843336049639448) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 138550679928886) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 1062968269717995608) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 89620801191966) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548473) (lf 900806791724859422) (lf 1548473) (lf 1548473)) (node (lf 2056395) (lf 882790748243132424) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186634616894) (lf 9003074032256896827400) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 8707908120375079010326) (lf 4630683653)) (node (lf 30239321546759) (lf 918844280247222339) (lf 30239321546759) (lf 30239321546759)) (node (lf 1044953874296242312) (lf 963880277192015912) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315726437) (lf 1130511268676403222) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932933) (lf 3408215) (lf 8781478932684030279718) (lf 42333143932933)) (node (lf 101716973740197) (lf 7379400274593406222360) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 14227767342) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722712141) (lf 1071957876786708536) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1007677) (lf 711654510547943452) (lf 1007677) (lf 1007677)) (node (lf 53332287348809) (lf 116561923440716) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513980596) (lf 1071986464089030764) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 119309428007061) (lf 1008913529518686238) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926681115943860034904130) (lf 10603577374) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16980386013) (lf 1153006725885853704) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002337) (lf 9076536751577721241612) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 7231952429390097743908) (lf 4764803079)) (node (lf 57727112241161) (lf 13690830915) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 117655261069352) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676901) (lf 1130504672546062372) (lf 15906676901) (lf 15906676901))) (node (node (lf 1215997190170861574) (lf 3408225) (lf 1062950674377605176) (lf 1215997190170861574)) (node (lf 9002857884217955877012) (lf 900803493189976088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 109963242962996) (lf 134704738771141) (lf 134704738771141)) (node (lf 130307833233612) (lf 1062957274601717828) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 100615582834835) (lf 1008913529116033048) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056371) (lf 10469359644) (lf 2056371) (lf 2056371)) (node (lf 123709622509721) (lf 14227996756) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204310323383) (lf 1153059509825962102) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 85837127663780156267462668) (lf 112155286634531) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736542807803314182) (lf 109961766567966) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1843423) (lf 1130531059214909452) (lf 1843423) (lf 1843423)) (node (lf 3449251) (lf 6789140487533087719438) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 9002893903664964468772) (lf 13356032135)) (node (lf 25841409253391) (lf 1144031961552699427) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 98963563118636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257863) (lf 1130538757407031332) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 3195245) (lf 9445705851019532632132) (lf 12013707411)) (node (lf 105015777091735) (lf 8264961083723387158552) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254343) (lf 139650057355316) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926084202577) (lf 1130533262130511942) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7896026205551489900678) (lf 918820090991370268) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564735) (lf 9298077833243826683932) (lf 1564735) (lf 1564735)) (node (lf 778323) (lf 17046683760) (lf 778323) (lf 778323)) (node (lf 70926889558125) (lf 7969822176946659196936) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 999903581552459918) (lf 116553870237740) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120453641) (lf 123155906297886) (lf 44535120453641) (lf 44535120453641)) (node (lf 8657838161) (lf 1044920335231418382) (lf 8657838161) (lf 8657838161)) (node (lf 3211535) (lf 7231862348601457147924) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p34409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e603d905100fa421433c806f1ed2100c02b81a72471145e28d85170b454b2634c92c7a3fa23ba962c30521314b0e0d38090a5831b74318873ca57f0e9c32684bb07894af643e88972461482615881148e230ec421292088a6719ac133875506521c4415087428a6314c42c88532a5771c54330863aa573002c06d52b7897a0f1295ac3a700d20fdc28392a3a5424a8c0ab52b38aea0f8c2b752b1831e418a957c66109be482a8a7c3af229d4ab602d8157000a023a955c18d011d4aa61779280a54f0fc421086990c8641d2952c033005e3eca0aac3a907c20554951c2e111254a8633a850707c14a7e935805f253b23dc94dc08f2533236c3f75297836e4a5603780a286331a2403983ee862f0c5c1a98318a52701840f78154a5231954352528f80c2029400651ef842647ba14dc73d05361b92940c21525014a36074817aa5170854173825d048a486434d528990864a1e48c8800a50b147c1f752838026003c0bb52818cde019c122527f908a0b86482881285bb0b841a582dca4fb17941f1852aa4f716ec2ee8604a2ff01fc8bf52798252171c278417f8bbe18220bdc17f003605ea93bc21b009a08c293ac447091d49ce07e81368e8f1c9c5c147418b76158c30246e58e8e188c3a040c9804203248aa46e18dca1884370527184f649be4978851921a2142936c1e501fa4552935c66d0d3149a6135828889af135c2d152678e2a198439f40eb81d600aa932c0fd02f1498e30f92618c421bd292fc65d08ea1b9292ec5ed03fd496e2ca848ea2970a243b8914aa49b21f447c484da49a213292cc65d22d1495e34c92558f9623ba116c213007209cc116525381fa04f2928c5e50b451dae38a87428ecf1d9c315876aa49f0a34900c3472402249a926c92b1271458e0ea91630b45492e10e9194a49316f48f852478b0e162c246460d875e16ec2de83d68c1718342c3860aa48b17048f84941928221ee1a3887f10f521964908864a4871a0c3d28764a4830ebc33083d70b8e13ac89d523f8eca1d8c187852ca47b074c0f4523b924a244291cd2312426024290ac05f242948de17382448f971f2c4469230a46b007431d52338cf248c61d483dea45f0ea403583e0a45b20e4489c905122548ae14b8362a4530874343863aa44f0914912d14d0fcd488e2ef848ea4431a1c038824ea43f1f2c44683dea43b023441bc837243724943f45219a29a23ba457c8db115d485e8fe88aaa42b0ea41ef808d2427223449187e6a423105c1fe8da49c5f3b0c1568e2ea41f130c906c92d116f248445b51418ede4502905c3af085e482602483d4a40f10b434f52058cf61a82901c9230f91480649b8870a3ff0e9c1e151fd924622328fdc58f0b4211e28fcc2e7185d47de109822c8f031dbc3c051f580da01cc24747178ef21c5a8f9c3a70c8610241e151f18bbe181238bc7170b4547be1568645007a08ba8f6c643081a1a628f5c329107e248c43451e98e721e428f3c0fd027147962f783970f6145461c99150a3c31ddc2f387610f5d15ee1b786d30f0907f60ea81fc88d717848f0446588ca15ec23551e38b6a1b2c8a051e18eee1f0c8efc3910f6147766b887938f6e35e20a0c7750f221e4c38a865b0c7504ee09d80130281476e02983d0a3b300343e7c7cf0f99475e41288dca3ab466c3f651d38c8a08b28e6c21d239947461f791cf82da2c328e6c30104a1472e271856ea39314741f751c7843a1a0412751c58cd21bec34d51c38eaa184c34c519d8caa1a8226cc4d90b4500260048001233947062e1847ca37f0a5c18951bd80a604f28ddc05309d604f2435d1a710d546e649188eea36f03f40be47b38eee1eca8dac90510d946ce1d7821b00aa00aa8d8c4b50aa146be32e847107ad240649189008faf1f5c48a51ada34e23c28d5c66500aa0f4a8d4c8db1111469e4928836a34b13e42a851a38e2a1da241ec0ff06c51f6e3ed883ca34300ac8cfc1d901694676321869922da0f128cdc905119946662238478a32f16e42d68c9ea32b1a2c128519381fa05da8c8c133024200aa096c11d025a00aa0f3c5c703cd463e2e184eea2f3074c8bc518d843a45fa8c5c8850fef24643fb518983a645da8c3c887230b241440548638b7a11e23f2c7e510c5460e3ba8792a3032494441517f8d1a094245ec937117945f640f88dea2f709dc46f88c592562132460c8e511891f7e3ef88c0a2d7074c8b551798b9645de1ba81e8a2eb222446d883aa2e7220c49288caa2d717348b551718eee1eb28b7c69922db220c49288f0a2d70df40f451698d621b72494c9070e15242e430892112591aa630f87648d4f1a9c30f86a88fbb24a436687dd12121c3a483c935126e241a3f0c7e11215456e1b6915aa2cf20944935165843e08841b1481f9256207a8b1c10303f9217e495885ea2c30ecc1da85a2a2bf12a4286515d8d9a09ea8adc5b90d9a1e128acc4b30b45455e1bc8127227545560f481e506f204f28a9c12f039545460ea816503f9453e33083d4a29b248c41f48e78f96239c30e514b8f42452649e885b921a216a42ac93710a9451e07e802aa28b07540ff5143895613c28a0c70b0f0a242489fc92b125120a649b8828905b23944164825926e24d23f1c7e3104944f6318862106fa173489d81e70f2a049c3a141e783a604a40f3513b83a6079a89cc44b0919) (ReplayFast.packedGroup 6 0x220c49287e9034e022a9a2c67f26794d0e33f934188464cfe32b86a4a67b08741275331806a4afc994d21b01154c9604286c7884e1a9a042d08500be424c9299063264a4144363862b0c3e19ec33e90950d5a4ca4042933726624cee0d3908ea66f060c84c9095212639bc19b839f07460e6484d87ad03321e6480182d1212e1e3c3bf8d82a663424c33d90950cf208541d482e32466223c44a892511b6220c423824705063f9499790750786117c0788fb2a65f10b43535329a13219e410a805f07524ca484792f5111e2234492892311d21f9c30e808b0e2600d4018909720ea400c995c4eb05a21d0a994c05f260b4c3499646c78d8e423c0d3805f265e4c9482886792662017c99483a90fe221f444b932b260a0f82998c1a705c6017c4889023060a4cbe84c92f5111a248c3f39329811600d483a86570d41244602f83a90a020f844468893124624143f3881326511b1e849932520a219e402f83a9265e060c363833705420e8c84d818d0332408c80182d101fa425c0be877f09f214841f09099111e1c4c49289110e551b1e997930d264a414402f93310d42195c32a90752672426484b871320a219e410a83a907861b1c30e933711d11b1e84986bf0d8e328a99cc883266f249499953358332400a999c88f24654cc6182818d20454cbe986932520a2017c996d2fd01154cae31186a0a64b017c1d4821d0d024734128902305c60c0c84c92a10a0e22344498923120a1f9c4099325211e0654994c08b000a055a992c05f261a063404553078042034a929c25b238e41420f0d09103c24c1c92953238bfa426a990c21500ba48de33b923681271ac436f40918122000404953078cfe4be2965c30304a14b0e1d380350789494e0f0909126424144842867900be0ea432992cb20c6494c016803500624a9498690752006423c98183af08ea0f5c25a930726464b0c1f0532389f2140481191b7836246da983c05f05c60c149889023109214040ca887d26494b2e842867900be0ea4913902324a600b401a8031254a4c3483a9003211e4c0c1d780fd035619f404887f10fde21f446d8897108e0f84983931109f218e41718767030200ac1cb80ab25954c8684881e126171a0497cc6530d414bde1d7930aa4a719e490a51d18e2a1e2439e41e1a122424c97b92f9211e0784828805d23a2418c99187e9124a220c9908c45084641d41d38035078a0f0c95f84bd0ed612d422f9097200642647d982d105de012c81181b124a51dae1d3876aa64719fc1d88e6f1cd602440468195034200b401a92a52046400c83a84230cae0f541e983ef0956139c23785270b454c8602e82150fd21fbc49288db1106211c12286190cee4264353842320ea1dae01a83c5257e12f43b5909705a2400a8e8d1d125f2423c02e81ab01221fa449288830fde236c423886f2642408c99482e7213214a499153298356017410a8245146e0ca468286770542108c84c876b20e94c8697c908f00ba06ac04887ef11b621bc98dc2e50655474697c908f00ba06ac04887e9124a220c3f788db108e21bc10a867f05c64c8412283292046186433b82a1213247443b5931aa64f14a481141e1a5f2423c33f821d03c2418c8e6902304a206541998ae683c307848495325919e15420f0c21d03c245fa991c67f07620fbc3b484230e2a41d498f909683c34be484781ab043a19fc1d882e32642408c183830b03c241d421191d083c306ac01a81e10126486e90d8882a3a30ec48e841e1835639bc73583a7006a0f141e184bd012612d422f90030fde3ecc07e88db009621bc0158329015a0a841b181e1027d4c8617192f9211e06ac02d80910fde236c437832aa63f00d495f531d83922c323b5c035078a4afc25a90970caa1daa98dc42320e94be62138c44a5ef424484292f925ed4c669869214a617014c98553178d021a82988c2150cf20912984c68123994be602f930d011a1fc443e889707524c2482892f921324a8481193110d024734831805f261a02343f788db10de06949895315896a13841e29074a6234c249889050a5f3017c986808d0fde236c437930920a24be481193110606418c0c9931385c60caa988c681261f087412852f98d02087497c530980be4c24986c02d006a00c4801907509c20ebc32b930b885a0f52913c21503260b949138090a6134bf404653078752085433c824507c20b8c982c4f90ed14bde842908f25ee414402f81a725fd4c0e842908f00be426497a92c3911a248c3f392c2a603225496c8242a5ff024497ec7f125f721f444b9232a5ef423c842821d0d024bdc8e6825120460c0c280853118c14bde340821d211e421402f9063035602443f8887d112e4bd484c92f720464be61878250a5ef421484783a90a020f7297ac3a90cea13fc1f052f3a55e425c038905100de408c007801b05ca063c9749281200620fc0de84e1124604f443492f185420ca2977c3970bde07f2976c7130ea94bae47b8698a5d30b9415891eb25014b9e007801f0cc24b9626f83d4a5c719bc172928124324b32970d181111d4af612392bd10914b7e007801b25bb138c96dc2d1027949fe10a818f05ca09740a9927f04894b6646d8846a5af060c0e081bb211e400c28080fb02a94b562c984768f971f2c44052d38d061e94968d243259f18c437a52cd8c7e1a62965ce6b24b9)) (q (ReplayFast.packedGroup 6 0x418c02b938900f6414498681a504b64bf29c4d30d20c6015c811938b271241429c5c19327154e26831902303264c341d48057001e006c03b8fe503de022c3f487eb2712249448c888310624e3409c81db04154e4e3298092a71b4d3c98a53898d020ea402b87e90fe2249443e8883112e4a8484c9389085a41d49c784f9271a12d41e293918c1e48c29c7c7f110fa225c1eec3a907b94e26340929122ed4bfe8428057271201ec82890631ed2096c0c192fea6e30ea49b852a38a0e0ba49515389a10a072402b90631ed2408c9c4905100ee3f943408183003a4c3404587e712461ff440781ef049a01dc7f2805705c64ae695c8152a71b400c9c690970c9a13041e2538d8caa1c543a1873d0ed20a5c1bd82d6a6e3096c9b8538b84b6023c91292faa663195c32a90752662425a9c4c25b0cf2489a9b8c67926e24bee172931089ef07bc5fb44e980d64bec9884085810a3da484884f709d14e1e10e917ea5134a2406e5385835e028a27bc42b0d4d13ce279858909ed4d660359358a707161c2955369a46e4bee97d8848a6731f5c3975177a006418c84b82dd05622bea274d085010a3da4848936909d24ce4811930920a21a9c2198431211e45dc83a5381833a400a8bbc67900d6060c1d48e6b013a067480180fd258a0f844478925110603d47d9803b257e425c1689273027a171c8bb537f833a423a99cd33908664dd60c8908ea673060c051804525af061480152c589f213fc962817c8a9f14041d4806907c2223449188c9111e249440481bb25ae400c07d803f097a044c102854e89d342440428f69210a4da49ba843120ea10cc84780f51f6600ec274930920a219e4079936f212a19ec3508655212e4ce495f44e9a12202147b4908526d24dd4218907501ea3ecc01d809d014210cc84783a91cd6408c034850126fe19e41f0888f1126249448288831012204c95f90972702400c168833705c6055c07c813d026e13a48bb5381807603ec25e81dd02254dfe842908f204614048489051043a1a0412883030a622c6a9bdc4f909fe426433e91a2a6733f940329338a6eb4dd481181b501460124022804327014dd69ba90510cf201ac9bd8fb326fe028c0248045270341d48018fb31cd64e040ee908f157e12f40f285c7160d4e068018fb31cd6077455f81e50b8e17042ba537f875207040dd809b211e400c28080fb006e07741f0888f124a202408984b5097e12f484b90750caa4df61d783d4a6f7010c07780a31fca4de60f792d6a6eb0ea410e8681239a0944948902305c60c0c84b806921321c4c33a8507268e4a829b4d06326d24dd40c180a3008a4dde0cd9002a6eb10cc9b9c1a9211d4dc695e83e0a3934c4491b82e3239242629b7c06b01ea03cc7d98fe5014a0a0c91880dd26db4a1c448536981ea4da29b5c5c703c94da635391c720a210c483a8fb3014203cc7f293690cf642541418af4a6d33f9457a8283212a1a8431086530dea424c2f5845f24ea2c4a9b3c65526494cce441892500d64cca9b2c1ef173d4d8e340933f88624cfa9b0c923101d4d7e30a860f26bb0b94122535b88ea0f5a929c3af009e494a9a3c895268e1d529a7c4e109c64d3c83a5359a5ea4af491b52fda5fa023a9abc447092548de10a9236a64f0b9c172932721314d5644184bd124a232c2aa53518d421a9c32b8436a65f19fc1d8842725094b66316862f00554af696c8894a4a711d41e9447388e611bc2d151c98a4205f23d6c3b10cfa109c8e4430d8ce248c2042d091010a18f49a6935121320c34929905104b6418c02e9085265e4be431786290cf61eb484792f509fe223449188c90746426c0d38b038bfa154a3d6d09504b6418c353909900ba184c737842d20ea193484b83a321361e6495e8b0304760e643d68cce9607425484c909b0f3239bc3ab902303720cdc168839920061eb40cc8b02a57b1854309860f05c61d5c81182f905fe4af47378e6b05063f9499b839f06c54cde058826ea65f426402e863d0c26183c84986470c92425c83a86a10cf64cbc84792f509fe225444688db124624743f387552132017417182ef266e408c045803120060b440d88336a6a716fc8f853518c7a4c92929c30d0c7a087434082510d4a0b8c9a8909924a6418c8e6902326a641d432492f921254d4e2168423211e4d2484253518d02087418682510606494c831534f8c9a425a98cc46d0b454c0e02f92f4861b4c0c33f934e86130c241868362a607183c842934f0cfa4c64981534f8c7a1a820f0c1a701210216848808503c14cc60ca805b26614d260ca867512210216042865326924d3633f86a0a69721f448f5349810a4d1484c8e6f210a4be431486810cf6414484a825b20c64d2484783a30732182c84d87ad0bfa1e646bc53498d4e10b483a930d0ca64d22474c92511d218729a4c05f07524ce41e1844f0dbd1d5e33a83a92542141c44a8757268f236c48e53458ca64c9633e86a08faf1f5c444476b9246245a042c0850cfe424c992908f268641d401a876b21324d14828805d04b6418c9a386a10caa425c38984bb257e222444188db124a24543f4872f01160a840c18336a68f426433b8215074e423c17186a10c42195484b8713257e222446d88eb123a18743a986ad0f2e1bd484a5345a68a02123b5d34320ea00d4847934520a2017412d90630ed6) (ReplayFast.packedGroup 6 0xf1c3705335843a1ac412986f505c61e5c3a947178e2e168c08184b2a44f45fc8478f6920c60214811805b2386426497890510cde489a8e1c50323854bc68bf8f69211e418c0d58091010a1a3c8bf92a700fe0ec434683ef087e08748478f6920c606ac3f8887d11f24aec30786690d3a42548ca933525c94aee3f788db10de1fc443e88f9010a1a64966863d0c82424c84b871525761ac484a91c521361e243b492f10e7d4cd6042875b0f4a1bc484d92290e02197484952e5a59e1d8a26bc4e709ad1b5e02980850d324b3431e86412126425c38a84eb25760f5c36b873ca54f45fc8478f6920c606ac842805f27a202428bfcf69010a4f4c8bf84f90a3a147c84c9023255a463443e87f1102e4a9a956c2e305de4e1c82852a7831a4ab28e1c2e90326463443e93caa31b19ac8e1517fa7a63da48c693bb231a4f4c7b4808527c2408c8bf92e5213219ac9da807d037202148db82e30602414410a8245109221f447c8699254e4d3c2b852e5a2fe4f4c9f0902300fa46347b48305266a4f7a8bfd3d327c2408c03e918d03720ec404287f10fde45fc43e88db20a223e442382150cde0914171817d00261a64953863d0c82190c84b92e520e94f8e1d383c4a7c33da49f0818d27bd4f869e980850fe21fbc43e88db11f2211c8bf90510cde4aa4940909905c61a248d1909726bb190434c517f8fe221f447c918d27a60ec4042821d00fe1a341f7917f06064d728c6d063231a3da40d293df81223da28c6d3d307623da404287f1231a21f402b805d00b623e482890230d1a0fbc9eb935ca31b4f4c1d880850fe21fbc43e88db11f2211c8c6807d27be42643359237254e414434683eea7bf021434493a9254e19bc9eb9050a7630854122518d8fde236c423808520464c4c8c69050a6bb4ec484c5313842a19bc9ae518da7a6408c7b481930fde236c437807f2626463299bc6b3266d4f7649187e701214f4e84293d31ed2017c9ef889511b623dc9ee92a501194f7e7b4805f279d4f7604293b724d6425c321907509be4d6e027935aa7a74f4c8425335a36e4cd2980c215061a0a0c98053d990fa4f629edc7a50ec54f6644b83dea7af01ec9eac21d061e46529adc3af010a19b493592cd0c7a4d6c84952f185c64bc29e9cf6900be4f463f8887d112e4f3e04293cd8cda48c28e1c8f9123e470a9e4c085083208748bf93b905c64f24811887d032a4f2e3f8881725594f2648f88f9010a0b8c18190990cd6470a406c05b278a20349d651bba3da1a6483a8641212e0b448dd53b9843a4ee29e3c21d22fe0c0c84c850318c14f1601881a1011d4f0e28083e0a78301f41f751598b7a0fbc00d84470bbe45629dfc4e1037e15c29dec08500fe4b9c82892e9212d4eee02e93bb043a41429ddc05d00b6414481193b9860245fa057c0af0b454ede320926aa6571c54330932aa5971a2c96553b5a00600c40cc808ea76745b493553b18cd64a9a926c7f1249a1a5a9d7d24d0fe14eb607d818b02ad4de60dd9378a65f01f499753ab89a6168a9d4c3b100fa14a41f753a78cfe4e9603f933ca74713ac1ea48ff924a23fa24ac4470b451246248859309294e8632684c10e5d4e7e0f68178a3d7096c17391eb246d4e7649187fca7370fc435349039232240a848c1dd158d021604283f10d4e42429ccc1bd26f30114051537189be15c2904c65724114d469989236a677425c16e82b115f94cc641f89230fce02228e4c06b23914bfe2f08608a5ef17ac8b0520989c24bda438c93710e20d1a406c813120a1fb2160c2e909be0b0484b880d0e2621f448f8754858312d427084df2006425c07d9208810b424404282c100e63da403e90230cfe1b1c84793310d410b060428057212239ac84292ff058201bc038806d204641447f2867926f24cec84781ef03224d261cc81f915b14cee21986a6a61b03ec0c584bd007e0452982d34f241641d2488c1a1097e1542160d091010a3da4982933b2122021497f8f6926924144842937112224c1400e800f003600647378e6b0332400c96f9097261a0cdc16082cb07320d8c00e801904de1884996c6290d414c367b4930d0cf208541d48e6f1cd60bfc18282f921321c4c197839f027a0d8c9a7938d1112236c475861d0d5609ba982d34920a23da497f8057260a4cb444689231192423c8429351213213fc581cb03271f0e8c84d532da11e421497a938ea60b4c1484249119ed2408c0c69349204641449968910a72b177c3014911a10a19e48478f6912220bbc9c7d35121314bb69769096a65b3da49869349210a414402b932ca6f71c543b15371830642149a490510cf23da497f83a900ae4dc40dc816b02d206c484790030062022c3f8887d112e233c97a830d07c2426484a937b0ece425c3d284bf213617f42aa5371a10a4d248288f6900ae408c0409371271d4d4633e9350a71f3da484286790752423c28083e1111a248c3f38183011603c4952537183064c129a4cf6900f6408c9b8908f25fe1a04842801d049a0b8c181934921314dc603d9023031a4bfc986807b20461a048428057003a4dc29c5c03127134e3c045537181164e3c28390990606093297fd2ff012e1a9a97fd063210a015c7b492ff2712423c9c5905104b64dc49ca9022a72f0a841965395a472423a9b8c50126e14e2e8428f6925fe4e243409350a713))) (q (q (ReplayFast.packedGroup 6 0x12141e983d50b86458a241cf69200600c404280b50832423c2029085204603ec0c3848309f2147484c92ad02ae204c48287ed0111120e0428f69016a10648478405210a104483a83f109064264289807f09b1144e0428f69016a101484283f1082241d420c908f090642641d783ef0d1a136682893312551120e9988085075e1a241f7807f20a219bc10a80791fca003c7378e6b048a090c17182830ece1da484a85eb0c461c6c24184d907a90b067b48085016a104483a83af0832423c202908507e20b04270805307aa187c28990230a3e4f02289cf69010a02d42089075075e106484782c109c20fc402983d50cc2425c8ed8405210a418c7378e6b0326149427c85190a3a144c84c866b05d21c4c3aa8917123e248c43e8869102e111c19481570b460a8407c85cb027d14967b490630326021405a841120ea0ebc20c908f058213841f8805307aa187c202908507de01e403f8fe520a219bc989883f12461f9c0f78089000a49fa160c0b507e23da4042841120ea10148428419211e418c1d790030062067c160851f00fa0fbc344868d21324d4482842c1a0c63da4801819f006202d4042841120ea10148428419211e408c07d852509f2147484c866b05d20b040ab8817102a21f446d891f10de1d5438990970cc214ca292c0b507e202147b48405210a418c801819f082241d420c908f20464ef41d783ef0d121a3484c831705d2070c56e425391be040e49588b4816b3da4406905100ba021440690510cde094c1d880b522fe423c7b488092006040c81185250a4e1c5c83a919511ee236c3f781e08e2f02140d39226820720248018f6922fe423c081880d20a202143378195244e41d438b8699259a18f43209093212e497c952808f0fde236c42392a92656426238bcf6922fe423c0ca871690133da48bf908f016a040c129880d20a2021433784f903424f143f8887d119e23e448f85530d321a6c3098809204614a484c87510f764e3a404cf6922fe423c05a880d20a202140d093c50fe221f427c88cf1222425c3f788db108e154c954909910124c8a406c253020602d427c917f211e4f247b44809832a1c540428031278a203407d87e90fe20b8c492887d2486220c40488f9212a19a430a90751292424c31f86f70d2d252633091d10f1212d493382a1022918561d38643256d094e05a84f922fe423c7b480850d1e421421e83a90cda017c1f08895111a236c49188f70fce4edc9e29097200649ac8f6863d20ea0ebc02993a2820702d427c917f211e3da404290630356040c30a805700ba016c8289023043a1a34294909904a60b8c8c6887d0fe2024230ad06302060ec48bf908f1ed206ac04280b50c2a252429285290a4e4264335922720ea1c5c8cac053010a39bc7358699259a18f43209093212e13ac1eb91af2631252605a917f211e418c0818f6903560f8c98e4615a0c6040c8bf908f1ed2021405a84f920064f143f887ef10fa236c42386150a52426491b918d20a20b8c9c34615816a13e48bf908f1ed2418c0429003278a1fbc46d88470206408c8e19313101a426482882e3043a01fc8ca4103a2fe423c7b481ab010a02d427c868f210a10f41d4866d00be0f849138895111a41d446d892311ee1f9c34c92cd011e18f48499253254902d68bf908f1ed2021405a8949247242643358103036203f430a807d277246dc82882e3042a0174122884910fa23e48dd4615810a48e484c917f211e1a3c842843d091313fc6974103a47242644a480b522fe423c7b49003254e42149dc905100ba02147b4917f211e400c0d09239213219ac9139075278a1fc443e88f90d3218f496690930c82425c92f86150fde236c42380b512924a9c84293b920a2091417187e9124a20247d98f69200600c47378e6b03ba01f41d880f701d212242428181002603e408181130b4612d48d7525f810a11d492f86df0f121ac48e2d09b238a4252953c05f25ea484c9e25239929202d48bf908f060a4a9c8019239236d4a9e05a8949060a45fc8478f69010a4a9c842868900fa468c8e6909720a21904337805d0d324ebc9e252a780be4f449e24949a0463da48bf908f032a02d402d92a720a20244042866f0fe21fbc43e88db11f2211c34c92a90c8242644a49096a54f45fc84780b5010a1a3c9e39085087a140461f4949810a2524828866f0fe21fbc43e88db112e211c94082e323461a24842929d87524f0a4a4c68b0606468a05ad17f211e3da4042906303564a9c1d880b520a219bc02e894925764264344929ca5773da402e917f211e06ac91b93dd107d4a76042908f244e41d438b89eb0dad489e01a929d23d925267b480b520a20174042866f254e0ec48bf908f20c606ac80193c50fe21fbc43e88db11f2211c8f6923720ea426434492bb0396252238bc8f711b61fbc04840b5a2fe423c7b490630356024404292f1213219ac347917f254e489c03e83b10d1a0fbc21f821d1cde39ac3f8887d11f2247c34c92cd0c2618f43209093212e4cd484a91c521361e2492f934f01fa014c275802b235e113438b84890dba1acc05a534fa2fe021495383b1244e01f434683ef0d1e10fc97887f110fa4264335891f11f21a6430992cd21264cd43209097212a471484d878924be39bc73581cb269e01f41d880f709121214074871702f2004c8d7534f8f12) (ReplayFast.packedGroup 6 0x1a4c37d8701212a424c341865b161125267b48084919b1a0c3d292e48a4b42148018005010a19b41d48525212e19044379075007e1304466486f809210bc94b4525a10a0c1c00281c1010a19b49578b0d20ea190c292869310de2c6c28d85210aba2c8473783a30732426c3d787bb165521be0428005255e41d432190850cda0c1c0e09003007e0ea427c886f0ade12d4466c3c5243e2202437c0850c86421433683a9000a48c444785df124a220c1e1844f01ea3ecc22f90930cb61b7c358913890db2b9c580875184762bd2292c085000a070480192af20ea00fc321866d075239ac47888ef124a248c441888d078a0f8425a84f90ade03d47d981dd158e17040f24251860e400c04290850cda001403881f721321494847840109fe4bd444a888d1126236c491890511ee247446488130aa212d425f84bd212e41d433083af00920f543a880a104a11d461718301275a408a128c00500e207dc84c821d010a09443158687212a1d4484d873d0f12252459347518df61e6434986130ea11496002830700e2421404281c10a4a205e1f883f70146012483a4525860e400c842800500e207dc84c821d0752205c81180fb0a0e4a8444989051026149240bc00500e21fbe10e8154860f4214183886f20a2205c002808520c60974847840120061fbc84b82dd0562028461147ef810a19b4801908f08020974467907526b24264330871522b24b3484991630fde241443688cd0aaa17f484d8789272e1cfa8b1c085211e100433692cd2126001480188cf20ea01241d78e6b096a4d6c8d78fb303ca07745a75159810a423c2008f698cda4952437d085060e0214831908f0802400c33683a9000a08740389159204603ec280886f07c24264449868b1ed145660028071210a0c1c40b8085211e100480193d5213213fc97a888d124623242a884b5097e12f484b90750cc20ebc024909181420f5240bc085211e418c40b905104ba2b9a584c6b10c75205e0428401200619b41d48005043a01c440b90990d162c24811850107c2224c7b4c90510264eb417182509613400c40b9099000a01c49ea48cf807e47b48b68614902f0214200800509fe4bd4447888d124a248c3fa88c90aa212d425f84bd212e41d433083af00920f5c2278005101b03d40798fb31fca00dc0ee80a501850c1e8319003010a42143368005060e0fdc83a92af212e20340db902301f6205c84c88cf20a2256612e92e8919f233c00248f98d16093a40bc71305d2141c0ab87552696205a406d00320c60014042908507ee41d4957933a860f418c04290850cda00144069023036e23e483a8643060e414412e92568f1b097491b830ba4321a62183d003000a203481181b711f241d4842803f010a190c002806f075239bc7358917111e249444183c3078a113c260909712b20c2c18380f51f66117c849865b0dbe1b84359878d06c5256610e800500de092a4a4c6f72125245e10e830d049e1a1c84a48f9800a4abc2179176901b418c8019085000a03ec4379099101a4144467c07111692036042825d101922d6345933c90df0ea49514815a58e1a5a406c085000a4c4c9748849212e21f495788f920ea190c935480985d24ad23f7c0850cda0ea444983de816b166429a4005810a3da405a826720c6001402f93bb21091c6e346824e800b02147b480b504be4144002871780fe14ce346933c89b30374242c0a51f650556180824a800b02147b480b504be414410e826720c600142429022800b3da40c68085210a19b41d48f69080a055427c83e111262414409888d12461f9c05a825f20a2136403b8fe50116001494944d9810a421433683a91ed210140aa84f907c2224c4828813016a097c828821d09b20014292c15705c6092a26cd085010a19b41d48f69080a055427c82c107c105560428f69016a097c828821d04ce418c0aa8485860201ec1254155810a3da484284050cda0ea405a825f20a2408c26c80771fca121484781950a020f84446892303de1f9c0aa8005011512167b49023031a0214811848520063da405a826720c606fc842825f20a2120c84c85071635120e10e848289b3408c0428f69210a101405a825f20a2099c831868f03ee426428384d9087a34ba26ccf69031a136228cc5ed0a27111c24644d99ed2021405a826720c6121480181bf210a0ea4202825f20a207dc84c92a1112624144098507043a1a3c7358959161210e42708053049e092c30f82e307ae055c07c802b027203262e580c8890b421426c8485213113660428f69030e1014283938a890b02147b480b504be414410e826720c6120e181868b04990b0644689230fce022a0fbc21d259502d67b48085016a0fc42088405083241d4842908f075e07dc02b805d00b64144811868d250907de7b48085016a104483a83af0832423c202908507e239bc73582c103ee06fc270805323b60f5431186270c3e198484b848309f2147428f9099204619ac95687130eaa246c48288452502414403f824e890745642b641f785823da404280b5082241d41d78419211e101484283f11cd6400c24181b90a3e01f49dc83ef20a2199c30f8685212a07dc424887d11f24dc484b86410d2a1bdc84992531f6615c49b58199212107de1d7807d07de1a1484a82150c3e199c737824504860b8c141817d02f63f9400985ed03ee)) (q (ReplayFast.packedGroup 6 0x22020f4c03f0c290556335830b2551044e21483b10a3a0c62084c1130212423c9c0800503d2408c0428113030639ac02280fd02aa18f4320863f0c86425c849907509d60ebc09c83d7235e11d48aa415583d2408c07e8005008a01bc04290850212423c20081550226060c33683a91cd60b2c12e906301ea03cc9628fb31fca0f84052888d1122248c48c88c91002146c25a854d040e036a28dc0fd027249b4282c58707ab162c24742cb8cda21b48dc926a83d304248478191022504260028085210a04241fb907500920ebc1f883d50226060c735886f014603d4811801b030a400c27091bd07a215d409c82cb0b7a07a208ac65d24a50426002851b204621bc83a8505200623e40aa821502260214842866d075203d40798fb31fca029408a803f11061f341e281090019146e2829003030a044a282c005008a044c0c183d50df6408c07e92dd212e01bc0798085210a19b41d48e6b0a360b8c18290990e2614149a383e08a0b0014022811303060f5437d902301fa4b7484b8e6b00de03cc28d830521321c4c17f82e310de41d407a8fb300763f9418e8537020e020c0d68819126e24d484280850cda05549b788f9042a0ea473684f90a0a49940ff85e30ade12d49c6888911b6211c47b8915123a091c34987290ea60a043db87a08df7044c0c180051cd6050c37d806d1fca025c0f78bdf03f617a42f185728df700140aa8113010a42143369399085e03d407990751f663f940f7803b014a0ea437d854f07c11bee10a83a9028a4a3c9ec87d887ab044c842808520c61bec1f883f720ea4ddc0028049075e418c0c184e107aa0f44313865d1606426a37dc15520c6044c842880d26ed05560898183010a4214002905100e2205c0aa43c38092028a128c8e510f1055682881131292400c1e18155000a01c49ba87ef204505560aa889511b623dc04290850cda094437d43c38226418c9b99063000a400c02280710226060c84283a91cd609449cc842f01ea41d47d9803b031e245c1e19022a137063c8114961854204f24a4d05102260214842866d1292055444a88db11ee4dfc828808511f21bee349938f043a001404286fb244242520aac005061e4264038821d210a0ea4950815520452526089819b20c523e600280850c82190c84b92af20e90c3e03881f682b321f442441578f4a1d9a089c113010a421433683a9000a055c8478401061e06ec0d79063204614041f0889511b6211c0ac90510daf09749894159800a01c410e88f9000a055c8478085210a1004089830f035e408c280866d07520f844498905102606ec831909905d205642a8c1ef07bd0c3e042908502ae423c20081130d1e0c3c58684350dae2c2436b8965010a100400280450cda0ea4735806f01fa4b141f08895111a236c49188f71192154425a91e7027a03d493682d1235e172c2e6909721262c4c59486410d961a4a36bc96112ca0214200906304ba4d6484c8949010a1004336926b276e4b3436b863d212e424c34184eb23a24712436c215075220fc446824507c20b8c27c817c861f055c842908f000a4144038821d061e408c2808b1b11f214c2187c157010a42148478401000a41440388113008a39ac07e830f111a248c46493d5213203d427f8b1b0aa212d48f391550b124e0a28ac1ef014a036a187c00500e20214200866d07520f8497a84f921320c3c0be4157800a044c0429085037a21b41f883f720ea0ebc27091db2416189c32e8b03161200140898045037a421443683f1010a0fdc83a84e1241619742ba909b20a215c42ee84f9075e476c2de86271606408c7378e6b20c6097417293131602211418b89050a2a204c97985a302ae112407c802aa1370014848c07101452c0e022806f01fa479c01580cf0b96112423e486d800a06f44369051101a418c5818b09800a408c73580f31fca07bc9a44b0390da41444069063000a06f4586842f20ea094402283a91cd601bc07e80f501e63ecc01d851b279e223c4928883262a0cbc09e451ba36e464c28d839903fd21b60028071037a2584735886d204603cc7f281ef15b207e41c9824a90db001403881bd161a10bc83a8251008a0ea473580f51f6600ec48b83c3911e249444193150786479c936844f08be17343709092901b094400281bd010a19b412e869911de248c41f9313204601bc07e91c88a9f2244183c9191002036a128c005010a18f4321930482270214842811308020c1c801866d0752001412881b52046153c280907507c20ebc024888d124623242a884b5097e425c330909084a302148428113080214dc1289051060e400c33683a90d1e2c3421a880d204614041f0888d12462324581480f87464c8a406c80d21320c14436480d800a01244b28085080213fc97a888f111a249449187f51192154425a84bf212e19841eb844f1019202e0ee80c28ea3111c23e4113800a423c0428113060e07045738691164d149634193da87bf03cc7f24115924a223c1ef4113800a0c1c84781c104a24144801908507520214292902301f62c3421790750c8600fc3a88b09212e13041e28b151102221c2b18923120a2c84407880b02260454150833705c608140a94751810a2b9c07d866d07520f84449890510261d440ab4b09800a423c0e08b0d085e41d4042864312c22594336850721321c541d1909b1292) (q (ReplayFast.packedGroup 6 0xe4c2f691448c2319bc031884710f2184484383fd246118468a688ef1086240c33783ef0d0a184484f48fb88260fec84448f98d1a0fba476c67f07dd23ae06b91d891cb415484482e709b242b21ead1f10bbe0f52308c6fd05061842471c68b247d236e337927e91b319bc94548d7880a4a7a46ac76f23c5234e0e991548f1b19bc3c648d18ce24c02467c05d23d51d5e0348756915b097497148a98ef644f2453c36f22b9228e33d86a2913f019c9af489d87524a8244ac06b25f5223610991d28af71dbc2bd48898eea47a23c3c76f0f0d08be109822e83bf073c0ef43bf874e0efa1e0c3a7078107d60e881f4848f08541234241842a09021f0c3a907c1090e10a82428f3b1dc43ce47a38ee21e8a3cfc7710f3d1e6e3b8879a90ff1dbc8ad47838ede1e0a3c2c76f0f091e863b887a083d310340f4482790fe209a40dc87f1035205e472881691072394471487d91ca22a23ecc87d0fb1201643e88048ff721f43fd47f190fa1fc23eac8db0fa921e646d8894909324344244877921a229a43ac921113921864908860902724ac40947d392561f4a439c92b11451abe49b86ae903324dc40c486d920a246a419c9051065111648c844490d324644564831923220c23fac9250fe91f2649187c88d5f23ec357484991fa1aba30ec8ed0c392116475861c8b0b23542c2483f91ae161240cc8d10b09205e46c85849027234c2c24445913e11121a3c875068d204643b83468fa721cc1a3400d8fa600323e8c7d100191f263e4800c8fab1f5400647d98fb20032407c7890cb64b02406c1d326d50c36032830c900306fc96f47fd8aae49ea3e7c06b26210c661d883188c97100c981422d8c9608b23e6c06b24651ec613191ee8f5f0ebc8ed47ab8eee477a3cac07b239904160eb81048e3f1de438f426f843e09ba3c8c7770f551e3e3bb87ae8ea71ddc3d8424d843a09320f1c1d303c507960e981e483d7074c0f54237843608da119c21b046508d610d82348497087412543d1875e0f421ebc3af07ad1c6e3ba87908a531dd43c743ef87620fba14fc221053d12ce1da84b28463086c11841fb83aa07ea100c1d5040107e60ea81f889cb1dd43ca43d3875e0f4a1e7c3af079d136634493a889ab01ec98443df843e4cda1edc077238d0f161ca91e086571ddc8f2430b875e46aa084c06500d63f72002c2152512090a000c00500024214084806507bd093e015862d049d08fe33683a925920f6a0ffc15d005500061858005065600049dc906303fe10a49b941ff800a0cac9dc90630d1a0c2c1d8806f07de147c9b94085a73a2202000d0510002001426a8429211e0c2c0c183e32702021412e9063000a0cac037926503fe46da000c085000a135421290750c8610a484783f120a219bc1858183119e47b480188f1124a220c26c9063078a000411f824489b30014214908f03520c2a26ac30b000a0cac0378e6b09aa418c9bc900301e61c6c28f937e89ab41441d88005065601bc26a831907de426434284d921290c2e272830b06561d4c28f908f09aa418c002832b036a01bc735808501464de40248043200641d47d984bd081a0774583936b157d149e0da806f0785135619585292132147c847852709f24144002932709aa018c1ef46fb881a233a26ac08504ba1bec3378e6b000a39bc3c69237081a212483a887d09aa247c9764753861600143a9906301e600141958e6b0e351d4e002832b061601bc1d883ef0d0a425418c909920a213661ef808504ba018c14192371086246440084d900091c6e03781b50146004c0be817905fe497237dce6b000a021473786410c86425c26a90748d2b171c09e430b8616139482844d981ea13621e2c32b01fa001402280850c860e9c1e2430b87e20014214908f084a41d434a832b00de0f8c37d80fd24ca05f40ffc3930bda39ac07481fe848b19bc10a830b04891bee1f88085000a109483a866f0852423c80181e9097a220c49288cb0aaa233c12e880f20c508fe002842520ea10a484783f107c6021433782e3000a0cac037869502fa05ec07e81ed200607a446788810476248c3fe80e91fca08fc06f4695810a19bc1958005035e06d4801906304ba233a2a8c58b0925139634684850009135602483b10cc21c441e984e509aa1252242c07126790cae1958005043a408c2a88069090a42122a8c0050df60caa242c0710e350cae811905106561544847819120464144195848516110f161e292bf096a4b6c84b4485800a0284242451b8dee1a4a128c585068e094446c44858aa2423c002851b0376400c1ef80fb00ce04243a9800503de4a4c4098905100603d424280da8a371544847800500ce042403982150a35184637786110d29146e00280850146012407990751fca103428d4551800a019c084807308521544002937925ad154600283df000a019c084811321320bbc10a800503820424214807326f2028c07a9003005a01247d980fb20ea07bc1d38153251e1f3c408432ba0464144042906304ba0b94940883f124621a42a8908f032e0caa3a9c3b10ea600122a8d02320a2418c172808504ba4a0442289051026019c084800502260c5c95887cd037a400c07d855102a51f36828906305ca2c023a9c4f90a060c6484c46fb8212185603985328a370e9c0028085005a011402190031f6603ec30a928f2406) (ReplayFast.packedGroup 6 0x342c886110a0a34841ea91bd1242195404a84ed238e47240318b63210e14549b687cc96c72d8c80f902d0bf612ec69447cb8076400c33687ca9ff301c448d4b379f52409c810901f0cda019401d87cb2005021604281bb00022cdc00685910c2212441ea91c5012a246c8dd91c8810b003459b80010b2218441ea91bd01093fbe2fd8d2d88b6340e01d90030942336e4348884966f000400685910c2201cc18c88f9212a2cda5f0cfad1f7e2f847d54cb585ca0974617478da04e407480f902f2036190c031878c966f000449591bd010a06ec18b8cb5166e01845b19077213a428c8298be18c861e3259bd025205e406c2fd82e71a05021659b806116c641dc84e8fb50a2a00ec042900296c707bc2fd8bdc966f3ea481290271ff2474c80f80a503d200dc22d891da316030a2c8c91d00e623b489c907708124272006c049001a16447d28b37037a07049578fd91fbe3fbc16e81dd05622d8c40681e50b960f4259bc6110b2200340008fe7166e3fa45ddcfe70c223f6c82c8fe30a0200042fd83d51a592cde7ed818312463f8c03485010cda0f84449919b0bf6154a491cfdb06323fc42818d2e8b23164432b8921a0b22cd22c8c00d0c222f8449091cc86ab07ec2c883549243000402481bd03824abc49184910a0a07948de89210306025448d806503de2cdc5cf88e50f9a22444498bbb250e0b8411d92b892430b747fc901d205a474c490492385ba3ec48309001211a39bc49182b103ca172c66d469d8d3a183c34d51d19f5214047da51cd97c247340dd83d523a1477e2f181faa3b73ec40ee9000a3a300040068611012a12448e8891b2391474603180010a0a07948e887cd11224a1c28a85fb1a5a2ddc28091d39f5207747fc45159f6a145481251d19f6246bc80081dd16ed47365f091cd123f01c448f51cd97c20f545f0800d0c2200048e491bb238b407483091c520c946ee8dd82e5204a409c2fd825d1881472680d904f238a414a8ddd1bb234209748139089238b17ec2808d2ca377310427491aea37319743a851af8bf6421a8d0d065213a09748294d3189d6453a5f0c00d00921844039831911f242541f7861f07a6111c24985eb0bda34c40de81c1255e0b7418b91c5173e2f345f08bdb239a1d3c8374d31800218440068073212a0fbc30f804907a6111c24985ed0bbe2f7c0f7902b204a409c37e85fb1a61416603988ec801b4164039800d092219ec99f5059801a23b432b8b3486ab07e40fd835306aa164c08291a0966b228c248400d8c22000459a807300e200348474b35830618440008b351fd241648478fdb037a070495788f91fb23f7c7f789591fb92cd63088001166a247c0065051a416187c99e4e699cce39a42d14bd1a04e0ff4810400d91f6070484981bd030646ec1d483fd00ca409c7db9055200e0b9407d81ef014a00dc10a815305c2003259ac0490c2200041f7831911f2425430f937d07a6111c24985ed0bbe47240e0937920a246bc4068333237207bc59a82ef215a104c8514b3597a22cd45e981dd0a7e3ed28e4c317239206f4957880d05ba47145d391cd203a3eb47fe906f209607741778b34a39b2f5418f8bc8a38b0c5c8ca91ab231a47128e4c31720a232d48c68bd5238b30dc12e91c383de409a8dec5ed03f546ee0c1902111f64224849904f037a4abc8008959211946e68128413204d46be8038413200946ae0f7901aa32b07bc80e518d85ca0b9c817517f8faa211a8bbc45b23fd45be9c891fea2c73f8c1f98fe0a2bb021406d46118c22004c03788fd013618428adc843048d45667d5845b209945568b690989fcb3f94844840920e50c1e1838842a27b3edc2048faea273104c2039078a1374264321803f11e246049f146118d4e4a5c30848af915e23da84cc6430d2d425e14184a50486056445850958d0a0fba849d06707fa4182847cfe907fa3f8a842cfe908123f8283ad05508124132308d07507aa000447d85050c2201bc05180f5036a06bc7d690651ffa07940ee85fb16ed41d6308806f00020fbc47c8685125632d4831c1b5014541667f384131fd14146829841320a932d68358fdf20ca419c82582830bf6104c65a5023a57a1f3a801c45b23e53f961fe83f320f13ece8299369214539be227845b08ba41cc8458e6d8cba0f4a735c0fd11f934862c88599091d33762fd8c4092470c7416e90011f62248c8464b09988224d45a34b07818a00aa581c0fd24ca05f41c989498bc6451249bc45b0076190c8b791f2926b17040f248fb91f6421c1fe909c925747c42ef85508c2301bc308892591f2247e248891b8d0e4cf2308c06f01ea028c0d79297063a0004308849107aa14140f2891b1146195c329865509020b74279891d123e17ec8028fb52142248e0ee892185622d8a48fcb771a42337469481111f4e116c7ff491d923a421c1f99076923b101c1fd90729237246c8028fb520a6427484381dd04ba0ff45a3491b8bf623ec6208b7711ca097480381dd1f6d23967fd81dd1f55184600083d907de136447686670d0a239448d905304ba184248dc00108260004622825d20b21bf469a48e59fd241547db88e52152018c05282832512091a48cc5f10ae5245e2dd817e922b177c93a490d8bda0e5c8a24905a00e0ff48004903a30a0032308cfe7213a414c85180630c2248da47ec17902fa))))) (q (q (q (ReplayFast.packedGroup 6 0xec22d878d110222ac1e084a10a72151c571478da73a1f2406d80f9273d15b6337864323da1bec12288f105c646048db878c860f01cc07a83070bf603f47d78fff033a07745728935156d0c1e1838178832f0034212842907e200040cb909d20ee19bc321869911e246041e180f51f69065e000800d07e210940318429173e065c2b680f50f96419c46990268f9719bc49288f111de46048a693b10f960f0c7d482e51f591f2e80f82e520bd15b60398e6b0ada2b9a3c6c3c31f4d065e3e5878d062e065c82f906f20ce05563218154832f46340cb8adc8f9701cc031821501ea39ac3fb856d0f96252c83c90ad1f6e23f491b80a5007603e48bf47cb8cde018c3fb856d129623f407c8bbb0f961bec173900c9777018c10a90811ffe3ebc91b80a5006e45fa5cfc0a100192d8e2fd84a4902b48c437e8814924b1a6434e86410c861bf4383892520fd2c1699983c2926f19b491886432591249683e83192105247632186988fef419c33787f6923316f423b48db9f623eac7d787cd0c8647f4477926a91b3018c05287cd09d22244171928702f607b406d48af8cde24da183c17d03da0b8c18347cb8c860912183d079209a3ebc031866f2762029418346118b8646622fcc7070bf21294457869c8adb15b480281a91ff915b60cd819d20c9003600680711249062e7ff818b20ed14968338fad0f96417a1e1c03b20050c6638a8524828b19349f1400d8d4e05147ee8fe90c223f6c1e1800d00020c647f180f50ada3e9412e8fdf0f9a22444348b0d030a06447ec8fe71232128422d93bf1fc12006270937c8633019c0398319212a3fc47f686fd11b23f7c07a937901463e947ec80491fc206140ee845b157e236c5824145801a03d40a283c30c2200045b18061123a200482a91ab1f5619b40528bcc90030004308800d078605145b1856d01ea247458680610f9a223c448889323024a1c1708b9f1776036c06f80030016029411d815b1f6e47440c28fa726f220042b893bf1f7a12d45f0864127c52eee1e181491a5d2e7e0308bd101b602940c78fac923b01847d881ef014a247406d818503224e74800908711560114737891909412d8e00680f5028a0f0c30880012042409c80d8b371f5201943e68049014a2244943886901b62c3410384a509421c0c2278e6d20512b3e2518697089e2eea48ed1bd159d05161e1800d0c22000403980a3005a01240218045028915b62b68b63173d05168de891d00c234a40f78bdb135e05144d680a5030a3e9a694c1ef159d2e7e56f8c3f02922e7a48ed027203e3ea48e980a508b624725e8d1c3232a09748d5456d95be30fc0a58c2e87870f0c00680010d4e423c6949084878715b41e18b3580e2471a1e1c56d00e223e4006800107863f92565c7d101b9248e024865707a515b6353856c91a7063c0f791bd1595164656591df15c915b649180010c2200342c8856d2126234c5e849058b261822469c8d301ea2cd2469c1ef00c23f9405280db100620cc2b993bf0be224140c281dd041915b67f280490146006c80e8bd100c20b94816825d01ea470c59a818f014a036c40182e102a603ec48284e10ada04e42e088d2a05b2f441728bd1031e07bc56e8b631595409633786792111407682783fd20a92cd67db83fd1f61248e0068611000201cc18c88ed212a0fbc333892300c2028c024804320ea44f40528b350506407406e82ef250e456a80ed0ad0812420259ad0a9081241f2491c3c3124523ee33e86a48b230034000901d11f6164432b8b34900b20144584b3580022cd447d501d8b2234a602480730145003607a800c97b30dd489d4bbb8c7a0f4a5b9c3e11126466c2a94b63872607e2404c2e509d11fde82f8ffd20ce1bec83240858cfa4dea006c1830c2200040068085037a07045dd8b630fee3e947f08fd908b6077440448db8b960792404c50503ca46645b947f78c22003404281bd038200040c18bbb16c620245ec8001037a236c24887f708b23ee432988a297b30004308800d010a06f40c181c117762d8c46d845b0fef00040de8bd90fed236e3fb80611f5e3ffc83980a501f600dc0f783a9237a26b2404c0010c22003404281bd030607045dd8b630fee01845f08d291f6e3ec47d38fad0cda03ec0f792311012236c4498fbf1f560b84038815305c6492a694c001001a02143088183037a07045dd8b630fee2f8422d8bd8923b24748014bd98a0a46f48cc81ef17b12f860308faf20f241cc052866d03de2f362a792308fef3ea4810901f23a6029401d845b00ca030c3f987f723fa22148b74b6380e60c6447688f9062e46f45b18fdb1fbe3fa465a8fdc96c70c5c3c6806116c634a45ed8bcd029e40745f08fb6a03b0e9c052803b135934a68ca91c3196a46aa4d6c0db135a1f425b1cb6320992eee5dd908520b2458a5ddcbbb1a52018480e83f31f5e3ffc052803703ba07bc06d87ff10061fd441980c30932083280ec06120e63ec48ed803b08b602940f780c30fe64e7406d4d29a0420fcc80f4bbb80e623b447c913d20ea029410a806312462d8c1d384090076401c8e180fb01b61f4694387d096c7018c7ff907920be03ec0f788da9247409c204901e810b003430880010b2202147d28fe11fb63f9c4918fe300d214044908fe9000216445dd4921807619b480192e107c10216000808520b2) (ReplayFast.packedGroup 6 0x116c06180db040a12820abc001001a085403183f10f9a225c448928710d2224c8cd80f90142025c07a815702b61404107c5fb0322154a0abc7cd1126466c44888690bf6128422d8157033a39ac7d341579cd6055a0c5c03f014a116c405415b9f5217ec22d84a082af17ec250855508b612f47d340f9875210c421983f120ee17ec0ab809701ea3ebc05280db03da07bc80f926502f23ffc07c82f882af060c2aa85530a0213fc80f9081035e19f47ff84bf233a41fa05fc00d001610c4215843307e2000484390730142025c07a91af1f62029422d80bf1cd60f5205fcfb1007640048ed84bd0186462c1e0400b801a000405f815700163f747f48fe71fc610bc7f083f101ea2c147d240df872a0d8a005c157017e00341f88001041e10d40059055209e4134032866d2462223c8c083c301ea3eaa005c3f103160c641f8902507521f34447889711224a1c8fe88ef048e018c00591c301b6029407a8fb680170fc407a87cd23fa23bc44982e111224a1c447918100c6409459b8be10786190c349926b03de1bf438380df01b63eec7e0823b0016056c28388cd1f7d091e0e0815900c6085403780f5060e091c06d80a51f5e190c349870707463f02123d18100c608540f6817902f6499407c82e3048e035c8ec85151f5e00fc7d34515878600dc7ff43198a2a1f3444982e111224a1c031831920ce409c8e1818f05ca4ae218cc7cd112e05640319025063203d4292431980c60c6436b901e8a2b1f344489287112e0ea40318215036e03d4292830704ba236446d418b80c640941f8908920e60c6483081c1031640840f7851501ea3ec228ac0a522ba0f0a0c5d0732112018c10a806f01ea062c7d843198c86097434c88f123020f0c07a88da841f0fc42179053210e0854812806307521f344488897250e083c18c80f50a290c6603781b501ea3ed405280db03da05e493280f905f24012107d0530f9a47f44778063213a468483288d10d3a1a647d9909f0e0e190485283192141055e05f800d0a6e10d40ab8fdd1fd23f8c8128109001a0fc400085fb041e3f6c0c8850116e515b68cd8892841f01bc0008049001a0fc42fd92311122224c8fe8869233623bc25084fd089e3fac32e83d7096a15542a681a9033a13fc7ef8fd9041e3fc20abc00d017e14dc21a83f10002055c82a904f00ca19b49188891112647f4434919b11de13f482b865d009217ec250844f07ae12d42aa854d035206440ce84ff2096406c7fd905b00de083e18291b682af003405f8537086a0fc4000821500c6083c0ab90890f9a22444498897250e21a48cd83a90bf615b418385f9204d0c1e03780f51f6e029406d81ed02f2499407c900705f300dc3ec4157800200341f88b9f02ae0c1c1ea87cd1122224c434919b094a128437e8703089e0be42fcc1910a02154a17cd02b05f240a21eac537204207bc0c891bd07aa2b5a183c5fb0001055e024806f01ea0c1c3e68891112621a48cd85fb094a128437e87070e06113c73585f90aaa15340ce84ff2016403c806830502ad17e625a83d70cba198480484bf21610c1e7358fb1014a14dc8d78063042a476c800819d006e0c1c122878d089e1174464908b0aaa19742c8c4b507ad083e05f800d0a6e10d41f88001041e419c84487cd1122224c434919b009217ec0d484a10aaa113c25a83d70cba03d4853845d1f6d15b60c180490bf612842a98555089e140425a902707ae06bc3309007097e42aa107c00d017e14dc21a8b9f041d13f631f87030d25083e000800d07e217ec10790610f9a224443484a509421bf4381844f20d641a417cc65d0125083e29b825d03520f5457240bf801a0fc40008429084a02fc82a905301ea17ec8268fab22b2340a05fc00d084a10a41f88001017e3fa47f38fe101ea3fbc7d241e985f205f20aac0670dad02fe10a800d084a01cc214800100c6055405f909d20ee028407a8fb50786062c440939d0a2902fe031800d07e2000405f8b9f01ea07a41078fb72386029422d85fb01b62014250420f80c63fbc7d4819103de083c9ce936101b6037c005823b02a5083e2fd8191105e083a27dc88510d217ec25041e980e639ac0f4445385a213b20f4c07301ea018c10a81e901ea114a0f4c1e91f6d114e0c58fa7032f17ec0ce819683170e9c05283c300761e3444040bf80c60854006842508520fc400090791cc239945cf80f51f5e02942b6901f031601140f781910bf6036c3ff8803273a20cc8cd88ab041a15542a984a1094a076c2d984b50a0613ec27e80bf08a61bf438381392102205c83e908301f21e9449f91d90f362aba0c5c18b1ffe03ec7d78037014a07bc2fd81dd01b60c1c3e8456d80e639ac03980f51f5e3ffc01b80a500c608542fd819d03ba0914227845d20f60c1c3c688ab119212942aa8707097e1b84841878920fd0c1e4a1893512b9091625080c30ff622c20f4c45b007602941d381e90f1a12d425e87f3200e030c02281db23cd07a61d380a508b61e341224197a6aa07a20aac00d084a10a41f88001032e2e7c07a8155213a41dc4578fb482ab03d4183859102aa409c8e1856c848b22041e0415580c619bc32191ed048a23c447782e3230245341e182431f520a0c0aa8fbb1f7e055c2fc8fc08b23407c0f7856d832217ec2c8430780e603d40318215060e0e9c2b68fb7014a)) (q (ReplayFast.packedGroup 6 0x444401b8fa1268620be8828805881644722c9c0371f4220142c99129048a42cc12b826121a643a426a818d208d164e01b8fa1100a097c133826521a643a4859882f00f6411c0c38592905f4cf430f8234900b00dc7d08805222220bc894825f0e2e434a417c0371f4209148598257274e434a405c42307a51e3601b8fa104be1e32402c0371f42200e338805f005e0b0491847ff806e3e843fdc3ff22391fe602c87f8859300dc7d082c92166095c8698265225209848748033225e135482380371f4206341ed91c700fe44447fb80371f42016488e83ff0ff10bf601b818d1f410b2601b8fa10ff643a416490d304be0bf23fdc0371f42099c17ec24522510b267a78f4b057f0b2411a92770c3e188415f933d0032093413782fd06c51fe6160830c85930b2411847f788b630ea3f9c03f055a08ba3edc06705ca4ec2359c8b70b09153e2a788f08d3b04bc8a1455382c204121eec06f20c5091632c8234833712ac9284197808219440c582ad11161f6c117418b897a4f8a0acc665046d00de88e818b21a600dc0388197220a10240ac4197832e448c01b83f10316434c038804926c6028c89483fd20a244442ad88f8832f00dc0c590d300e2104c0ac40f98cca08d201bc03701e6062c48f90d2806f1a740798ff7223a062c86980f9202e00dc0528071032e17ec891842911f2147c8de904700c203ec0f789af1359065e07c901703ba03cc7fb911d0316434c01b80a5016e01c4122844f08b64414024842507a223e440687fd16ed062e07c901701e63fdc0cb819b224603d488e8fd5033a07742fd86b32222154c1ee9047031607bc3fc88330419154e0cb911d01ea3f540cd912301f2405c0ce81dd0bf61acc888806f07ba062c3fc919b16121fcc0da90e904ba154c89484f911d91fce55f89351615062e07c901701ea3f5401b80f31fee02940ee911d032e062c0619105089e0124185892307a242cc894880d04b22d1a359c7cd112220c4108419b832e066c217842908664414888911d22521f34359888e8337065c07c901701ea44747ea819b21d2070435391290fe60614823929710de011c882847b2166116c12c8c3a8fe7405c7ea81dd15be2afc12c81e321660de41aac0470461066e07c9017033603d40cb80f31fee1a9c894825d13ba2b7c4ed8095013606dc1aa9365208d065e0cb911c8fa300fc1d380fb12064c320cbc3f101e6065c891841307f6101c8949111220a01cc47686571246228c3e5c5e526ad065e1f880f9202e065c3539128832f0fc41fe8409222244140398049255e21bc0519133208e060c0e0895921d103e602280f9224606f40cb911100e610a4051419781f2448c02280f31fee019407a911d1faa1f2c3e890d31ff2065c186912e8fa303e4891911d0f9603cc7fb80f51faa019402281970f991f2e1fe83f3225212969049104832f0294447889123024a1c06d81ef208e4a5c4378433220a0f0c89440f981e63fdc0228197208e06bc3e5911100de03d488e8fd50bf60fec94a80f921a63fe4897830d112221a425286fd02b3471c89440f9814a0fec03280fd035e01bc02286790f9a056c4488893112e116c943919b02b2441406d843103da44a40bb926505c613e49d882592166199407c47cb80de03d488e8fd50bf60f74051454fa34e08ba1eed11d07e2109421591051a5a44a20cbd11d032e44a42fd80f31fee07bc0a1853701ea3f5405283dd222201cc21588ed0bca14bc8de85890b3247c423e8bdd1246101c88243dd80c20fec280854f07b9065e0798ff703de018429b841301ea3f540528197222219b45e6419780e6065c3c6c53321a5065e039878d084a065a3c6c23902864de43c690e88f374ccc9f14117910e46140ee81168f1b0c5c65a46d7824e0de42e5913a832f44748829123032e190c337869911e21ace8c083c30d3b03d47ea45f980824f8c11784b512c1065e12c825d216643a402381970b27405c1668230890319bc12f824288f711ec2c5848082af00fc0ab45918c864ecc1e1456da332111c2c3848c8a9b19b41fe9231112247f443488ef159d14968aa83c289bb13749d5415381f606240a94515896a0a8409d44a180d24a721eac713257e1d54436888687831acc0564319852e0b5a183d16d0d390bfe478869285f3165c2d0848e848f13ac1eb420f8d6e02b6056826e8017002c038891b0922185400541a988a22062084d16d0d2503e60ad854d089e1642064c67b25f102fe22c91f2801b336c251400b801a002c21580bf1fba3f8c0848679001a10ac7f184331fce0fc400080c91fb61404107856d07c10326000800d08663f9c2fd84311fc210ac7f183f100de03e407a8fa50076116c06481a9033a3f7c7ec91b705fe49945818305228a3fc42c3859309fe11e46a140c980de37c412384b5097a3f640228b0301fa04e44ad895f1622032401542478aaa45cc1e0415b8f9a485c25040f9830606bc07c8fd8817f0034005842b017e413c03280010866414c1f8815b203614041ee856d041d056e00680bf001610cc8298431209a00042fd80a107e201bc07a8fab22b2029401d8e6b11ca091207cc03f097a155446588c9230247f49c893e2817f002c07c80be82af12f41e040f9801a0fc400087cd1126466c4488869250e223c3fa889700c6085421980f902ae03d47da80a50076) (ReplayFast.packedGroup 6 0x3f5430cc04d04690cb680b82bf21a600dc7d080311fee1534874825b00b2067c04482412252195c06e867b0fce47f44a54241857e434c2a690e9006e3e847fb8059202e00c412d819f01121fb48da87e9234e1ec48598241220a0154332832d054208da120c54d21d200dc7d0901700620afc869825b1fee01640cf8089253223dc208891c82a71f9c9b0914d0fd208543ed82e501f6186412088eb02a5153680b854d22520afc869866f006e3e8412f80311fee0164468808d253223dc48e91050d3218f43228641216644cc02a895a8f1b22bc046454d806e3e84436878d22220afc8698acf2166095c0188ff700b21ffc2a6808c90db0afc86980371f422b3c859825700623fdc02c854d10da023a2a6d39b0fce47f43f49181057e434c2a687cd222115362a686c72245153601b8fa10062153431e865713592b3e06e8abf8cb248124d6c18b22092586028879a8bf319442fc495d8bd24512455c0371f4200d425a84e311564f8a38cc719053d252e34f80371f42016421183f11295247e028866312070b5411b48ed917e1422464c04f07a1200621088009163199402a83d68d37191448f42bf8d360afa35bc6b704dd1a6e06e8687049a00dc7d0869b0c421bd42f583950f1e232489486592166098445848c9806e3e8413388b08d370374343933d001e00dc7d0854d22520994464454da40a037215fc0dd0d0e3fdc2a69129238e01fc12691110d360afc3f491a7240a232e06e80371f4218f431086590caa1bd485991330bd60e54019822f055e1e3c458c3a321d11a6e01b8fa107e20fe445886a28a9b3fdc01b8fa10a9a22bc15fc0371f4201641648fd5057e42cc019808c857f037434380371f423d3c7a5804d267a08d415f807b0cca43a48239105032600d4047454d806e3e847fb8059006e3e843f391fd01ba1a1c99e807f222210149e6430d92060b2601780590119037634d895d208e232c2a68fd5225e03748948669059200dc7d088ed00ae017402f90d30122444488e86fd0a4a4414186851f084223e2476c8cb11d9257646580371f4215347ea802f0592016c955869b919644bc06e91290cd20b2494c88f7223a1bf434d495b859e08da4a5d2312221249601786690dfa247e926808c91a300dc4578fa0919700dc7d080dd115e44a22a6c0dd225200dc7d0854d115f105c88e454d806e3e842a68059115d15362a680dd225223448598645119644bc33482c9006e3e84481808e8a9b037489488d1216619148978669059215344768903a5324baa2a6c54d222200dc7d0805b00ba411c86981a5277243a2476c8cb059200dc0468fa091a3232c16480371f4203c47fb805911a1239601b81991f412346046804d253223dc46848db85061202465c0371f4200cc01a90b3220a1994465454da25e03748948669059200dc7d083d900be48c490a8891005a00cc01a803110d242cc88290170cca447437e881509461534320844f087a44cc27183d691a344bc06e91290cd20b2411a863d0d31205633488148ff3014c69847f790ee20fa252c0371f42105420584a522451e6e32c82cd046d19c615787f88b2719448ff40dd81ba3f54164912f006e3e8488e87f72246105433880dd0592164c9a1879a8fef21b43fb47f98c9e08ba3fbc2c901ba164c3cd86571faa00dc7d0802f0ff21fbc888479ba23a3f5401b8fa1220a11ec20587f68b271e6c859911d07e200dc7d080dd1faa00bc2c982c9225e02343f4918111b2234488248d98ca245da468c4230ce34444338802f242921ae33f86a28f37196411a800f0f36471c8694805852e0c523cdc659046a014480b8055220a08cc01b8fa101ba3f54017880521d221b4167934d2266444432684c10f3520168978673202e441406e8fd50b260b2401b8fa1063a067c43587e7229a1f6c8238805223a11ec401845b22222b8499781ca900b00dc4028fa090d700dc7d0802f100a023a419c86b0651164e01b8fa100ba016486983db1fed0c360d3912281bb4474164912f006e3e8446890e901ba434c1ed8ff71066164c89181ab01221f9c8fe830d274e44422c9c0371f420f6c7fb80590d020b248978843220a00d404687e723fa0c3488884270b25210e32b9206906700dc4198fa081bb43a4164912f006e3e8402e867301e23fdc14182431086211c943929901ba000c4478089081610540cf91052246482480b48d385ca30ba419c3ff1065234688e82c9225e00dc7d0886d074644dc37f85ff11a2434c02e88af0ce6425a468c68107b64e9424848cd8cfe108c94848cb806e3e840168033119308d485948b18cae4412457c0f11fed223e339805d0506023491282428ff30b2489780371f4219c490a4593988a0b2689780371f420b240168593225221b44478fd5009e013402591052166405c12b82610ca2434c874868107b613547fb904700b20bf404587f90fd244448c093e3031613048919133084e4a42455c40f2245223e2c99129001e00dc7d091c721a6095c85980510cb2405c9a691110332200a3f7c67f084e1a923c6c0371f42061c0d09047265e448a2c9c00f006e3e8412f826704ca434c87490b300aa01440269105202e3f54208878d2222164c3f790468b2700dc7d0818710050b2689780371f420b247ea859310da44a412f840521a61c5c88847fb8ff64442436c7ff1067))) (q (q (ReplayFast.packedGroup 6 0x122c3ff911082af000c06e80371f42055c24587fa82af03740018157091644420abc157159e44a20a2c4c10289055e01b8fa101860b540ab8251202e014448f82cd226608dc32081e084a30b5406e800302a6434c01b8fa100ba030c140415785aa0374001815321a600dc7d0805d0186055c15f82510186000c01b8fa1123e03f4899864111ae00d401791051faa02ac8d942d5806e3e8416a81a521d10b5601b8fa105aa0b340cc901685ab060c17e904705aa239480b42d584a200dc7d080dd0006054c869805d0186014407e82370c7a0b2a128c0371f42000c03a9047031a000c03a8079222200dc7d08acf225210140ab80dd02a6434c12880371f421014061805d059a0afe80b828180624bf2128c0371f42000c03c9111159e44a400780c3046e18f40f0c665220a00d446b415781ba000c0a990d3208e030c40490e88187000c06e80371f42054c8698257018642ca0a9c0771235030e06e80371f42097c55f9128800700dc7d082bf21a6054c001825703c201448594003806e3e840019105006a054c15f90d31fee016406e80c3011a1fa48c0815704a206fc89192bf22660b5414091290caa4812140d29911ee09fe337869884a3030c01b8fa11fee01640019105006a023494c88f704a209fc48e912884ff0afc86980371f423fdc02c80c30006441401a808d0fce453412893b105c6055c3f491a702a6258485983370ca20a84117425182ae030c01b8fa11fee01640019105006a02343f491a702a60afc869860f0cde44a44b090b3045e0a8419b80371f42000c882803501863fdc02c808d0fd2469c15f90d30cde44a433388cb0d41082e318874282af43a406180371f423fdc02c8003220a00d404687eb1062054c0d2831706fe0e341c7815703b6082c10881ef208e0c340a980fd018600dc7d08ff700b2000c8828035011a1f9c8fe82bf21a605dc0bd807d09f2444433c83e082af00dc7d081a501863fdc02c8003220a00d404687ed236a1fa48c08153057e434c0ab825122664afc89181b32636411a128c153050209fc06180371f423fdc02c8003220a00d404687e923020b549f191ff0b5e054c4558157034a1fac41891a71e923d348fb822f06ce0a8c193820b042217540f7904701fa06cc09f9123009612dc7ea845504e20942193c27f006e3e840019105006a030c7fb8059011a1fa48c082d523fe113c0a988ab064e030409f93071fa909fe16a80c3006e3e847fb80590006441401a808d0fd2469c0a982a104fd0c9e01b8fa10006441401a80c31fee016404687e9230247fc8d3815300a2012c8598fd5018247da18bd0e9064e055c15f90d31fee0cb4823831703f20b940f78b9c865b030c01b8fa11fee01640019105006a02343f491a72302054c07e81b322464afc89982d5123e22ac859822f054204fc02580f6864f00dc7d090e9034a030c7fb80590006441401a808d0fd620c40a981db041608440f79047064e0c360d9830d22450c9e0a98ff703de411c07e80c3006e3e8402c8003220a00d404687e723fa0afc8698adf0f9a44441f383e311f90c362fd911c85ab000c88281530ca20a0648f90b284ff08bc16a90b282af030c01b8fa11fee01640019105006a02343f491a72302054c0ab8051216619449f18515045d055e06180371f423fdc02c8003220a00d404687ed236a1fa48d3918102a60afc8698157054209fc82380fd23ce17e425a90b327c60b54326913284ff064c172832682af030c01b8fa11fee01640019105006a02343f3914d0fd246040a982bf21a604ec93984b5208e227c9f140c3806e3e84417800382a60afc86980371f423fdc02c8f491e9a014c06181e102ae448c9049129000642cc019878d02b71914019866f00b21fa43f391a7229a2234117848127620a341b3827f0502036e438884b04f5000e15f90d302a6014c0f0815722464824894866f09c200dc7d08ff700b21994458880126fa113c88883f1223a1f344488897242a056c94387f10006036c103809083c3054c15f90d3006e3e8412b825b04be42cc874879b2251055e0a981e122524474252815683c300dc7d0841902af055c01b81e11f41055e01b8fa1253223dc0ab912908320cb20abc7e723fa030c7ea815300a60afc86980dd1e9e3d2c32b911d094a1f34888842310164df4237848709ad030e0a98053057e434c7fb80371f42055c894825f0cde139c69891330c82030c89184190619030e0ab912902a6014c2738d312266190415f90d3006e3e8412f8ff7014a00bc02c84e126fa0f44332844f2166030c3f4878c818700dc7d0802f0fea469c0618671045e076c87482a1037e04ea273c2bf21a600dc7d0815722523fdc12f83f105924a6447b832d857e434c33780371f42097c0a980530d3218f432286412166240c8994157806e3e84017815300a60afc86992092246055c88886790806485412b82452165055e32b815300a6202c22381530cae014c211937d09ce202c05b847c82a70afc86980371f423fdc02c901700621534874825b033e02243f481532302411c0ab860f0cf219bc8889129265e448c120934322090906018840f0315055e7fb80371f42016415f90d3202e00c42a690e904b6067c0448153208e1f9c8fe87e923020904894832d220a447420587cd22224cbc89181970316055c859863d08b6) (ReplayFast.packedGroup 6 0x257e4af8989040626fa80bc21b008e00aa807c5a10b2e4036064848ca0173b8c7158ebf028a3f947aa4e2b9cf63afc4b08e2aa013067c1568afaa00f23ec2975005828a4c7c70f443b88760842801c5a10b2e1232800c3e30421114e0eb81d30b1e167409c8453026d3ffe297843f11f13ff6160889c9ff707bc55a4ff783ae075428f81789fe719ac34c4ff1811a4a6447b935c9fdf017c13081ab011d3fb60eb81d925b10afe1738c20845b13fc15f4091812208b27f5cfeb00aa01246c94feb9b3e011c7314fe986024a0a7f3c51d06293b3e767845d08b23732767cdd508be3b3a175c26b0ee209ec06d884b104a21543d182eb050d22262e2837b11113f9616782328d6b1dec35a85a28167171c05980ab0b460d4491e4173a2d6012c7d6416f82de05cc0154fe38ba61dc40e785ad10253f861d783b308ed3f7e1c9816503f13f762f4816703f509f62f4816703f905c61c9817103f109e613e833b04f13ede2ad8fb6816b179405a84969fb743dc7cb83f922113f6607383eb09213f561be871a898f12a429e84c6959f17345674fad8b9a3eb27dfc29b05ad3ef609382dc9f6317347d842bb868a0aea406c129101920de1bc88368af716a43fd857a8a1b07bc2864d378ec234da7ddc14301aa07d27dbc12909dd3ed606a80f69f6724ec3cf4fb1824e3eb27d7c0cf22d51efe2df85e10f7e18227d6c37d227524a605b89289f57033c0f24fa987221f0c7374d278b7e349a108c2111a693e9e345824c9f4b0a2c1b14fa186ee1f1416a4f4f90aa212a7a6c0c11fad3d261bb9182837f17041ba913b07221f0c2f081bf074939be1b98335074939b603b824a9cd709ac3678e65818209ea730c26b04760a1a6f8d03f03de3fca48ec91d1259350e3768cb69a6f05b418a4cb78716176c3d04be18bc2181a5eec861056d2c361c887c10749219e2f387aa84232c345ef8211191234cc43385d506ea079c5818d2b1a4a1b3c24e8be10b9a45ac89d80b7020e049c66f8cb71a720e2c3dd8bdc996f1f0416a8d05125231125f0cd331a4a127464486cf0b4e175469b86e106de1ef43c2892f126221443f088830c0214e46978be10bce350c2f3839106de1b3c1d188d50e1e311465b86e704d61ecc13b875d0ec20964131824d2179350e3d586e711a92f866998d370f7a175469c838b17bb202465b4bcd889a467a41bc12703c51fde24e87f6904f197c11a480b8b721b343db8b0b0f0908465868bdf042232d46448b791a6e202c0608d250b7a2f6c69c838b0bb61edc43f8927104a1e843768cb690171b341b6880b1a4a16f45ed8d390f6e350c43f480b904e337c1de880a904f1b342dc876f06da07441b98335196e0e1c1358ae101b6214c428828b0fc624bc0ef8adf020e20da1dec36d090e1c9c413893315bd08462f8818303b60dd40f38b030b820c5c108913b018a032c4188119024e1ebc3f58d25179a322436786e107792f363e2871b2306082e32d820b0dbd0ef60c18a4f149634ac69286e519be34dc015872700ae02548818f9f077a022a586cbdf1a6a2f7458682071a6632242e083171606340c05b8bcd1a4a34e45f08d3706de16d43db87851a8724bc4288ae1196d349e3e29182979b17041ba86cd0d9e2f343e28d269a6318ac9674d2d8b6a1e12694c26b01b5340e2e08bda996b16fc5f0c7c502fd2f765ef8b0d04062de25edc7c325fd2f46438884b04ed2f3635d86cd0d9e460c0678d26977717ac3d54b9f80f6092a494c367051a0c7c11282b5125209f25cec65f0465204611d82f1870607441a3881110ca216c1784b7784760a125b9c90b056d2d1e2e0817e966f119c2c08600961709ac493892f10aa21443f0828704ee09643844b0990a61f8c0ef4b058cc6197c2724b03819e45e2571c27d12520af2570c26b04f52b7e3698add8b6a1e1a567c37d230526b62da857a9297111c23b493f86fa079a494c861109d0ae6462885f04f60d1415c40938cb6024a48ec8b7098d240e0a1850c9197113446548fd86d61c9c3c148eb81e6467a472c7b50c15234637687a09197038c8cf48c1820e0af245dc451098522be32e937c9157115423041bf837e181a44fc24d270e1bcc24848978d0e0932448c4ad02091f9645d87e505790bc617881ef0509223634192d090db12ac29648679a6608145bc48378e420b6a179c23b05e520ce2df817e905f04bc16d480b9a5616ec2b291f090131bb43fb47ff90b6219a3fdc931110618023fbc9290f411fd62f191508fdb1edc366887f0f3749bc13b478d851a08ec408885b050d15363a78d6a826b04d489d4515902e24fa273c8b70985134626885a289af17045ec44b78e9e1e7a252c7f708c1121e1b385af0182120608881de88df230449f445590fa24c21e8c66304650dfe27186e4865b014411843278cb208ca18bc5c123110c3611982310c3e003c99e42fd8b8248f216ac38d06660e9215fc05d080619e4047921307c10a260238234850310ac82c42518ce20abc4194091906e0242121c0410ce245d495f41e180ea451a0abc6790485037607f829e81871adc1b140378c8a00cc3f487e7234e4534446822f09020d9c135866f00ba120406193b08007000c06e848b006d030e14683810512216c4084037a222055c85980dd0006054c869867903c200dc7d08033018648520f0c00301ba)) (q (ReplayFast.packedGroup 6 0x6d40ad80a9043a07dc4df852f0322028447c8ec8832307042cb81b50b3a07dc29785a105024032054c043036a07042cb859d041a02a4329842b200e0a02054c15b041a0ec427d8043038207c405484fb032207540508211080e103478541f182b6010c0e081d30b2e163c0ea89bf0c0a2a1c4c88205139106460f88e70815302a474440438086075c0ea814f032238d4037817902ee0c1418080f51cae37241538e730002115c7fb8e710826400222bc4f90b42165c2c7859d1cd214ac1fe806b10de248473141918322010c2d0859700da01c4039806f1c6e096472480c9092d06460c8820c859303cc24741a793123be20c8c043054e0644164845706020c1407a814f03aa3fdc0f885f50c1e028c1088049034e101c054460f84b237740f885a103a6165c2c781d5084a11e430281a70152116c2fd8b7b17c6080c58845f58b3a3a5c93e81d50422104c74744578b2e167472482591c6e07dc29985348593075c2cb859d03aa05dc72482591c6e07dc9c385348323075c0ea81791c92096471b8533043a26fc71e81d51c820fdc108819126790a9e32986a70d42064604e8fec829f011c413404380861ac42d0859701e6124a021c2a70086165c2c783a30c11010e0218045009216842c781d5013a084407984790592064425c8457029e386a25cc6530dbd0b262d0858f08f2075410882c9030a053c3538456829f06140e981d51baa053c6fd445783aa407c0f78ad709322b42228c65310d50b2670a8e1b07e6102470c8e230ca61fba0c8c191030a387a153c0f302b6028c07a82a70b42165c1d182c923f6109424742c9869e163c37086df0cb61c6a153c1d703b218cc31a802a841b03cc17c41f19e36096474941a79d1e0964785415b8b42165c8fa414f83ba3fea054ce6304b23b6a002c0051e1d00de0d3808e800b00146f080f5029e36bc0548037082e10547968f1f017719fc421403781520ebc0028de1009e053c0858e9b1b5e183c05d8e0300b200dc73b80331b0a0734046815b26863cb2085c1d703b2087403f802a815302ec17c80371cee3b7c3288041074e163c2d084770176380c10980051bc236140e681d303b203d46d7840b00b2183c04682c90fd21fac8c091a71062034c2c993e3045e012c22b845106ce389c25c82a7021e044408591d90152036c13d81f1109608342fa88188c1f02ec01b8e770b42165c12b8e9b00fe108e48d849285931944020921d23ed06660e9858f03b2005c7f080d2829f16842cb848f017700140788de0806f00146f0804d0b42074c2c781d901a603e423b4005800a380c31e80370d363a6a01bc60f1b5e017411c8037000a380c05d825b207e3aec32c89611c4e053c03c80751dfa39340c38803208d053e01b89611c4e19643078daf005e075c0ec91b31dbe066404587e9230205147f28f44817700dc10d860f1b5e001470185a10b1e02dc23e81d703a6076405d91b31dbe116c4f18b490056014416440bb805e017404687e723fa45343f482150b42163c05b847d03a6075403c80751dfa39341d486790f9e0f840a8814f17422cb405d91d8806f183c6d7802f000a36140e68e7708463cb420b82650c8a1f3474d805d124a00dc04647cd800a380c34dc0770ccb246c8164423800a380c21183db1d35108e73b86651dbe18f43078daf04ae108a31ec60f0c7a36ba211c60f1b5e017401781d5011a1f9c8fe821108461f3477e46658c1e36bc01780051c06102c46c888b07b61fc474d805d04ae0232307c00501e6380a27dc1d703b2405a002c60f0b42163c05b847d000a36bc2cb80d5091e199476f845b07e210ac2148f2d1e3e13ec1e1460f8b42163c05b847d000a36bc2cb80d5091e199476f845b00e60ec4249860f1d36075c1a7835d0b3a076434d802b008a011c7138e7711623cb445186551e8a0b7c27a82b309823382458c45b04b2102461d469b8c4e28f445184091e5919960398049137e109431383d28c1f00146d780d50b42165c7fc8492859307747134005800a03542d085970e2e123a002c02f00b202942d0858f016e11f474d82150c1e3934002825b207e095c75d8e7712c21964713904d01f62b2c1d483a71dfa199476f40058c7a0b2491280048c7b0ffc20b840b1dfa3cb49a18ede800b029402c8e9b000a3cfc3078e4d005e0b243f487e7230247f43e68efd0d364a0431e8f2c8d3700bc2d0858f016e11f417182e505de3aec001863d1e5a0f0c76f86651cee1a6c38392d31ea119962c7859d0616015433288b10842256c11b82cd09e118f634293410d423b7c31e91768c1f3a6c0178059209e416416487e90fce46048fe87cd1dfa183c8a693b105c64142307c60f0cde19dc7968f4b09b2108c8bb8edea0b30ffc20b84151dfa3cb49978f1ea0a31f9c8fe81d703aa1f3477e807d20020602002c2830ce60012827ce9b01aa16842cb903f04ae39dc32c9205092541361419047a40a3cfa34dc257082e19bc34d503f9d36097c7964cdb99b647fa817c63f04be1a5a816c5a10b2e1c5c246502b84b20002813c5b906e21e12812c1510e9e3942810c41108323b5280fcdff081237d277ace7b04ca3cc2351c6530d453b261088ec9203e0fdc2068ef49d933b2476d84011da9407e77c83f51e3540761fe84091d91406e1d8848c937f075c0ec83af009200aa4c4c3f31db5) (q (ReplayFast.packedGroup 6 0x3fe07f871883e746048d385f8839b014c12341a78c7e146a0cdc5c3088e066a0d0c2b3045d065615086e4832301ac40a418b89820acc6124179897634aa0bbca13134e08144ba414d8a6a18242b94137803e48d208bc0fb033e4a6c41d40fb8ca21fca030c59706ae0d742ce871f0f121e3a02cc7610a6900c60268826805b001401893450b2e4be433f802d0dce1684246402d81924c2c02c865308463a7c2998f231eae095c12d882700c23afc715802d04663b8c7f282a1081e3d5407d900a82171c4c3ab40598ca64c5c02180591b22365c2118da90ca6165c1ab835d0b3a4c94297831b1b76022e17785031a2101660218d9700b2022c24280a580a2209a045c4230ca6075c2cb859d03aa4c940d880a50116114c0078179269a14aa045c2e30086194c9928dbb0cee25846c98da903ae074c029808b027204dc6db84b50542193c389872f121e1dac3aa934309fe368a052c5970b3a07548c9817b00fa14aa02cc043084636a41a7858f06ba16746c6805900c2364c04582df1b6e13c425f82b319d9022e2d08597119a4032030c055104d01660218d8d084636a42c7859d09de367c25e8059008636a4329859706ae16749928dbb0d420324315867f1b661ecc39e8da30a561e2427f8dbf0f32356a02cc0590086108c6d48d8d097a00fc1d38d97042a194c6db864d257e22044438913264a36ec33b87130e52239c3be86ab0db9016602184231b520fc41fa84511b4500c600284230086075c0ea81910062088c32f882700a201347f2800f005a015411982a100b201847f58dab1b5236346db8643081a062c25e8887230a466c489930d274236443898dbb060a05dc0c0818323490186030808b1c46377479a8edb034212f432681170481022e12f90211b9638447518e89263e068425c40619e36097c7494059800a00c432f8233054206447f28423104e015402884f3005a003c02682230086165c1ab859d02161a6c0fb891b0f6614bc030808b00b237fc6fe8def1c0e37d481080a5263d022e7248e3d1c16391c7288e4f0c86090425e87132671016602c808b1e363b5470f8f272042061c99490048117022c2818f391dda38c43218241014b461c986408b839a074c0ea808b042e08645008983136e29fc1b681f30ee22f42045c0a51c62022c6f540a580b213cc0ea81951c4638b470a8dc3204219ac98f84bb07aa0e9c052888b17d205343ec4195811637746f38dcd20424c7c07dc713092d022e0ca8059014a1f4476d8ee7204224448ea808a80c3165c2ce852f005a3fac6d48d8d1b0e36446c58dbb074e4c3425e80fb014a0184281880714d61f22018c1910846010c10680310d36362c0d38da9021636440fb8dbb0a06165c2ce852f03aa13da0d3c043041a1a6c03f82f88063108c0c88043041a042c15380311e36069c03f8ef90a02100c7398033032a016c9c441a788460644021820d02160a9c0188e7300663c6c0ca805b0b2e16740fb8f390a5e069c3f3808b07e2100c47c8ef8834f47f432587171df1042e0eb85970b3a075403d93d706024ee429581808063108c1328e71008608340c881a7085638340d084190062003c027891b1b923bd440187171ccd00c602d842304ca39c4021820d0322069c2158e0d034200c41d784190b42165c2c7859d021639a433682c1094110ae1d78e71083208742d081d70b2e163c2ce81d900a6042c0158e6900f619b471a81950a021284449919b236210f445741a784ca39c420c820d0b2e16740d3807f277207dc7ff41a783aa10ea0c8c0430856069c0c88456834f366c0d38daa8857010c2158826897312f408b442b836a003c3324423808616842c7842b09f6197c413804d00aa11e425c81b50d36108a0dac1b51b56365c12e8d9a8847168427d8827001e165c21144fb8856010c2d08597090a1a6c2fa8d9b034e13ec6d545f5808610ac242869b0b42165c2fa84fb08ad17d6021842b090a1a6c2d08597032213ee0ad8427091d12162428d931b2e09546cd442b8856003c41380430b2e13ec2fa820d00fe01dc93a45f58ca61fbc80745339d3e095c73d44fb8856003c413804303a6076406984fb041a194c25c44fb80ee03da215c1d7069e163c0ec842b0a66209c8d98fe509f61b841d1871a89734cb425c4533885616842cb85330fde4032299c0430cca0832215c0430c3e194c32f933d041b10ac1068daa89f716842c780cd08f1125e3eb93a0854f39241328e34836b06d41534485890a098412d8e56890b3a1412b8e5c88af3adc1328e5c8323099c0c8442b88563a5c12b8e728857097c1328e56854f3adc12f8e84841b365c12c8d92836b099c12d8e96834f098c1338d92832336ac1308e72808707540a78191036a0844021821d00e226fc0ad820d0d1a069a106c4850085069e0d38263203a00020d3c1a71e15056e34086a2808706d40c8814f008602a4353815a836b06440a78043036a02a40ad842b041906d622b8ff92005064602185a10b2e07540da8ff9054e0644108848d08af0ec404e810a832301c410e89bf0a660642153cff90b42165c0f8c3db092506d602181b501e637ca0dac043029e02a475b80d50b42165c24986530b42165c451842b091d064675b8eaf07ee3aaa0adce7304aa3a5a054c0a904c6097472b40a99cba096474240438b2e16740ea80430382) (ReplayFast.packedGroup 6 0x381e5ff8e039642080c5c643578bda0e3c1ab4dfda2ce1e1238ec71d19e537ee93b832d03c537d6112906c9b9733cc6338cc51a2a35dc6a48d5d04761b2c39390d097e7074c5f948099b96319a061c0c310112fce2e688d895072a0c5f94dd58cc61cfa5f9c7150e7e187c8d14a838dca499c33bc5c70ced045e01a8116902b171c91e429d9baa3212061cbf310290086010829d0185269e66189a718c90cae1cb81d30eee0df48b28a8282030cfc1ba8a7f072e17bc0fe8305121a0cac0e98777020202c41b14df3863e345238ec22519390406080871d053d12061b485b309011f4612587d100f6070a6f7c1cf03a22cf2571cc67193a08945714929820e24a2571c36715c51d1632d874481a3172c09280d0926f17b449b4dcd8f6e37345ee90ea906317a44184d87870a361a43dcc65044a326a138c36704e20abc151887a87a30f445ce85289b0b1c846c24d738dda1c26135878c8ce719bc339870881a303440f2416381d6058c0154d4b821e131a56ec26b06ce1f4a3c3c36b0f0d0ce619c828d1a2e2b7468347819f5a05cc09e42a9a27e1e0446287d3055209da5eed1690d622f726a3c26b06de1dbc46287d3054622423f9c7f31a96327c3678d728fe7351c36587f29a8f351c64d4deb8cbe1b6a69bc3950bd637ac37887b2850b0d141458d37050937ae2f5863b0ebe1bcc3d942b5820e0ad215bc28d056d15462c385509bcf47746bb4d878bae361a6f0c36b0ee524ce1a2828b12652f7630f86f4868f2f741a34ddd8d763d2247cc39511f1376e33f863a9bb32c346598385199137561358cb292670c4c11c828690f721ec49987809b9b1edc37690ec9b9733cc1928b209b933e9c44b87b29b873f2493b907082b301540ac4dbf9042218415a47318caa1cfa396c37b0d6e0e921f2c437087e0f9435046138e62184c3964dbb8c8a08ba6dbc37b100e13926d9c5c90ea136be1bd87390b8a13926d5c3791b4536a66c5804705ad368e0938d2d106d15262a48b2088ab119422a89ac9b3f09747be4d478da6351a6cdc6590caa0b725f9c14b028e2fca6cbc65b0db9364e3f087089b2349bc3c04d8d8bce1eca6c5c2d71a4e08d26c3c74f0f452a1632986a10c521b7235bca85094102c605886b6950717340e98acf15061ac41954d858d7614a2354c7150d521cf26adc4b10b4534de11c83109a5b349c30c82d69a4f0b5c33182da9a230dbc13d8d0fa4de1e1a134c2d906c6088c1348276900f0b6432f880699c3011409c4b7b84d609d258bc5c308ed2c463448764961b0e041c48d1895ff1a2c3b24adf870e0e246014ad79eea3d941318f7895a3166c2c684ee959717bc8b04a8585a23eb20b1c16323792a0e3ba833f065617bc34188d894ff0e3c1d242f985f23452535c6870de928f63768d7894272e2c3768b5a94030fdc7c749c983fa01d48a249bfa40a1a8433e87b2936f0f8c2f2848c9207240c7be49a78476344a4c8cec71e7a098c74149898d1601dc99e49758cfa1d92162c2c506c50be61918b2082cb0a5c0b2897505f1260e8608f7d04c241724bac3150d164cf403b81f882fb01bc0be4961912e3e9c8b8495b80e24c3a4acc5d70d45252629e915e926f050c0fe45499a6615246ae490f912e243a492c5b508ba1e1205ac07b0169248e2e5875092430a2c16b49119f4e4e1c125807b0a61243e9c38e6d0921240e7b982591f3923f614c80fd05ad23e63b087b291d304bc16e48db8e92240a46cd161028113ce39c84f28f93170c3e4479984421e620ffc16303fd2246366815d84d609da076c15d112103ae07680ea8ea717ac3a948d18ab612ac93c48cd8ac20722458c5210add228e3da89ac913f39b444f489d80f64cf2435c5ef22a1212639e82da8263047c098802a907f130484d483182de07f240acb1702a22b5a404caff1a1e05245e94497892e0512403c2d905b6200e028823490032a0c542863a8fe71b346464799853200aa3afc75f0f311fbe02682448fdb188c30f87688fd70ecc80d47e7a05643223ebc04f07ad1f46038824a8f9b02c413744f3878e159c27947c9816e1d423ccc75b0c75115e2e38456826b0de409a47738d9634b2391c72311d11dae1bc913a8eaf1794249475587122022394c3710fd91c7e1f98f6883230ff40c847198cde40ba059c1d301651abe2018fee8b230ff42c8452588121492355c3f7126d1a8e1c488d08857111c215434f8ba20d3a0d3c669034d19063208ff28343193c0d0469b872a34da33bc4ab1f6d199602e88da8c7b00e446c41e9820207a2307c7730d5d17e63b98848888b0eac22245f583122562229c38508a516862ef93568b2701042c9415780d6055a2cec6631fc914ce2d888fc8a470ddc586451b881e4c7a0a2c03f028914061b78ade826b171c09a44fb80a6200227bc069113912e61c78948858f0dd40f342c18cbe0b0207fc2c701fd073633081cc81f3015407c44b786ee349a250c5cd1fa910c62188922890b01fc47c4471871e09f2236c5e30aca181a22bd13b247a02ac8c844538bae12da21dc6890a460fba215d1b908f1108e067880c8833376c6ec85a287ab17b41abc0e922890d3e29c915e867f17bc1cb878e85f305941c9831085ef451410842f58b9648f2160c04d046d0a9e23684710b45091e17b834105e9090619f833d107d07de019864511ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260c12d82551ee535d615682af203135ce25f8c249a8f19e49174d13a45a08ba40ac3751029325e64b86d31a7934366868f6f1f0609547bd4d0d9a1a098412d90569a1b41a412b90bc9a0f1b3c60c452986ee14a2418c38f106133263e2871a998f17040f5482f852e0cc441748e18fc2238239bc22500011b6636c873709c9330e3e083c492831dc413589410d452476299872712391f5e1c581f48d5f1f5c24844f3825e13ca0fbc26503ed11b601986ae85f70e0c17d411d86ea29fa076c11d01d906862dd846c807b00f40d042cb80d60b2a15cc367057132e631286a4928f4acc21c8574928b25144b68209128d25161028207128930fe1ab8c3e996708245a04b6d8a3e2db262ac205158d30fe61f8205040e2b1a61fcb4117fb082456c4bfb974e2ade1028207156d2fce2238a12819b03349be4be38032003c069424f843a093a258c11b09612f4e5ca820518112ef62e985d50ba22fea5c5c5950b3e124a5b6c07d07dd2d6e346863a8faf1d5c1f7447588ea1f5a44fc89f187a14e461f489f8a8a14fc62a45998b32162c44f84f4967b049c0e54ae38b9a13922a9c5950b3e1232091c0130532048c6c544b18962154a56ec30b079e1ebc33082dc95af195432c82d895070b9c61b4a138b9211da4d3c1391b1524a61bc879905b60b6410d813091b3172c23b48c189de13c439d83d2913f0c2c16e487b819a00aa426c297072a0c422a9c2990aa5136e03b884c89a3136c268484f8b5616b42d38b84909b17ac44f88b5072a1eca424cecf00091f5e32e87d69043117c64340df8eee0a5c06f480990122124410825904ca2b5a424c80904ce097456b48219ece097c82548099012208412a826115ad208685d82571f012026833905504b63db234ac695163614e458a478d8cde1492315c62b0c3e1cf214dc29b1f791d6e5fb853917d90bd606782f48e8717542bd42f387020bca38ec5ab0b52169c6a047158ba22fda384c2db0e2a349c42446958a82151c6ac46118ba215ea1e5c5d10a110bee2ec815103e90a7631b86250e8503a6570884d0d450086074890c802333cc14e85eb0f561bc437983910f1e1ddc6b8801112c200840e98375160645941d28bf30dc20cdc1638a831b95008666282fb06ee008217dccc5053a0e442f587ab0de21bcc008878f0dce0d5c6338df31bde25843bb8021192a0f448b288d90b9217141e58387193a08941b3826b05f60d9c5b68d071a1a121c0888820879737bc59e8bb317a60d961b4822504d60e0417dc23b1cb21e32010c29d0bd61eac373801106ae37bc6338bff070e35dc64e836b0ede269a008c29d0bd61eac37883910f1e1ddc1b281d306ea0b541d282fb00420d8c107826f03c648f4008869486cb0a742f587ab0de21bcc1ab8def07221e3c3ad8d7118ce1c241b2837717fe32746628b8d0e3a2a2c5438d7704d60e1c448863b0ede1b342dc885310a22f443f1892f0f0e0aac39381df1aba02dc0608d4907961842384c35705aa381a14ec29d19e50ce665b86cf05d7364c49e429d9af2202443d870906ae37641ba8dfb16061dc41758a1303a2176c46086ed109e0c7c14e8c851a0e08941b386cf04ee2f444258851054a21544978339050e2b3c8b5825b04ba03d47b893931ed9213e42783851939024e2508093159d23066598c771972089436788c11f5a24a48b548c198ee32e43678cc70dc21edc85a484f853a3214683822506ce1b3c13b884b109e209443086a30f6e345c2508fad0e422302509cbb3177a2f4c5f1822506ce202c13586cf1b990bae3b88ba3186a304c6258c1b03a2176c14683670d9e1bb456e82eb127202dc351916b0f6e31a21c2c38506ce1dc46b9480990f61c241ba835716060b546fd880918ce284c2508acf1f5a45ac39086bb020e02dc5714a139bce284c1128bb3191a31dc64f85db1c1921ee3b8870906ae2c0c5fe81d10716330c5ad8d13051a21ec64d836704d62f4435d8acf0fe52d6e1ba8cc31606074c1c6887b193637ec1b3826b14261dd4567916b0d760f047d28bd09427379c3f986e121691c263848cf290171bb4730472984d60a1a384cd7906ae1ca46ec8def0ee2319c4058b6d16ae2d6c50983670e11202e66283570e52202c6338def193a1bb41b487711bb2269e135878d1a292086411882110a2218413b8d850579202e6ba8b8b18ca2ff44d38c9b1986344c3b8836904d60c7c14682f08e531ca467947c98dda0db4405472986ae37bc3e48dc305aa0d941bb8d71171a351c3948ca11af63324112826b0b721b3456f88911c222144152892f0f0d1ca66a38c9d1aee1c743948cc4973b03e45ce927708f5351e6358ba3182631a460d838b0bb6351c3db89390d4537367a782769b8720243e44c958b1e37740164aed9766080c57647c99af20d5c70f833305aa0d941bb8d711c36388c5c68e1b1c32176c3e490711b860cb40ee90108f93089463b8c9f232e373435186bb0fe624e440f913f0f0614cc1598c950f92077a711c7b7198e327c37682251c4608cc19382310c3e1884007809b267a1bd47c290bf04be438a711d06b17ba41a438280009c3f2e34590835704062ffa70dcc13183631a43668dcc9c332e8c5d98bbd18020894394c26b0e513856902867b24c138461b4876f0b721b344388bd1124e0abc3c34e0d86d6382e35191670ee5) (ReplayFast.packedGroup 6 0x38c2004ce2701921934052865901921924004803f020e389c0ac84bd1c6a12d456893e31baa22044458eb323fa1fc40cf8da7008e10cc94b88fb1c8a13dc78b419f80be067a25ec1070b1a1dd42cd84f51e2a13041ddcc4f18b61b2c62b40a58192002401f81071c4e05642c687750b36029433184f5077619b425e8f150982316c62486cb213512f605f916d0d550eee7868f3708b2130462440a581921924004803f1c4e0ea40ac877b0ef21dd43bb821b014a3c3422c8c5113c6277c62991ff189a1af431d88810df2199c8a68f3311ce48a43418e991e761d2c3e740a58192389c052845906171c0c62640a5819219240ac86191bae029446b40c99c4e1dec3ba80c91bd63c42064c3bb0616032220ccf2100621062064c009020e0eec56883d902b203243478435187a12f42608f288193002408383bb15a2389c1ec81590192247c2608c3d086a1b8c49443bb8012389c1dd85590b22032437189291e5d1b8e3bd87751bd5032622d8c4909823d1c74480c91e6d164600483bb0ab205642c88dd916b6247a2acc7790eea37721ddc009020e389c0ac858d0b3613d41dd85950b3e0f6424685950b3e05641ec85591baa123c0a983590eee0d7c3718c6118e61d243a78313186d15662ac85571876310424e8c428dc7198c3bd87750dc61ddc797808500050eee25a803f0c864f8c052d18111e23762004ce27014a002422d8c4e8013029471483bb1c4e193400446ab8cda1c0c84c40098e3e12d40ac8d850062377c33680090d55361673b8f2e923f3d1c0188de88e3f014438f864d88b2313a052ce29123e166c2c683bb09da014471381591e2a02947868659104e3c44326845f0c32375a326c7750eee30ec62885630efe1f1c78c40a59c52247c78a81590cda0294788864d1bae311e07a8c468c9b193446b918111e24d721ddce291c4e0eec6c28dc71bae01444138e731e21371e0188f11188f389c1ec81590eea186432c8439181f311c61d86d3181d36161dd8d8501ea375a6c2c3bb1c520294788845f1d0906ee1a8858d059a06ec09d80f52479235e01d8e2a877738a4742845908b6235c1dd49298cb218646f148d780a21c7e32c8619104e378a1ddc45b08b205647478929187a0eec6c288d71bbe362402f871f1bb1235e0188ebd1e5e235c6d84d8582b216541ac8d851b8524a622d8e8f00a20f6421a8439037a0cb449491e701ea371c03486ab8d56377a494c91f00a224a431282349d1f0b34196492986a2163404b8929018a48f2744c3d90aa538a670e8e291d0b389c6274e2988b2116c71480311b8939ee33e8e3a9cef19b400486aa9ce7117c627419f833e023a181c7790eee1a2c18187649ce3311c61e87271845399e2ca83591b85398e47881a68617198c1854e5d8ef61ddc53548d784ce00d40d288d69c7b4cf4189465f84b64c82185c7790eea247c568873c82b30fc40ac8e3d0616197c72e83ff07f23b4272ecda707e6368232fc15907e238f4185865f1b4a3b342058ef29c7b03e4713c59f0b1a11e401884769c3f38f46d64df39c3e36941fb8da099a348446d384051de505660ac806d0b2a197c2cf848e82b3011c32f83f1014605641d786250c5a08dc1f8835106be33446f38e27252234b677d8edd07e63c320acc3f1008e028c1a8835f1a5a37cc73381589a5b0fc402380a30cbe0d441af8cd12732070472e8d2d046139762cf836111d6011c1f8835f0b36086c0158e691be7197c07c8cd199a237cc77b83f31e1137ce20383f51de533467668ed107f63b6232fc3f106c2167c2c6835f0b36086c1d8865f1cba334402380731cc6053c07a80f308fa467c185802b1be639a694b93990209399e9578e269cc7395c7314e5d8cbe395c72e8e6381f23b7272ec65f082e03e47684cd18cbe03e46d0465f99a2197c20484110512369a713d39903820b6a668c65f081210441db83f106b20d7c3318da71be63c54023807301464a5c9cc81c11c8a38747288eb30bea3a4232fce571c4e36b40238e5d0cbe198c79b8f2f07e201cc05183b70b3e0d441ac858d06be3c3423b840708b23c7494b93990382044c72583151c4a349c75c8f3b05d20ac46684e5d9cae389c1448dac9caf086c32c8dda9c471de43bb86891c4539469c38fe709092d6e8b68144907f3ae47568ec31c261c0c41f48ff806a02fa391c77b0ef20ec45ad46d591fe1c8c36a417989da05e2727c5210ef21ddc34587629c9b1de43bb8e4c96231de43bb8b109c9b1a2428ec51d0ec5392632184112585391e2088ed09bab1de43ba82cf1ba939067138edc9c7b38f477d4e3b8ef21ddc3b1876509f20b8c71d4e3d87fe3c3271dd0231a8d376e3bd87790762376a71bc40500be3da271ac7790eea1cf2017c02f011938c63bd8e2d8eee1bd2715c45f23fd389e2058f0c89bf137c39e4e238a3a1db270fc40508223b3270dcef107f2370270cc2e705de38ea708c2e51ca525d63bc877712e93836271873c9be737cc20684131da137ce76c84091e11379e6f383fd08123b326f3cef307ee3b426eec6630e79336e28f81b72519191e32384bb08b20efa664cefb1dba0fe46d644a788b2192466d84a6827f0ddc6644139827239bc09f4dd98c860fdc9354dcd86ea078a397c4bb0c9a1cba6e5c5bd02fd370e0fe82109b27178c1c781fc9b0b01bc02293849307)) (q (ReplayFast.packedGroup 6 0x30ec3718f2f04be0672004ce27001200343718efe801b0024766800d1df6019400380830872389c0ac859f0b2a116447f8c3b2302097c4788e8d097a069c780400d80123b3403280c91dfe1164003803502b219248ff8881229a19641d3877b0ef2086c1938245002e18ec33e8681042a3c147468f030cbe0b3c758400780ca389c004821b000e196472b8ecd01923bfc22c85530ef61de433d8a610c75001e032800902b2001c7668da51df6032477f84590e0603d46e9800d0785001e7138007007e04243718db082130424064877b1e821a14716419d8e2e3a72084ce27021205163718ee0821319a403286fd02b2190c084869311e246041e181450b3e16542c6859b083105160ac866900ca1bf4321869311e621a45b14109808e05642ca835908524a5c6e1403f800e389c01dc6e31e5d001e1d880651c4e05643bd87790b1a166c10d82ff000e00ec76e8f3308b21a1431d86631e6e00fc78e84ed09763c742ca858d0c0a17ec69d403f8b2a0d64084403b82b216541ac803b1dca042410d87790ef60ec4342863b0cc63ba403287030c7e01cc023815906c2167c2c6859b1db213b47fc8e8b0cde1a4c47a919b007e3ab412e88ad1c7e051407e80f511d600aa0a2cead06a20d7c70b8d27056235ca01fc06502b206ec70b85fb097e06742aa403b8e2e019422c8703008e389c0ac803f1d42051479280f51bca00ec2fd84a6828b01cc2148c3b014609740e08ec0807f019422c87030c7e0ec471381590ef61de42ca835904361a1431d8663007e02fc084c42909160bda05fcea50b1a166c2768e95097634f201fce270cde00fc12e8c4e807f086c3bc877b07621a1431d866300ca056401f810923e500fe0ac803f007602fc0848159077e12d40a284bb09ed051675a81bb1c4102fe0398429273203d46e2400785fe0ec40328e2702b21dec3bc821b1b5a36d46d0863f0e061a141d384590c76198c6dc83bb1b120cb427e88f111de460491d80bf028a0efc0038d8f0daa186c1858d9924ee0a84166872b1b3a09740cf432d865a36b21ddc7030c7e0f0c8c088f10d260cb63378d99061701fc48d42ff80ca056417f8dad1b4219a41858d89092e0f0a185c6e701e22e2a17fc30b0cd2019437c86ad0dce0564144861f065a0bfc0d388ef11e6240443483bb1bf203c46e7845d09450eee37782830e2e3a2a196c0730b3e0fbc079875685ff056403282890cc60c2c3348429065a056403283bb05fe46041e184f781ea37a217fc2ff0c8d0eee03284590cd218fc0ac8f2907760efc24bd18106590eee22c83a70cd218fc37c86ad02b2069c47891810daa001c05f432d91e213f2185c047046a01cc02383b106c20d7c2cd821b0cc60c2c2148e69005603d4465430b9e6e019476e84591c4e16342cd8f1d09da12ec69f42158cce19ec33e86811e023c1474686ad0e26085447342ffa302398a0c4ce4d0005029695f916d23d9019671380651bae1b8c7888ed10eea117c6a98ed108be323c3668d4e80cb00247798e571e1a3b4471381590062013493b8f11046a0a843318f1500ca0b3470e84c1028a029444389130c261b2c3668c8e80cb00247798e571e1a013411a86631e2a187c0188f111da2190c1d38e2702b21dd4032818918e21de43bb82ff0a3a3c5a17fc6410e2619ac477819f833e30444ea86c311cd067e36286d313be239a0c4cf151da216343ba859b1e1213b425d83ba814b190c0a284972302185c17f4009814a00246eb83d90b3e16540cf40659d66099c07a8da68013389c0048065014a062478683d906161b8c78886430cda05642cf859511ae460447884f7065a0b34759825d1d22069c25e8f1289ef190c46b918111e2117c78a858d0eea166c70e84f50982322c6a086cd0d250c2e33182350b3a011c75982671b4d06261ec8abf0aa502967448abf00ca029422c845b1c4e0f642cf85950dc6067c6f140a59d120194713830b0dc63cbc32481591cba3a6405280f10312377a185ce2707b205641858d23087203cc052430b9d12397471386e300120f642cf85950e063a7412f82c91b61067e078848e83134ccc46b40c99c4e1b8a032ce270ef61dd40328edd0cb206240328edd1da21dec3bb80c90df23b9433d86f481933a240328edd0cb23b44713877b0ef2086c33d863b0192373c22e8a5c819301943f78edc814b0f642cf925a80cb3b4471381590cda02946fc806510f223dc37184fd1dc1029600483d901e6368412f8e8b02a6154a032c0652799002600480a51b9e00c46238ee0814b00240528edd0192385c0288ed11c4e209c770845d061502960048e270ef61dd432c80a503131b6c77040c98012389c3bd8775019237ac77040c99c4e05643ba8c0f0012029476e866d02b23b441ec84350872032430f8663033e3bbc0c48e3b1d1506267748edd0c7e1c0c34b88f5236a041c1878e4f12b620fc71f82e305620624194419f8012029476e863f0cda056476887030d2e23bc71383d90b3e16543ba8777033e3a2474584bd82a6123a064c0a500123b7431f866d02b23b44381869711de389c3bd87790eea1ddc0648eef1d12067c74589ed2451067e8fe914d075208543e78d470e9a1d3c4738c750d86314a064c009014a3b7431f8ed10ef61de410d89ed0c761a2c3418e8b03223b92052c0091da231b437c8ee50cf6) (ReplayFast.packedGroup 6 0x3c48c442c3876201641d9848d0bda09fc545862d0c4a0ebc3618944853f09cc4fe429d87fa105c7c4427f80b209fa0ddc5b10952043c48e41a78f6a20ca0ccce0d05ad04e66fe8cb680b30164357832d027200841dd8199132a27341018964833306ec0d385bb0f7e066416683bb0ad208447d4829d131e2a845048a5d14e20ef4510429d893629820ddc58f17b5066631986250db616f420c413980b21abc19686330c4a04e40cc829d0c3606ea14ec77703aa17bc321839703fa13743c5833e83772a2c19486670f82325435e4199951618b41d983af142613dc2f580210422129c19483910f820ddc29482d50ac2468c3c74139951618cc31281990dba04e20ccca8b00b218b431283b1075e0d5c1948663093e1a8428e8210827301641d983af11b206ea02cc6af0c6618940cc829f0272016436e83770e360a741bb83910eee148c16185730cc9016609c829f1e92016209cc1390c66189434986de8273163c357829f03320e443bb805906ee148c294866505860a7202cc05902722a2c1ab829f0ab2198c1da911e82730a7c0cc80590d5e0e4431986250052005c012813910661b740bf85bd01a60d847e6901303ba265214fc3570d5e1f0c5458059128a189431683b1075e1b0c14f43b5876a08144b986cd13310ed64d286cd13a10a7e0cc86af0f861ea43d2832d0c5a18941d883b50d3e15ac29a81b70d89066602c86af0eee0cb4319862507660ebc14f81990f6a1f0c3e086dd06ae15d48b0800508ee0d822baca8b0a6e170c2ba897312da26043a189988aeb170c5458575040a27422baca8b0a6e0ca4102855b134a26cc30889ba86c30d845508a0f0d9e299a0ccc29f0d5e1ddc196819909ba15ce64a89ec833318cc31286dd00b20cb43168357033216ec54585590652159c34f86ad0421066614f86af0eee45841d983af162e06644248a60853f17ac35740598d5e0eec196864f0ae615d42b586af00b2179c1ba81d307221ddc31983b100520ecc31b802504de123c1b1829f01e220da2b9c3bb03a61ddc2e382c722c2179c2b9464f83a61abc3bb864f0d5e0eec36a832d0c5a18941d883af0ade179c350843907620ecc16446d58c5a18941d883af0d87028435084388ab31b0c55087bd1535138e25084e31f590cfe19f85ef0ab222c2362c659149d1b0e3de8aaa8d7b25c410289a08d5f18b431986f48d5b0ec41d790fb221a0fdc88c44f7893e126452e44dd87660ebc1da84dd09a213da355cdf319911a5e23c847b0d27172436e46678eee00a431b83910f820ddc73782d5053e1996319802504de0d8a331c9c5040a263a32cc3b1075e19647ed83f70cbf10147c5465987620ebc87782192211193e2e392f680b3179c1d883b502da01622acc33f22a21562321c1d50c85193619783a48c9317ac37a84908c7f0b1c1ba85cd1f620a7431f84e48c270bd430946478d221c3a321c777159518fe319862516061b7a30dcfaf0dbd185e3e080108c271b7c567459186fa07aa16dc37305b5156631686370ed21d942aac39704f91476050843889fb172c7d544658ee61b2c497887708c913de2e284f4897b0dcc19a8e6f06a6362a25dc0a10395129e3ba81d30b9a4582251d0fb08be3f3a16dc297065e0b6a24bc297065e0e3418844359482127452444299de20fcc78c44198c6618941d983af0dba11da1e1d1d70c010cb6312832d0c5a1a820c4c18904210efe3e1860a8777074c2e081a686c30d8452e86d314110d8636586cd13f90cb618383b1075e10d4527430b871e2572183c30b07620c1c19683f5081a101c884432d87620ebc19690f3082643ba196c40107f643da194c94512bd0c2e1f8862d0c4a0ec418583290d4a443a194c3b106160ebc8788409220d0c2e1f8862d0c4a1a9418540ef81de1aba185c3af061643d41fb911286170ff41f990fc860f0fc412242ff8bce168a166c5bd1fc109fe2ef87ea848b18b465c42198822280210bc21704321f4a10ac5b91156409a0ddca61093a2a6a0d3c7770bc245820d1c207040a2b120cfc64f0082344c397419d80b63ff20c4c5e30c0d056639c882e828b0dbc36685ab0f0904fe1ba84568213068c19440bf817e2e9a064c0a1042102fe3488c04811b08145c84065a2fa180201fc5bb0c0900ee6338d710d2234ca006c04127c500262df813e800f03e40048717001a002472b800700ca056401d8edd1d3200d4324845900ba47fc442888b10d21fc4046825b1d72128c38283a31e7900ee006800700ca05643bd87770e0600ec745825f0e3223bc8a68e8508ba373c30c80f10c3e37e433286f51dc900ee032800d0e0600240038e2702b2116447f918111e21c6401d82671d0e375427e866b1d4e393405f403b82b2001c00680650e060c1c47f400d8012395c1d8800702b21dec3bc821b01923b847978035001a3d04342863b0cc63d1c01d8e9d0cde097c02e8ff080770324004800d06163d02006c0c9001206740648065001a3b8422d8de30012395c7978007006a056412f888f01e23812006ce27028a002472b8e270076001c01a80830012395c032800d087e47cc8c088f10192190c01f8159021209fc74e41098c8600fc004815904361c8c3318f470c82062201fc009000e0194713815904be1b8c74e8e4d00fe246c0018f410cd61bf4349400d8012395c0038e2702b2))) (q (q (ReplayFast.packedGroup 6 0x19141308033080a07dc9358d050642153a03fcec7000e3a0c0aa8dc104c20d441af807f1e5606ac09b8f5f02ae3d7416c82af0e26337c51188cf033e100c7548ef11e0e195c3914157802e04dc7af81551b823b1c03f8f2b0356001c741826100661dec3bc865502ae18ec6ed86811e0e08b47544157826e3d7c0aa8dc11d8e01fc79581ab00ae001c741821d1d520b9c4678a2b055a103c71987f91de104de02b897480ff015c03f89751ebd01fe00b8ec70762015c0aa80070ef61de41a8835f03320b6466f8cd514460b9c1748ea91caa1a045b6863b1e0e195c70d405782aa370402b8f3d00fe087409b8f070e46001c7418ec700660984171815704a23d743308ef1082212142ca8359239e370a0abc07f026e3c1c34681551b823b1c0c981ab1caa2db4795405780fe087409b8f070e461a3402b8ec7000e3a0c0aa8dc104c200cc1ac835f0caa195c7ae8ef10ce220ec8d4851b1e561eb45b68314826f005c03f821d0ef61de409b8f3d0d02104c31d4137800e3a0c0aa8dc11d8e02160d281f680ff0b8c76380071d0605546e0826100660d643bb835f1d520c4c18884d91e0e1f3c4208847234e4a64338846d1eba3cac1bf8521045e02143228f3c80af3b1c0038e8302aa3704130803306b21ddc1af805705c6055c03f8ea9062205d403e8f070f9e210442391a7253219c42368f5d1e5602141bf8dbb1e7901fe02b8ec7000e3a0c0aa8dc104c200cc3bd877900fe0924783813708263cf4202866d2429104e76380071d0605546e0826106a20d7c32a865715ae3d7470d82af1845055e1ac835f062601ec18a40579d8e001c74181551b8209842ca859b00ae01fc03d8f071caa055c7af853505d2141c61941578ef21ddc57f405780ae3d7c0ab83fb96223c1a0abcea91d8e001c74181551b8209842cf859507b219e40ab88470fb6395403a848e82af3aa433c80571ebe3b1c0038e8302aa370413080330ef21ddc94c91a908da3cac1fd8f5d0ce220d48a681570fb6395403a85211c121db414186831eb10fee3ba87770d524b9c4ba84b51de2392479e40579d52015c76380071d0605546e0826100660b9c91b8841108e469c43c86711eba104c03e8f0707f613a2209cec7000e3a0c0aa8dc104c200cc7548057246e211c94c8e55032602221fdcdc10c96386c9738f2a8333001c3bc83510eea0d7c0cc43b1800e3a0c3bc877505420abc3988f5c833319540cc873086ff001c741877505420abc1568f5d06fe38ca165cf3d03e3104c78c415b87f63c620aacec7000e3a0c1ac835f03e2056c4c88f3d0c8a05547af866b0d3223c48d387b11c660b2c754831305ce3412165c071273210620aac0171e321dec3bc81551d52087407a8ff90d1618ec6f683b11eb2197433486fd0a4a3bc20aac0071d061914337869911e223bc8d3914d0f6205547198e5501fa01bc26c81af05963c1a22fc6831c75106678c85950b1a180c66e8f2a82b7005c0f88ec7000e3a0c3bd877906a216343ba835f0b36056c754825513b610d420c8f5f0cfa18ec32a8ad70cae3d742768e7088333aa476384191e0e10d473d8f5e886b0d641af8749062647e20adc0f502b60ec220ccec706b20d7c99781131caa0c547af82e9185d07c678c8ec7000e3a0c2cf83590b1a0d7c0f88ea904aa106421a8ef1080e0fcc7958f07265e044c2288e55062a3d7c7a9847705d2116461844359e3207c420c8ec7000e3a0c75482550b3e163421884351e560fec783845101ea11f221ac6571d8e001c741835106b20d7c90492af10de23ec16b8d751caa0c547af82e9184110667548ec7000e3a0c1a8835906be3cf41fe841308123c1c7958ef102264abc7af83131eba0b6417382af19a907c678c835906be3fe40f88f3d07fa104c2048f071e563bc44378e5083e3167c2ca81f0876b001c74183b51d8e264413082551b822cd475443f79de20f0e2038f18876b005c0038e830ef61de41da8dc104ca095c79e8ea9043a1354340863b0cae0eee778859506b23c642058dc2876b167c2ca91f526f10ece7788f53000e3a0c2cf858d1bda11fc139882087633d4c78c80071d06167c2c6847d1bda11741398c86875f0e446c6436186b60d3416b4279844a09e2063c017018e21ea19fc01701962c1a196c32d165e0824566432d840a081c55c4329916e2292183c5d3059b127c1e186a2858716342ca8608853f17bc0f44059871a016213fc32f237d093e2e986a2848b0cbc29141e98f821eaa077c7b91359016619788048053240c12b8265219d00960f48362803f0e244a040178586293c00b801f048a009432c401f802e016431683b1003e0ecc1d780ef0ad9009613f8a8b00b20ec424f8b030a32198a00bc27f15160b0c00b84f70869005e161862d0c4a1a9431986250dbe0a7c16191150762442c1d790f907ee1894014801f002e009412782350fce277214fc32d05861aec1b083290cb20c1c00b801f01460704312823500020ddc166827f15160cfc567829f14fe1c04331433f873a09fc545801f002e0c1c32c80a3252e03cc31f81f90d7a1a44331432d85860912166c2c3059a1964194c9f914821b3c52442cd875e43dc1968001065227f422f82cc865b189400b8234865309cc166c0f51f950a7e00b83af004a2b3c88f80d309460a7c7e742c38762016424892470586) (ReplayFast.packedGroup 6 0x1fe416c8f37055e2bec029813d0356138478e4067800e39d475c835106be0b5c033406b800e39d475c835111fa03f4033d0091c4900be00b8dad1df6017c0038e7504c216541ac8edd0d56045c71280fd005e01166ef804b005602ac17b402f800e39d41308f0d0c7a486c0174041814a16541ac814d0082011407990910e2e012403f82f6808b001c73a8eb91d32095494a8013008a01247128edd055a03ec41a8839229a47f48da806702fa01c479d923705ce01ac03181091df6380466d8f1c80e313e426c85211df63c741fa8d4680cf3ae40038e751d3209541ac835f05c60c4c3e784d91df501060a680071cea029475c835106b20d7c725807105420b6416b87f9008a3b74848865100820c4474c825500ce08bc41a914d246e225479d8b111df501c6725814d000e39d40528eb90b3e16541ac858d06be01c415782ad1e6e38943fc80451dba42441888e9905ca03cc07a8f0d1c0208046ef847903de116c5e74071829a02940ab8ff900e1055e7258eb906b20d7c1888e9902ab0b940c78af8829b029478680071cea3ae41a885950b1a0d7c0a681af036e0b5c712913b1e3a181415685fb16ca077407a8dde829b0d642ca8dc303fa392c0528f0d000e39d475c83510b1a0d7c0aa8edd02ae3c7430281c70bf61fe416c8f37055e05345e24157814a16541ac81fd1b86055478680071cea3ae42cf83510b1a0d7c0de82d71c4a44ec15682c90a6e392c0418eb906b21dd43bb835f07b2044c20f8f3b062a226444d82e9104a44fc5e08cd919a6335c5b08cb70df2409a0aace4b1e1a001c73a8eb906a20d641af83b7080e01fc78e8113037a3cec18a82d71c4a0ba41568bc1029b07bc0798e00826f0cb45768b56817702ec20b84091b4102ee7238da6814b0e8c006408b8ef21dd433084de810b3974038407f9bce34b2038c7170aa501a66688e1e80af3a6474683fd1d2100f611784b5032900de30287c6801b003403880371e7a015c0038e83007a370412b8ea909aa0eea006c071006e3cf40068057000e3a0c2ca858d0b36195c47d806910861a0475482571b8221bc0e0814c80d3005c0068f07006e3cf403880570cae23ec7af8675076a38cc0038e830ef61de42ca859b1e5614ac27f807f00d22914449863b05c21a04754825700d6370402483dd1caa0bbc9d6407f9e5600340ad8f0680e3311401b8f3d001a3c1c02b85950b3601c433e897500fe0c142968843085101c6622800d1e0e16542cd80710a5614d4214886f010901c60388c60810b37041ff8f1880e300dc79e84f900fe01c47af407f8ef21ddc33e876280e300dc79e800d1e0e311427f8f2b1e32154c1f9867b10863bc2034cd4707c23aa403484d51ca900de0068f07000e3a0c32280371e5610040388f5f09fe08fc0388037001a3c1c7958f5f09fe10042cd85950a56001c74183510b1a0ed41328e331b8203d46f681eb03ba2dd2038c057000e3a0c038825904ca3aa41878dc080e3015c1818ea9001a3c1c0388f59000e3a0c32281911e3101c60068f07006e3cac3bc85950eee166c0388ea911c6003478380371e5610042ca859b1ebe14ac24440718802001c741864504b201ac0388f5f1fe64b1c97a4071800e3a0c12c840108bd00de0068f07007a370420280071d0600dc3228e3724d500f6006859f0b2a0b2201bc00d1e0e015c0038e830b2a0d6412c82651d52370407980710382028c78c91451fd20ff46e1400d800e3a0c00680371e7a09641328ea90c2a370201bc00d076a38cc0038e8306a216341af859b0cfe4a447ae82df056600dc77884f5098233b201bc0171c66001c7418f5d05660d7c1a882df0ef61de42c6859b0cae210c31d8f2b09e212fc50c400d801a3cac01b803d01763cf201ec037001a3cac02b803d1e32105c6e0807300920704051403d8b2a0d646e1800d1e56021401b807f1ebe001c7418b6d0a3e187c9b884fb1eba38cc32091ad0079021602b859506b206e46e140379e3200dc7788775010a30ec22c86e11ea5021601b80071d063bc403f8f5f0ef6167c2c68775089e11dc2c9845123023cf447886411b2e3d7201bcef1006e3cf42048f18806f3bc401b8dc108163c6201bc67f1de2003479580071d060d442c6835f0b3601cc9cc92911c660b7c7ae84f50315003603f8f5f0b2a0d641af859b0a6e00dc778800d1caa14bc28184851d520c6c1778d01081a103c79e82811b81003601b8ef10786005c03f8f5f006e003479e867f0ef61de40428a4b0c75021677885370b1a166c32a81791eb900360038e831de2194402080570ef21dd4335840d014a1bec8f68f5d1c6623c416880fd036246040f9800d009612d43a283b2806f021433f8f3d03e201fc042868d0cfe022c7548037026e3702045cf5f1d5214dc2ca835906be166c72a852f0636022a042c53700fe3d7c0038e830b2a166c9a18f3d0c8a02147f988ef229a055472a852f25521214754415580fe4d0c0428057026e370401b87951d5100de0038e831ebe3cf43228ff3006623dc94c805d006d04de2938056810b4d0c165407f8b2a0d6426c8dc300fe3cf47268f2b26860fda03fce4d1e5607c426c8e6680af3b1c0aa8dc100ae01fc79e813707f6001c0428e82826f3d7c03f8f3d00ae05546e08ec7000e3a0c09b8f07270e3b1c0038e831b8209845418ea8826f)) (q (ReplayFast.packedGroup 6 0x9ce158825922323f44139912a8563087415842bf84aa433a159d0e52182096483842b1a1aa432c7e2827384e611744fd42af86de26b4369879a855b00047e0845d216900a6014890320ba097c8574285850a2ac43dd8a9c850b1ef43dc8aa2850716342c791648503074c1ba8176843f087c74e82551d7909fe44b8fa70f2109c616782c084a318c436f424f8da61152124c37d15c5045e0fd81f90b0e045a121c3890f9103ae29c80ea82c7156c0b142198812086211fc7bb049d08be1c6827e82b30dec0ac422d8b921b62110c5db0fad087e0038e788403001c74141458f7a05120ffc27304e107de1a0828483e70d0449941f18702202a0f5c36f112107862f3819186ee0e4401bc7c1006e07a2080c135020105de10f82210eee0e441b141758ad247c20b7c5690c1502a60c8839d0c5e064431381e10d421f043e2817506ee1dd431a821d043e088410d816f06c608341d180f30dea02a47988dff1d2e0a0c0bb41e183221f141ce817502de064a0c8c17506ee1dd431a8627043e08840f081eb06c6163c2cb8c951e921b7c4cf896f017606420f5c9eb03d60e441bb81e102ea069c0f889d3133608144198a9283e30e441c686350c5e1bd451a821d142a1bb411d90d683d70ddc0f081751382262c31a862f0c4e18e410281ea834f2a5c0d387b50eea087c11087bb155a0ddc1c88363192a27aa0f5c8331001069e0d38a8683c318d4313861283bb15748f8417583aa1dd40ba41c185d632da0dec49b042106be2ae860a8357050c285419f8ba61e820cec5cd0b2106663db86a2832f09ac9004195899e11ca0bec17d1416281436589fa832725bc4cf8191840a279a0c5c62f0c4e1a820bec17d153a1b3c531417d8da61b3452d4179954e288c3938a7282eb0e3c1bb916482df074c3ba837d22c9058e39c869c80eb01d403e850482b717941f1927482af0e3c2f189c91b2612e40ea877506ee12dc3e283a507be00920aac76f0b62204a0a6c4630b0613120a0c8bb103100de01b878e827f0dd42e082fd027e44ea02bd1451392015a01ac75d0eb200d209fcd93015612e209dc5e10f860e443c741318b822f8204fc6f30de200d204cc09f013200aa055c0ab0096005a096d145022f0d2491e410981f2053c23d40378d06460c358803681f71ac4342803481d712a42e8850a817716f430440a582be05a406340918bd6112c3788492811f013c23a83d70cc2139200bc01703c1022e00b813e8113005c4184085802e1e6203fc017026101c600b816280d7005c0ff4069802e34da02ec01701d5016e00b875e80af005c22b4049802e05ba022c017025900f600b9190806f005c0a04035802e18ea015c017005500ce01a83f9033900be0248073084a0fbc388819b07a5003600680a5005e00dc042805d008a001c2cf83510b2a0d643bb835f00ae016c26c8b6d0a3e0c4c30f86850926336c05d84fb05ae022c0198c21007a30b461384170e9e3c5a02dc05706b20d7c1888e2300b6022c0348f1708123bba034c08b00d238641ac835f0622011461b40699d221024745405b80ae0d641af83111c46011402d8e871d4e3a4471c841705d23664039806880b7015c1ac835f0622388c022805b017601cc0348e191c223b12034c00706be0d4416c8359062230849cc803280b7001c1af835105b20d641888e2300b601a470c8c21006613843d782f5027501a6003835f06a20b647628e5300d6055202dc35f06b20c44711805b03861384034406b800e3b1473f82af1eb501a6003835f06a20b643ba8c2b18e230dc62c8e190e4e3d6a02dc00706be0d4416c81bd006630aa02bc00706be0d44668868f00fe4abc16c804900ae16541ac859b252e0c44034853500d606f402d803307fa33547588f0505d2390a035c00706be0d44668868f00fe4abc16c857109c2016c01983fd15fa3ac40c78e4280d31de43ba87770f8e1d943b3861f0ffa482a02ec0a5005e021402e4067895216c448e405f916a0c54125405d988a0116003805d008a397a02ec00704c6097472d4037806e003202dcf151d6639142fa8e1c808b098c12c8e86808301040228c7b0d9631fa022c6d30d9a3392020cce919061b3c67d403d9b7a001c6ca8d9d06b20d7c6cc831304aa0afa017c6a7005d00de2ca858d0eea1ddc01b4033800e00cc72f8e7d0562383a019ce2f055e0acc709402f800e39d40528eb9008236b41308033005e3a6402e803d00d2011479d92371082469c3388f371e1a10542058f1d01163b72022c77906b21ddc1af84d90d120c443b2403d814a01040178e99000e3ae473a8dad04c20d641af84351e7600f426c8e4b0622234a01ec0a51d7201040178e99000e39d46d6826100ba00cc77d81a525f900be2ca8359005e370c6d6802f00d2390410e87231d72392c0c9805b000e39d401982610cc23cdc338883b25320222017c21d1b5a01ec01784850e46147c78e803d082a3c3201eceb91e3a001c73a835106be00f476e866105b23cdc1578cde807b005c0d580071cea09842ca8359032e090c7128f3701fa196c7978091008900be03d821d000e39d46d680331d7209843ba8efb00be01a40178183011e1fa48c091a70ce23cdc0338edd0ca200f49614067800e1de41a8877506be1fe433082d70e7d00be75c80691b5a00bc0038e751d720d441af806b00ce) (q (ReplayFast.packedGroup 6 0x264a194c5af05df118c19484c484830c5c05b8257089e0dd40138557076a034c1d38d03168e1ed43e286e121f22a6412082ee87a7264c1e1cb0314bd0b061d383ad075616d41e1421594aa0b1c4aa40278bba009c10a424187560e9c2da846310ee0eb42328241050b0b044e54283874e0eac2da88ab135908562ee9249042a0a141df8a69133a0a0c1ee8ab28507095c529849b11ca0a0a142c60b0f862a9210aca990bba492414283bb042a0f4a1eec5bf0f8a181a10ad24904ae0f741ab8cb50c1626c410889cf0f6a08521eec7710bb6078449c882b0716176c2ee91f10c1616243da879f196e1d24373852f1f7624aa1e9c3bb0ee2095c1d383ad075625f44bf849b06ae32d44b589970bb60f0e36584a48777073c0e8835712d50a162d286070f8a0a144cb85b714c90b961d683a905c90116022802b079a13ba1dac7af1192331a1d9ca7d0763150c4b1439f874e0eb4299837f8e4e483a1bdc53b14f90d060f088ec867f3eb4554432194ea29f42eb87970ee2095c1d383ad07520eac3b38a370e9e142445f8103102613140e78eeb020e264c464893486371acc262430f8d761c841244305874e0eb41d585af0a76118419484c28607046403842f784ae294424d83a707561184177c6cf14190bae3b883ad0756175c28a845285070e9c1d58282842b1b2c1d383ab09360852174c02113950b9e14b83310d35095e1ab825685cb078445f850a85c324bc43b8468855b040c262425784ae272a140c0d31325095e12b85bf050105562ec81d1075a0eac29e815505590b7e1d683a90e9e1442160c5db155d095e12b820305810ab645f821c84af2aa412b92490bbe0ab417282e70ede095c0e883ad075618143a085a50b82206440982e1124e24e416f8371131a2674351897685bf0b7c3b98a6e85cf095c1df42e584ae182c3e182570b9e18142c585890bb2176c305896915020f8c93e89b70a5a05b444642e194aa25fc1b882df8ede0eb41d585b11032249c16542d194de04a44c642cf936e1e9493e42cb95321dcc52f42c9820e072a161c7610a610b0612b91f10b82264a158c0a101ed0ab612b88e4850b16e42da897e85071b2c10a4281a3e2095e2b489630a6e095c140828302060e9c10180090e42079408384d713250a0e2b18a74850315742b1825714fa14dc2ec827314ea07441d683ab02aa16bc2d98a651606265a139c5d9020607441d383ad03c21dbc53b84c50406041c26b899684af157412b85d914f9095e45f8537043a29f210fc4e70b0908761d683a90292142a10dc721001108362f4886c84030dcc91541e5899215e426641e3a1ca3e7412d90ce83c30eac1d68812834f1c344838cb6833734bc2a28d5883270464063419199e635743938d768317174c2ea8bf080170e441bb85c9001505f60be8f7f04ae41920bec25504b63daa0bcd05304c242e201bc5df0a25002e005803682ef002c0c8413f80160782055c00b015502660058098814b002c05240fb801603ea04fc00b013d00d6005803480af002c02b40d3801604fa063c00b067d02a600580c6802f002c00b408b8016022a044c00b011101fe005807e80e3002c038406b801601aa034c00b00d10176005805c80b7002c02d404980160122022c00b008900f6005803c8057002c015403f83c607941a4802f8b0e07f2013c5c10c09008e1c4914a803b159401f401586f20bd2005c6350c4e066c054800b0f6a069c00a80d30401005600580a9034e064c1c887b50bd61e3c3bb8023043a007410d81770ea203d4078802f268600541e3843b08e6083410f89e6802b189c10e8015004e18e410d937d02b612cc239820d031505de00580a9034e064c1c887b501a60a0a054c02300161ed431380150c1a05fa011c00b034e02a400587b50046372c4a581930b1e05dc069c37304e5008e054800b0f6a0054011820102fa0dcc1ba839f01a605e4139c011043f2a5c3de8aa682f31ed43178627043a18e410d817f0e7e16ec35081791fa6439c88d91032162434489382550e0e1e32100c00b0f6a18d4317821d043605f400281770dea064c161817f22ca15441cc80f31a1a27a44f787b713e1064e14286350c5e189c31c8a93151a1edc40040a9801618d431381a70db900be31a862f0c9249d2005c02f00160d5c05489e913ae27bc4ec899f06de09ac0c589e10ee6249c497882510a2350c45389f101820a044b7418b86ae372c5818192805f02a40174043819e248a017c02f001618d431383a1073a2c0c4f489d713de276436e828312de1b341b7826b0ea2409c05b9270805f002c0218357074202a44f489e113ae27bc017899f13b20dbc3b98005124e05dc4128d4313e1010e31a86270dbd00be4f489e10d9e275a005c6350c4e0874005802f01ea010c05483a1073a1b74141875102fa001410f916480870e8c005402f8016087410d818b07462022014c983218241c412b8f86801718bc313802901e603d4350800b0c6a189c0218201005e1dd42c686dd0ea1080631a86270b0e1d440cdc0a90db9010e31a86270dbe09ca017c62f0c4e49d4021875108f6163c01740438c6a18bc31386dd008617240179198801718d4313801504363a040058201031642bc156844702b6066c9be8696855b086c00086350c4e1b7c85a82ad0e06296a014c62f0c4e087410d86a10051) (ReplayFast.packedGroup 6 0xea41d685d10a1622fc439821d16060ea41d685d10a161f7c49d824114aa26c48b58fad018a00f406980e502e20792120d16b016e05cc7d6837d0b9a0ea41d685d10a1622fc43984f900120e9c1d585a908d21aec272924123963b5c76982e4843b0e9c1d58357136a273c2e385ab160646244d889a3016e086e369846883cb29a42298a2e837f17140bb408f8bd6002a02bc375071e015a029c37d0b9a023c0ce8053039a0f5c32e82488357175c3b883a71da60634172418980e642520c3c38f005e2f620aac5a7074e0eb48b58dcd139e041c3dc84c504a61802013c02700120e9c1d58357137a25ac2e885a7160626c40aa818708c6118405b916b139e1b2c4e14187801226f40abc49d138505561d383ad0752228445288bd116e142c0c284c48263002454441158476091a069d2ef22d63eb4055890c804f176410e8155117e040c0138009074e081c54a8987151e3eb43e0810709421c840f2402782aa05240e880090482081c2d78987151e3ebc52c4009822a12d401382570012034c0988a81130a06ac0c441318262034c004815705d604540c3899d0b820c5c5ec80b7020e0b2c0d0c3a7075a0eac1944187822a12d401382570342061c0d5c1bf0ae1061e175813102761d243df80d302ae045412b83a7075a0ea41d5897d132e16c46e5897f131a1b2c23083051142229439388bd10ea22dc4bc850f083a13147d48187128506860ab860a8263034c0048157022a095c29b81890a76294c098897c8313034c0048157004e2a04098898481a70454013825701a6291c1bd80d30012009c54081a1022a16cc1d383ad055a06220d0c115004e043408889571f5228720c4c0d3004e095c52382eb074e0ea444d841b14f61a444f240d38012020c2ec80d3031206840d5814912d106ae004808301a606242ec81a102a228ec1c68143022a16cc0e7815706660b547d0834b15660ecc18a41a1822a16cc0e783a7075a0ea428582e5117e1dbc0818ab30436130a0c4c5d9022a16cc0e784b5074e0eb41d487bf02761d242848281117e1dbc081827312ce13147d48111144d034e08a82570a762932041c3571395002608a83a7075a1dc41d885d70012073c2d982851166020c069853b04820a0426284c302861d3c08381110e42364c4d582db1351034e2eb877103c222fc08a8257135e364c0a1824105be14f451687f512a5020e12b81ed042200241d885d70ee204542d981cf04060a14459889903b60bac1d383ad075214ec20e824105021314041814302a21d240838111076a070c19a8a248013055c6e581a10762175c0ab82eb022a095c0048189035628fc4bf853b0b82034c1a089b102aa25520d5c1a10762175c08a8257074e0eb416081d10642228445288bd116e06ac2e080d317b226bc083853b098906ae08a8257075a0ea44be896b0a7606ac6c9432185d60e9c1d5846108c61b2c19042c183420ec42eb877105d60e9c1d58285058222842318321816e0c5c4c64189874e0eac5328997062e034c05b89cf08c6074414288a080130ec40ab82eb022a095c2df80090a6e14ec0c4400980121c8425b86bb0bae04541d383ad07520eac26188b3117222f414288770a16074423081431b2626c20d0c157022a16bc6e58a5e82af009c53e81a11326055c2eb87710f8a04540e785b303c224e45548a990332285a0d0c7c303b617040698bd9020e2abc1d881a1022a0eec2d8876f04ae0e9c1d683ab149a272c29d81d106350bae08a82eb0b620c841ddc7c515510c8617585a502fd0bae19087c3155e1f143da802714fa0454013825705d60dec52642eb8bae1dc408a8257149a2aa454c839f0936289452f8b030776090414082eb02861d2402c8a368643095c526832102fd0d0608a83a7075a0ea45ec8375020e0b5426288b3117a0a1428481d10e9e26aa190c60b0a6e0c841a043b5822a250c4a8811100b2253a1d9c76f0e920a021a0c5bd068217041dd85bf0c1614dc1d98a6914ca04ec3b787490502176417b43b38b7a0d042e083bb0b7e182c29b849b155e04ec1c88749153e0f543b789c30bb20a021a0c02714ae126c53d43218b8216f41dd80270642175c2ed835713710c861a08143132604541d683a707561dc42c288b7098a04441d882810e92045425a80270642016451243b1804e29f21a0c027048229f2142c3ad07561dc42eb8818822b045453a8285155d0b2e6e58a68850b16ec5ed4281875a0ea41a041578f862aba08ac02714fa0a141408157034229d412b82c7022a1dc452683b11396258c0e8814905ca16d41e14115858e0c5c12b83a705962aa43e284b709c6045487f83b104210b2e55487b509c64d4a142c15713250a060ab82808343009c2eb85db130a034c4dc41578342055c3cb8a75050a16ec2b29395039e1dc41d683ab0f6a1f1455485b906e2205c4989249059506860ab80271b261fd40a18a7514fa28dc0d085d705be1ed43ef893b08a5055e0e78771004e095c5268a7d12c60ecc2eb82031396364c0ab8143155216e417242418ee2175c172402786ae009c2af89631396080c12042f786ae26c2120c9930786090401385570a6e177412b89930b820c5c5ec8609016e041c3da87c505ee290c24d8a6e85ef0e9c1d683ab0b5e131445c88b710ee24b423483b50d960bda1daca9f135a281a120c3d30482))))) (q (q (q (ReplayFast.packedGroup 6 0x35ba076c6951acd0386114822b0105034e3308fbe816749bc45340af8dda008a045ccef0e4e3562041c083011502ae1338d9e801300243ec408b80122112044c0090c39020e00487d480ef1f0c6e54049876e130a01fc7bd1ad500260048131040a020a01ec3770f821c6a013c0c115c100260048a89132600f45548049004e00fc53a404b80961a8201fc0ab007e17348c48bd90a6e151452680a11606064c029805787d210da025c6550ca60922024c03d1552009c01e804b0a6e24fc4b1854b149a081c7d680491395012e5548a7d0a82038201ec027007a00fc2e3853717b2258c2a58541149a29f40248207139500fe03b8962807b009c01f82c700ae17ec2fe85f30b561dbc1d383ad0756012c057803d1032228423180b7011100f62fe85fb0096074401e89ff1422268c29c85551405022641b8089011502be2d5804b0ede0e9c1d683ab124e24bc40c887708c602dc508880d03a2268c1cb827d0155022e40689fe80af02ac557855500ae17544e540578aaa29d42d5876f074e0eb41d589cb14be07442e586d710322f6451288b300ad00fe013803f011502ae53e853914e9022e53e808b0a7202aa01ec1e7101a268c1a583490196031401e40ab858e29d2045c54112c5015e0838727099500fe02b82c700ae009c53a803f0a6e02bc05587b90ba616ac3b783ad0756206404540af824e12c441b80c702d602540e240ab83a2272a045c927011314cc5124057804e258c02b80778a8e29d202bc207139617a402b40498bd212ac090813300ee02cc024802b07d2083203bc5e90956171c0e981fb228a04b40248359015d0176135802280971b4c1414027804e264c045813100ee29f4044805d06ea1ee402585ab07560eb42e9877103a2204c49c8cb70dce206446e8601124e13f489d858b14be03bc24c89b713ed017608385ab0ba61dc41d683ab1606012c0f681d1103203b4493821501de02ac02e8677129902ae58181cd13fe23444a6408994fa081c025c5ab074e0eac581804b1b9a02dc065808880972c0c2d583a7075602ac05b804b0113031404489b113461b4c17080ee81572c0c17b91890b8e041c3dc85d30ee20ea41ab89b502aa034c0768499116e0cf4108892d07c624946e84077804e29f403b813113262aa405589cb040e258a03bc993067e009c53e808b0ee204c42e98107132604a4238805d94ea272c0e88076807f059c13e8fdd06a60d24080803f2276032c2c4810500b90406092811900b903b61d683ab0b621acc069c3a7075a16c4262408b9326022c0698aa9155e03962e6813e81c324fc4b140ab8bd20c2c1c7916b1f5a02ac0fe40d3804e29f2017c5cd005d022e55781310b561dbc17481d10baa078446f808b0c022c0c54c849d14bd022e3de8a9880e3179c005402f8bd605da013c993004e0b1c017406b82be05a4063403d81da017403581f8805f009c581808b005e45ac7d68173018a0464070803d01a601c44da40d39f5a45ac08380b701a626c40ab81a081a73eb48b580c502e60c0a01ecfad0232041c0b98009074e0eb41d48a6d137a1314069803d11662a5451988bd0bae1d3c28440e1801205c453685af14b100be004802f0b4a15dc2be871d22ae0384547402f80120e9c1d683a9027a041c0928119005e273c5478a7700ba00f4262890d147222cc55988bd0e9e0f2a017c13d0232049408383a7075a0eac3b7802f098a22cc45c88bd10ee039405b81011362086c4d14101818a01c2072c127023204940048117137a287c08080e503621ed408e4117823204941d480eb0286272c080c05d022d00be0048a6d136a017401e890d1462040453c874f005d052e261920d0a0104f66e680cb018a272c03581868117009c581808b03562aa40a58171074e0eb48b58fad00a6041c0c984c5027a22ca0d5cb03004e052c0b8808b03060e9c1d58a77042a45ac7d68053016e064c09e88a108c61274168413d8bb207441d683a9075622f440c813d0a1505c62d385a914a904f61d383a90279052e04585d903a200241d383ad07520eac5478a6d14b245ac7d680530b5e064c08384c5116622f440c850b027b3b2c0f780791bed022e2ec81d1075a0eac3b7808b22ae049c41b85a50196206414082e5124e1d240a1815100b212f451788a313e9022e3be876f0bb207441d683ab01c21c7440c82e5124e054409e808b144904f61ba8183143608541b58a3105aa1ed43b98c970f0903860048a6d0116287a01ecfdf007a038401540e58b620e7a045c76f074e0eb41d585b10e4e087a03bc3a7075a0eac2d3831a804f009c4b1403d81ca05c2017c5d1075a0ea41e582810fbe0d0c7d94027807a0524013896b029625ec1c98936804f00f4013802e80db0d6c8cf402f86ea05240a1802f2276171c0c389b4805f05244e58143029200bc0a591bd00da022c53a402f86ea04cc02589b5247a0e3c017406d8286006c03c807700da06ac09e8497146106ae0c683a707523e242708f90820329dc3dc8a78807b04c42e88027075a0ea428588bf118e206c1038993007a1ed44e5838f023a0c7408084a1159e0cac3968fad22d61c8413886bb020e02dc0d685f70356286c15c89fe83573eb425083a709c613ac0d5907713e628441128a288203264c10389cb02022abc3dc8aa882031ed40808a74807b009c0988993040e) (ReplayFast.packedGroup 6 0x55404883eb015211f4215809f006a12bc03081ac857b02a43a8419d833a089418782bc809b0df42e68b0500990bfe05088cc85ef121c0888dbe85e7219417942eb81c608a2174c0e700550b963c4880685c309ac0748023016e3ed200bc01703910b160788550822b1ffc08a42b9812a00aa136c2971b5508ae1ca91bf100a08ac3d94229823604ac015420b8b9a455c49f8acf041612820dec4430dd21afc136860e82d72ad40a88abc804f2c9c1ab8b13037a2c8465a816b0dc208a415c82c505c20b943b98927125e20944288af51a86009a172c37106de2ae2170c22915e22b6c5648af705a70db406085db01d10b163fe85c1062e07744648211093643e41dc8ad315e6176c3aa41bd82d62c841ab8b27162632d43708cb5045206f43da860b0aba0844353849b05a644520dec22916561f0c16781bd223d0ae63db8b2882d70d5c58982c5164232d40b58b29164e2c6c5778ac704521edc2eb80c106de03a457a416b996a177c0e985c1062e135c5a391f1016e1ed4594816b042215c4006813509a6168c2208b270b6a08a424d846710ee24bc6f082b882d732d418b8b470f6a17048f885371652135c08380cb0bbe1e5c2b182e1023e039c04b807f02d6498c1eb42e196362c540338afc858b0d5c5908b13058a0b845958cb508d604ec3e186e70e92245c3058537164e2c6c5778ad9158e2bd458a822909520dbc2ec838701822b844258855117a143493442e1996a2ca2167c1dd0aba16242c582cf0c150b7e3768138804f2b340138ab482d7074c03f83e7087219ec0b5411f86f21dac08f80c7247901fe2498491089a0f9c03f42d38d222b9a10dc38904350b166818b2a856b0d5c56c4247848e1ffc15f42ad8d9a05149378278853f1d240f942858b8a1ce46db421b8dda2c2a058c3570162086a138c285172d02c61ab829f04e200bc058820701fd0a7e058820703cd0576112815c83ab1c9c6a541bf81e245aa0ddc32f063104de2f581be81630ab40108207055a04741c882d30a8204dc13880b10ba22edc15a82c4826f047415682d30a82174409b802f023a0b4c2e88541026e081c0ea829f093a09045e38c07125e1b4c0dd885117d6205405b827917490a7e2a085d1040e0b120eac5a917722eb416f8bb4826f081c10485a90be204dc599836716622cfc596826b093a1b3c112917b0c0102c63e0872c804b17bc1cb89c925de24340ea877706ee0a7c29180b100490b7e24e87fb1bc10ab616f8357055906761b38325044a09e413b80b7068a067216fc207023a0d5c2e985a9180a12745fb85410c022374412823f177d0b4e1038bf685a31eec6a742cb844a09da128ccab0f76328a125c24b04a10b162bd8c08856b1274602419d856a067215cccfd135a3202141cba7044a2eda139c49d0af504761ab811d1626086c08ec357023908564708600823b0474100c28315e9047610082b9023a04fc2e68272838b1b3c161411d84020ae40e2811d0dc22bbc5938b0115ce1b3c24e823b219107163b08153038a079459486e70b522c9c24e86cb042a2ba41b59140857308041048207057204fc2e68b408573081c15c8c0885871274159885315c10ae6100820701fe0ae408e8c050d962e9c3708bd504760c8c85e82c18746435215fc3811cc10ae63b08153038a054c373820701fe30145e4849d06d62352100c3570572080458942b98402086e1038be484030d5c10d820115e9086e1038bbf04030804595820103f2080415c849d047e1bb449e87e104362bba15ccb2704030d5c10082ac856716a4441887d166d0ab61038c0a8403081c15687bb1809061e7d6877506ea074c1c68201030e1e02156c207055a127411f86ed127a1f8410d8bb6855b081c60242858f762e42141c207177d0a0611d822520b909fe1358225055d09f61028ad884e7315456c4271840e32ca12bc6d31b01094e65487bd194509466bf87bd1b05092e3dd87b91af9091e19181148483301c4d68bb4846f0d5c5df41c587220712115c687113908a636586cf15e1087e36586cf177107160e2832f100a1bcc44e421d8f6e382a07dcd3101f507ee0fd891082630b4c0984201871a08020ddc53d037507fe3b781fe827b179409e421b8d9e1c2a10ac36f11a9014665386cb1959013611b8051009a067207dd26301f508361c6864c83fb179c1e2827e83f71c5c24183010a6105ae690816a82f334840bc849083f32cac3dd8b2683cf30143dd8c0a83cb2c9c3de8b2883c733343de8cca83c3358c3de8d5e839b31b43de8c70838b1d8411741b18e2e24440b682c2835b1ddc17f417d8b0e4b520a9c5e711f101ce0a984da80df01bc039886c82f31ad4535417182e205f40bc41a18566068412e826320b902ae0f180ab1f0e097c86041ab800206ac1318255218d06ae86e8259216d068615f90ae830f075c41e40b5a70e39b444b824b1f4e02d20bbc8af233105c60be8f7682d71ad437a416796e61e1a0b1c5c502c505865bc8545170504ce0998c0882af446437b911e82ab075c6ad413d9a4214d2099c10517d902ae05581e28263001c162412d9fb6086432f90ee8253162c8cf410182d60402092c16b0a5a01cc0e241218b4e16a469f411d912e3e9c1d7411786760a1a082c727179104060b0802a81ff30243de8c0481bb03fc06e82490c460942077cd6b0f76)) (q (ReplayFast.packedGroup 6 0x9ac5bb40438b96010c067817680c3179c3bb84b10956170c097855b231e0494022806103b20a9a152cd650a8a34e2151c5ab0b5a2d0a048c56101210a162d685a71671070637681c0849f1b341b782de82b70db436780c1058502461f180a102b610dc07380e3049d00d62f287750b9200d40484273840232c2137c54504c9098e3de8272849f0f24015420184020d5c131877d066a2efc2ea820516be2c0c09382c71b9a078c65d8cbf016e31e4665849d049e15ec1dc853709760842132c5ab028a127c3fd408581ea368c0e180750109005e050833504ca056c2b0812b01c6005a133cda922a509962b084ba84c708041ab8ccd1f6209865df820516bd08061ab820080bf017c24b425f8f7a33f212eccff0f7633e212cc62104dd09563dd821a849b14e45c14249847e2e42119c0b103f108c629c8cec8437174c37686cf0fed085610a870a83ef32642a28c8880931c8402441f58b5a169c5c141f38e9e114c237834e823f0bcc42c40458b860112041c3751bf501ce6878276805b02f40414003800600ec3e380108007047c00183571789000e01d811f19ea33c46578c7d060a000c5818b6510fe24bc42881eb0446249c61486cd005a073c135836f0ede0e443bb8387161621c4373828b0022111c2f5807307420e8c249836301e60f7c686411f86ae35c41c8830500062c0c01d8def03e6035400883a3043631a45d18c131696306c3b7836b070e09ac366887f03e2012c493882b10ae21c4145811f03ee1a6c0a18c5d0bb207d210dc21b1aed088635388088437086c66241f380062c0c6f78d7107220c1401d8cc50022111c2f583a309261b9c3d2822118d22e8c6098b4b0ede0dac1c3826b0d9a21fc0f8892710ae21c40f9811e8443000c6628b031ae20c1401d8d77043732745c6820f86d209ac43f82250d9a1e6a0ffc0b716f507c61b5876f0551071e428892f10fd06fe22385c3238249648cc41a591960ba407b410b84d61b343b7810b054607fc694410b8ede2f441528d9104ed000e01d80030216304c6348c291896306c6328c6b06ce08742ed83571745042e001803b0216327c63e8c8d18ee326c650836b043a176c1ab8bb282170c14001803b0dc21fcc08581a519ea338c6578cf119ee0dbc10d89ac834b00ec3f986e1044a1f1c85a410b86aa0c34008832707460272019d0b5074641a2007c013001e0602001c03b0dc21fcc1818c6700060d5407a8033003210c40d281bf04aa3f0c861810b219106fe3f986e11f720004085907a834b1fcc3708fc721be4364085c45b1a9100ce7fc807280330064019826304aa4332019d0a704ba415a00cd0e120d2096485e4003837e0c9c181803b0dc21fcc00287770f2e34348e386810e2e093444e801905c600441d086a7262e0fc431086550cae09bc1848003006606941308f9f1f2a042c7b041a5a1ce436c0859032806741a47b7908b205241ec0d28032837f0c0c01d87f30dc2319c0ce82330462187c007933d013b02740df825d04ce3dea0dfd0cd04b63e620cec19d037e09841318f98837f3e0c13290e0833b41a485382671edd02768708f8304be42f2039c71700e6124204bc09d012e00aa0c7c7171011015e2b08056830f071c0e180a10ad505966d481c28187452415f409f81b2035c04140618152027a01dc03b1ae101660f891491a8500ee64e8cc500b200ec19a8523147a09ac061803b00b20cd42918b0d1f6235e468a8c67171a1dc415f81cf06da215c42e885b118a1f4c416893d0616361c6a48d670b9211c42588bff0bb61e8c17680610441030e6628c9d04d6016401d8335071a05942918adf06ee0b543da829705ca3ec406186ed17fe2e346a18939127a231442d830b050e352411c85c90ea2029424b40c38076016419a80c280b30c0c64e835700b2030c6798cc51a2a319c5ff81d10709047e614828d1869016602c8c9c81270284049405986ae0ddc01d852300b237bc16a87b5071a030c6798cc518ce2e341b383890dda09ac112829f10960c2c13b82751a921aec05b8db28187148c6bc40938ace072a02ccfaf010100ee1ab803a80970c3c572403b9c0e067401d83a30d6d00ee8b580f5037e17340ce811f1f5a04d40178059121e012c01d92631c2a304c4018808807745ac07a81bf033a04d458180530b9a047c7d6802f00b2243c02586e70126498c70a87b51006251c404843f174631ac625803b0671012e2488fd925660fb403e83e70186012c01d8549207502b605681a5031e3d8a056cf85031a40d202cc19d1c0e0ddc1978297071a0e9417282850a4617348b5811f037e061c124820f015a1ccc2488fd90c521d8c03e8058861f2e8c1018b4a833b0d5c5ff8c9d1642080c30b8b8d033a28f4662419d9f5a041c6bc8305196e24e4462885f19e6319c1b3832503390c2e1b68e6a827b09bc1e088a881031dd40e98fad22d606fc035819301ea020449f830a81030fac7ec813d0102083c184430b9f5a45ac02981bf00d6064c07a81c90ad60f9c2488e1508710a7e3b8882510aa21c414f879c860b1ed4008430387460042123c147048d0c0600d800f134d0af61e684788123111c04841ad872a215445e82870472213446d91be80c30354030409f88f611f41e68449005502460aa80618bca1f2c93a80fb07d60af201ac5e70b921dd4223935724ea) (ReplayFast.packedGroup 6 0xf4199859d17aa2e9c1418961177e08ec82e40678952019c4ac8bbe81a709ac069409986ce089404c414d86fe26b2093cced01ce337a081cbed01ce2f7a02bcfad22d6064c04a893f00a6015a073c5a909320ee42a280e711be18042c0857f05dd039e43981030299034613c8ba6819f1b346ab4099863e0ada021c2f5069a13f408c80d1019e108c46581a50132010a05fc00f028a1e0c05f8727178d034e146831f1021032e22381550121029e0ec80a68193003c64040c386ae003c5e440b586ae2d02053c5c30b4611240224067822224e440f81031fc612042628441016e0edc23c40178a72019a007c2a101ce005c2d291570b5a16ac00780a7016a2e52053c159109d003e1ab80170b4a455c05380c3001e0a8a061c335029d029e00b85a522ae07d2024c2a101cd00d6603849d17cd005e150801701cd008e0b08268802f0d5c0118c05004600d45db83350542005c02485d104020dcc3668145016609941318927125e02dc108882510a202840cc81eb044603dc06183910192262473683db014e0c62064c77d01922e9c40481711a1a10b4329816a81931b846868ba081871df42f887c717560b544878028806b0d5c01a80231f62302201ac357004600d40ac8c08814f0a5c18988050e2e06cc21e403580460cd41508017009208040538373006a030a024c4f90a6e14fc3ad80c922a500d60118c0500920a8400b85d10402008c01a8be518162fb416684f3042100d60ad8034818717c43e38c07181a0b543768bd701862ea2024c2a1002e12a42e8820106e6008c5a08c0b180a0db40ad86a30dda0b345f289390422040c05082e10d760122053c357176e008e15080e706e6008c0f682a10be20cd400b84f9014e04d40938dcd04da368c0c380d3019603d414c8181037e2cf403e8d9b087215aa053c0a704920a8400b8335040a17540f68b59170604bc04982110a7e0b7a053c2a104020e1c00b81d707220cd401182050baa074425a824903e6081c083824d172209ac3b784a90a7209bc0a280b304c6249c496892f103206b445b8851014e1ba426281eb088a22142c9424d840a2d620f9c20516b22dbc1028b910baa07b413781450166084449380b7105207cc158424980460222103c297066a0dcc0b282db0e1205a43158e3c83af008c0eb82a101ce17c40938dcd01960ae20f9c0d505f5075e1038205158e008c007c2a10be2005c27c833506e608140f687c705aa39bc1a9816303ae04bc25e800f02c9075e1028b8282c72e5c0a88b6e8047056401140ed83ae12b407640498b9213940248bf282b30a84291833501cd05460a881f280470a8407381ed066a008c0a7c7391b5e05640a788e880473ec41028b83040209147d88163040a0934124893b127a1f7c42d8b9104d60e1c10285d50dda008c0f78287069e08e43a4874f045e2dba126cfb1040a2e5a122c2a1002d058e1038aef040a09120a7c14f02c509167d88b58830f0cd40c3405180a2324a11ac33104d908a61268b8881a703e406982dc841b109c248416382c604bc6d7873903860b740078826837f362c11a829a833f2e443de8b9482fb346c3de8d1e82d71a844df86290dba05f20b0c00705b1025e1e4809708f62a1421c40e7802e09cc1ab80e702d607e40738161040a2b1c0b0838701ce05ac5938b2b16062c4c10d8aee82d70e440b0820501ce05ac3da81e50e5a2b1a0b5c0e702c208140b58ac70ba213e458181350d2a2c9c5948b1304c62bba0b5c39109f217c43e080b5048a1cb42b7869502f605ac81e416195b2039e0588209040e0a9a054c5c3088e039c07180a9057a00aa08ec373041903b63bb85eb092902fe5f58145176102d63e08888810b021410382051585021656a82091675005e00b827306ae2fdc1038205016a2e2441b80cb018a455c093833506e6021205ac3870baa17c45758b19158604d45818b0f016a2c740768262816b2c0c5878b1915d600bc077821b163d01860df8492802f09cc1ab8061002d02261028b9480c3018410280b5089e047419a808904e22e441028b59040a0e1c10d8b96816b113c08e833501120e4417385231cde1ed43708b951722179c6e48b590d9612741358229055e1a3c1118019169d0186030844f023a0cd40448bb7180a2d0406080b3181101865db844f023a0cd429181e718160e2410d8c04806b2cbc5a28b3f0712086a00bc27306ae02fc1338205002e1ed4737839105861b5c1384017840a018400b8b7d066a022200bc6d7040a2d641b983350be200d43e38e6f06a6067c16a86d7040a175400b80b502c10186102833500c202245be406187220b9c2f382050dae37245ac80610dae0cd429182e7040a175400b81618422058435382d105bf09945c842d197262dc45a8849f0d2208ec86342c385a2355215cc7c709790aa66af85451a6902262588127106e031406580c7020202540e1400980121b04364808884cf02fc1028207023a2c0c56340bf86ae0aa405f8be4833f156c097826681870e24061819e817f0ae40f380bf006b0dcc19a877500690ae619a852301fe02fe00b8211017e3024602849f176e08a63ee814480ab026c15c4035888e12c42e4803501ce038c054802b045211e404d80550386072c16b835d0a2d0aa61ab8bfd023a0a9e5818b40816709ac059814482ef34fc2a28d24824b))) (q (q (ReplayFast.packedGroup 6 0x332c6b583670ede14cc135838702da015a014c00b0a6e019405080171606003c02980350052020c01e80679a7e32fc62c827f1ac500f63708537008208c4612806719d500d600b8b03001e002c29b806500a61b8437280a106ae14e4014808300d60d9c04581b1011a074401e8387006a1b34393810b21cd00d66a9803518e100f601e8c1d0d9a3432046c08d1811022e1b386e50eb635b46608c6103a2022c1c3810b1be901ae3708041185633bc033c1b11a1900a6005853700ca02840e4801706ea2c0c00780530e3a0d5c2f887c705aa020c5cf8029174e3074639824f18e1014e1ba8b0303a61dd47d6916b0416031402983330736037409e836280a73eb408c916b018e014c05081c900fa10da032c0171606002c1ab800f02ee0aa436780650dc2019c676806b063a020c62c8033844a00ca035c00b001e0d5c00b8b0302ee0aa436780650dc2019c035819b0a6e025404186a70362006462c409582ee127436782a503161d5465f40658016005c581800f009a3eb40b9916b0416046406386a7012a0e8c032406b8a7e34aa033c545042101960628537039201ac5cf81011012227a02bd24f1a3500f660f8cbd006b1b3c6864017807a08145c1803d002e019400583570b4e151402b8211040a2e5403383330069019e17f816d0069015e01e820506ae019400b803d001615141088377001e2e4402b8b9719861f041e881fd02a9015e2ea81d100ae0ccc0e88b6f169e0e145af405786ce0bfc5af816d003e0a345b7403d807a01941ab8057181100f61ab8bed016a073c00b806500160d5c0078545180a2f7c03385231816174c01e406786ce0c741998bd505060a3417b85fb17ca2e74000403d86ce0bfc5df816d003e0a345ea4017802e002c1028228802f002c1ab875a801700f4005800f0dca0d5c00b8b030dc2020c0338081811a175404b8d4f1abe31b43698080812f1b341318c4f1a7e02061128080811b30141418bed0d9a020639390b080cf003c1ab8cf91792339c2ea809680cb0d5c007802a802f003c1ab8017007a00ac02b85d5040a16ac5c8803504ca0ccc0b682ff16f1015e1b785ab180a2d0414180bf17da1b34088892d0e4e218415d8072807b003c0058cfd007a003c0418b031afa354c638849d0e6d00f61ab800b17a500d61b3874716de2d3c04c890b0f0500ae0338bc880170ddc00b800f006a1754015802f0bce0e4466187c1027e002c0f483d112c216943738067007a081402b8b4d1a360a045ae40578d9e127410a403d840a2df2015c00f00563eb4083916b016e005c5818057007a04840408065011a357c0738d34811b1b3c24e82b310a609e462280e718b1019658183571a9e019465d40819aca35540738d38807b2c0c0938ce6805700d40468017006a07d41028b97071600ac0408b7c80571dd41ab85c916be00ac0324035802e0d5c01a8b031f5a45ac08380b700ae040c5f24035802e0d5c01a85e700162f945a08c0502b62efa01ac357002e00d4142833302da0bfc01e40658ba60b34108403d981630145df830717bd00d6007835717920d9c6058b41180a2f542e981cf051a007c5df402b8bca032a00bc03d002e16a4227800f0dc200ac03280a503a21754372808301a235f42bd8d5f0da61c9c01a90b10952089462f40d1807a029403280170baa16a424e860111be231413186cf06ce33340ae8c70814b00f400b83570e2a003c372844f0dc216a40528241180e2fd4493892d0da615ec45b8beb0ede04142548f43028102961318c0880cb00f400b8357001e01942ea8cf9012f098c67e402b807a005c1ab800f012e00ac0e885d5040a03440528263172903465c08263170902962d48b930af600d42548b86806b26b4493876f03520532015c02b0ba22cec5f483bd17f100ae0158b3f04c62d0a015c5a9089e029401a802b17dd02961de826317d5025e03285d5040a2dac1318b6680cb2f0c2e88bcb04c62f1a01ec00f06ae005c0328097005e2ef422780a501a235ac01783770be235fc6af8151007a346a068c36722d602dc367849d038a0acc42982791839029667c802f0d9e127467f875504e5025e5e48c0522d602dc367849d0566214c0684065801e0194033808d002e08141bb800f012e0e4429187c106660f444b08154812f2e5c044c38b0103086c5af4065802e0d5c0078bc917ee17442d48c0516822fb424e802b80ca121a00bc02b160602046a2800f01122c0c69f8b031aa6353c00b81071b9a02dc1568c4e81132c0c673408180560d5c0178b030102025c05280891a7d02965818d44812f0dd458185f1007902260178b031aaa0544684408196062f9201ec333010100ae01e8357001e053c102803d001e0d5c0a780670112058419985d516fa2e445c18b8904ca051400b8b79124e041c05088bd0386050c0b4815f014a03ac15883d901c6025c0154161811208143b7836703a22e445b7814507060a34493887104d62d7a0a7cbc917da2fdc5a08c090222005a01ec37706ae003c01e8067029e0e4429187c106660f444b0820502ab2dbc5a7828116bd053e1b385d503a207d41028b91172e053c1c58333071a2d3c5af822504d602bc16686ed01aa084414f82b1109607fa0a7cb8302c62e22033c20516d100f60fa8357001e2f945e48bed17ee30145a085c900ce302c1c885230f82) (ReplayFast.packedGroup 6 0x1b3c6a94127824e04b46838c50825b1b343658c10824f353c60a86d318dd041608281570df21bf489541258ee21dbc03341218bb6066204ec09d0e021c147cb90c704b6437202dc05b0625047e3fe81dd26f9042e085812d04320a7208cc5db0439045e079850503121542088c7171236491a085c12d0216102c1f98f9282173e341ff90f2820b44c489687032241040e2c58904820336a40e540ff90b6045a053c03b014d03ee65587b7195103be1ab802481db0db4584827a819f111c2ef891501f6124a006c5df0e82492422391c1162e00340ca405180a203b436780ce81db095c6a840eb96aa1b345bf40e7843e2ebc3668be6800f0d7c00382d68003000470340038002000a01dc0010075009e000802681cb00040c840e38002380a06ec0011bdd034e00087f281a3000417c40cb80022a42064c0011a91030e0008d16817f000468c40bd8002359a05cc0011ad102d60008b248167000459140b180022c82054c0011909029e0008c9e814b000464640998002304a04bc001174502560008c34811f0004634408d80022e3a045c00118d502260008b4a810b00046b8408180023002038c001180501ae0008d4c80cf00046bd406580023282031c569039101260008b8c808741040f78ff4807f372c370402f8002319a015c0011a2900a60008c9c804b00045ff40218002331200bc0011ab9004600080108017340c6c140099aee0006000800b187d00060008008801700045818048800300ac122800104ba00040158017048a010c57e802100e2002a00bc39100021ed47378043005e2da41ab8016804300040158cee8003009401480210002148a012c02106ee00043da806314fe148c0334021839a00840be831f00c900061508001066e0094014c23303f22c0c1048270804b008401587b5078a00bc012808480431ed412583c5007d00063da8089004211c403180010051019e0f3820504e100062ff8089004211c4150806703ce09441028225000209c2033c08906ee1ed415083d107320ccc0108471063a03944b088670dce09840408b4117aa2edc0e78364804300ac077802f0042019c035408986660c740e6806502f900fe015803f01110196146824b07221ed4129802103c60d9c07f81d100ca022443385e70dce1e3c15f8749023d02260158d6c810308140404067840a019a035c02b17ed019e0158b8880670d9c069402b805600ca021c25f19f100ae015804309f2019c012806b041209f2035c067158e023c005406783ca08240cf402b805600ce021827106ae019a015c7b5008600ac16a886b06ee01aa015c7b5072239bc021802100560084021826100861ed4010806b06ee0e4473783d10a460c744b080430bfe0204102803281032d3c5a08b6f16b208ec146836704d6089472c82f080d7067c10280fe80cf08140f34065844a09ac3b78381051a0c7c5e8877f068d010e0218b03005e08cc3da804300c73ebc10540439606010c00581e48087092c02187b506ea0e4416382d503c6008473786e104a60784372817d010607344b085390476018c6a98cfd1afa0894367905680c71ef40408cf880c31c9c0a5404d96062e52024c00b00122c4c004804900162bf4026800b00122ca45738af504fe2bba026c0610f8200bc1bb804d03da0024005820502b2068c55d8ac1093a0f441968737156d0186004800b16260024026800b15ea0e1c5958b2704aa2bba026c00900160ad2000c04d0001015e1ab821080a735840888cfa808b029c022404b8f6e093a020cbfb009500f63de8792806b0e04092400f8b620752005c18301610026005800906ae08145db400b8012002c1638b5880130024102800b058e2e4401a800b058e003c0a2892f10a22da45af81eb044a2d3a01ac00b058e00d401e8b94806b002c1638b950016010400482c7006a2e5c02980891721014e00582c716f900d61bb803480830024102804100160b1c5a78b9100160b1c02986cd028a24bc5bc87e1093e191a029c00b058e2e52020c03d0012002c10282c7169e0b1c5c88b9716f21a4424f81a70dda2d7a004c357180a002400582c706ae01040298b2d17522e6c05980b701822e842f584470b8603b4054806080a70104061800b058e0d5c6048b41041e2efa020c009007b04dc00540358142159c01a40098016030c1b382c706ae30144e38c0b16822efc2e981cf04d608fc376801f071202bc49c893d051e0a44462885b050e018c1418ba716f609dc11e80bd0172002201ac22d078e0f92005c00b1932002c651803d160600d437080410016003c3728ca9191e1c9c24e86cb223500d60058ca3001e002c01e80350a6e014c0fb403580ae00f458180350baa169c0058c8f093a180446e88250d4631e202bc03d005e002c65540418016032201ec035040a002c5ac403586ae002c5db403385060002014cba7040a2d3a00bc2051791002e0058537001e005c581806500a61c74014831d066600cc68d8d5f1a9e33e46be8c6d06ce0a3439386d3044a059a019c017001e00a4581800b0a6e019402986e50066019c6764033801e0ccc18e8b030dc214dc29c803500661b3439383a3226900ce0418b030dc2354c63886cf006500d6370800f008230ac677827319aa07ec11d82c08053005c007800b0a6e019402980a106ae07240148c051abe074429c8cf91afa)) (q (ReplayFast.packedGroup 6 0x14dc0108d4f002e31b46518c051ad6357c0a884a9004a1d9c68d814f047600cc4878cf9218a0cd456e40259f4204746be806119f1008600085bd006a01dc09e85df1b9605d4223801d07461a9c636802117ba00449318024806b0d5c5938c05160600c61018b90805f042c016c68509160fbc5f180f680531bfc38387052249003e1b78225064a043c39387e5001d005e00b8cca804b033448c4023a49200dc3638021800216840798037088e1c5c0038808802f0d5c00080170f860e8c3e287b5183a31e46668ccf046e0dbc366802116be16e409c86e7004a32ec92480370b42111c38b802301e6001c2b48220804b005c3da80010f8a333463c802116be21fc49887e3125e1f842dc86cd06de30741ab83a30182005401181df014215a416440218002005c3e28ccd18f21b341b782370f86333c60e83a10f6a2c0c17e84d7197602dc07885b5135a04e449786e710a21f842ef8279002a01fc65840178002005c5a38b5e802f332c0108017199e1edc63c86cd06de08dc3be80010b7204e43738dcb02fe0b143708f4d1975005e11b8021000201dc681801703da32ec63c80231a062d7c7d4856519620ef465f40218002008425b8ccc804304f40104023977e2d7c1018af4804300fc000401ba086410437f9036802f182c000401197ba1d42004c0871f35001e07c89190062218a002c26b0bb60e2c0e88d43015e24e449e80d901ae0d9c00f828f05221dc410b86ed10b609ac14387e1118a0014003812704ee07c433980a318a2110c2fc400784d602c411e86cf0d921b0401680ea800b0d9c13580e904ea0894093400386da3992000c02900760024000803b01a602140018005000e00442d8836f0f0a24bc428801b046a008400b80c880370084000803b01a6004400385b106de1e144978851010a0d5c0018005052e12d40f5822300360dcc19780ef026e010418083871616017c02386e702a6499200dc00306f2000401d80d30022001c2d8836f0f0a24bc428808503d6088c013892d116e001414b832f026e0b640838721098e023405e40158056006a002c001000e004401d8021010a034c0778387000a005405380a5013202a4032823b0dda350c08c80ff1279005601280150b62012c0354015804a0dbc1358125070e07442d78023009626b415788a70116032c05f8133124e2c2c01c8855037a21c43758014804b030c047805900cd008e4258851104a24bc6a189ad00cd001601480070076004400080d30dc20024001802f004209ac04285b106de1e14497885103d6088c0e8876f070e249c438828b072200141b98b0b0dce17ac3a98dc90f660e8c00c93670045005601a8293052a027a000c03b0012021409f802900420d5c000838700490006010801501c2004400385b10f0a249c1ab800301ba1dbc1358871051601140004047924e20940248b0b0dda01c2022c3730b621e14497885115c202dc0f58223125a22dc493882506ae12d419a82d705b204ac0228049008e2c2a024c0971a86022a023c721023604ac08384b50dce1bb402383b7229e132c04884a90171011e22384790ada154403c82ea808b0cd41b9803b0eee0e441d2880f000a0d8c23d914f0cc20ac439e86310f99006e02b870e802b0054001401786160122003c017004202140018135002200ec1b980b5066a04bc04980070d4e011414b82d5105e04dc6d48d27020205943e387350446006c02393d700d1011e14b8373045e06d402d87a701be1ae42684045800602d419a812f01261a9c0038373024604d4042835701ba004401d87d10102011c03687c70956156c2f3915300de040407980f501360154022835b02522302040c099011e0254044801b0702088c490808080db000c091812f00da20241b080f301ea2f3402a406d8006048c097835701f201b40e1818100fa042a036c123025e03cc07a828900aa04246d4873b0b3201b2023c335097a068402380aa80370264047801b011102d60018357026a0002046c003065e00ec08e87c70bce1d84115407180e202d4101808c81c30dc41b78b5881a3043407640578d22015a059c40b00ad01862d7806080bf0cbc02f40b186ce0b2a02dc39500b5001e1a880068147084c070407386de01ca040c3710ede065c43f403d8c1a047a00dc1c703d5004e009801b014500ae24d805680231ed400887b5005600f405380210076023c1c88e6f01660d5c0408bbb0bd61b9c3c78749023a091c061402b807a0e443da835700060084737802f004a050c0718029072239bc058802500762c0c08e86e112c203440158147047604540bd9030807b00ec01e8008810f021c02b410b8872042c02b41518772015a0a2cdcb004d04f665a803a80bf0a5c1c6805e826f0dcc0dd4133844e1c94368807281cb0d5c0998cf919fa039409e8d03160633fc09b8ce7023232c209ec35702662da40a28cfd01ca0d5c099813d02a233fc67c8cb119da16c40258c8082a30efc3e185691b9633e466f849b19cd04f61ab8133196232040728cfd19da16c467c804b0d9a33fc1df87c30ad2372c66f86e1027a1a9c3489114822b0e442f388670f1e1b9c3a48115057d053e6bf854d1a35053660587b71811052e1018026828b080c57e403d807a02120a1c0290d9a02120a0c203172904fe3668028827b31643938c2a826f0dac1b78c80825b) (q (ReplayFast.packedGroup 6 0x468187c30006001401080150d9a005c1358009000e0d5c5f28b7d0b72002c673822500e61c9c48b8d3e8017340c5be8fa90295000e0028021002a1b341b7801704d600241ab800100161dcc497885115c2000c05b8317001e11ac3738b0b070e2d02007c5b51682012c5cb400b800a008400a86cd001204f400386e106ae00043da87b700160534006860b0032004c5cb400b8002340c00280210f6a16d400a86cd002e09ac004813d000e1b841ab89170022009c00c82cf00162d045f680c101a1002e23586e702761d24681826b070e002c5c18b890bb20524007894916d2230c08e885b057e2dba00cc6a700ae00ac88a40118f6a0004305817f1a0611ac09d8009027a001c3708010801707442da836f0ede030468880ed01b6080c155800b004d0056004813d000e1b840108357000200543da80fb176e04ec2358d0316b205fc3058203004e0046008816f0abe045c01440158012001c002802106ae005c0008bb7191e1b2c00680e116b21dcc08c892f19561f841df8015002715a40a5400d80020dd417e80f501e2340c004813d000e1b845a39245073a0e8c012819d0d4e38541064009982e005c13580050002002468180e10f8604f400381270ede0d5c5a78ba7189e073c2dc83870182036c688820301da0aac013891700173ea40724009827a001c093800500420d5c00b8001182e002c00487b718e5002e1b7826b15c202dc18b800d0016314c1858b52801b2cb40018ba080170dbc02581190b722d22004c84b10a2209449789ad174204846294007800e305c00380051606000403b802106ae005c5d38c73169e16e40254005827a31c400280078002001c6e54005800a04f401080090d9e32a2004c13d1aa5001609e8ca91aa60084002800d002e004c2ed800b001204f4370800106da030407482030f6a00440a240138016076c004813d0dc200140108357002e00040098ca91aa6006c1858027118a05bc008890900290046000816f0d4e00840bf80750c1604440dc81b70139003609e83571811002e09e8357181204f4010800b001a00445ac86cf16fd00463cb8009000a00041ba82fd09ae03c407a80fd018e01ec03e8b4709220e7401283a31c2a2022005c001027a002c5ca400d827a000400687b5168e2e52006c01700421bb41c38009027a1b8400081c11a861a3c49e8ca9172a216c5a3837505fa1ca41ce83a30472009400c4009827a31c2002c13d00420d5c00b80090f6a00c40068013000a2ea460c8c51024e0b4a002c13d001a00c40ed800100120e8c1ab80050022018c0114011800a000400487c3002238542ef800d0062076c1d1813d06ae008c00081c9038600742af87af005d001600080090f8600449318e1500620034009813d0dc2076c1d187b500420d5c00b8ff9051200640d580e70406009c050802b192201640028d0b092e33a2008c00d0062076c004802d074604f4010835700020044079801f0142008e00d8026803f1b843538057224a010c0734011815a009c03181c903861a9c02b85650f5e445c7cd80b32201003600480010f8604f40068c75000f00042de87c3074604f401180070021003600085bd0062073c004802d0f860e8c1ce87b5027a00841ab8017071200cc5d48c191a86176c135836d127a017400f885b01aa0a2c14391f1088e168448a80cf0472246400892631a620c44027842126fa00f49218c39001a40946314033800216f400487c3074604f40198011004500ce00080090f860e8c003c0f101ea111c2d08915000e38540c74031827a013409e8c71027a2e54004802d00021f0c1d1839d0742074c17e85c1004a03c407a803110121a9c70a80ad00c6009a018c7170bbe05e2016c021002e1bb4009402380460002009c13d00021f0c6c14009827a008400b800100121b9c376846b195a2d1c6e5817f17321b840288d57058a03047eb86ff1f99002609e8c71027a0d5c00080090bbe02ec009816f0c12009c2e0801b82823022009c001002604ec681801b0053008402b86a7027a00042ef80bb0dc2182c30480290b76021c013855f005a042c3d783cf03860ccc3f6401b800203cc30581030226488a009c02100ae1a9c09e80010bbe02ec370835724c62d1c48b817f0c160f3c00d855f028a021c01480f3002633840189043030a4052018c6e1029a03ec0968df080533e5c7ce87051f31006e08b802e801304f40108001001205140b786a700ae44b488b803f00510026000846b027a00841ab800901ea03cc3058103003600cc0d78433085e00c443186e1020900ce3538057225a010c0a64009804200cc3538057001100ce000846b027a00841ab81af003600c40c68fa2806305340a48d6c8037412481c87050e0e4114542801a8043008409e8d7c804b031400084d703a6020c30c82590261008601280211a9e005c0008ca304d61b4c1b789ad125e2144001827b016e0c5c5c840258042353c00087b5004a2d1c1ab8917006235fc6518d5f172230141de820319f23ea45934031827a00943da8021002e00046528d811a9e1efc2358d0317b631bc3738b930b4a16ec060836d0062077c40e882310aa214415f8b7b1a3a089408e8cf880631efc6b08d031726014c0868fa9004d00963da802506ae00840138001180a2d1c018402586ae00043da860b0aca157c2b487970ee2) (ReplayFast.packedGroup 0 0x17004200140038009002a1b3400180011aaa090c0068b7c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34409 : (runProg 6 (evenMask 217) (s34409,get4 s34409 0) p34409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [12] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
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
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h72 h80 h84 h88 h96 h103 h104 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u72 Z1235 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1241 72) 88) 96)
  have u120 := (R u96 (R u88 (R u72 Z1247 72) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3385,Z7206,(R u1 Z3 1)⟩,⟨Z776,(R Z4345 u86 86),Z776,Z776⟩,⟨Z1826,Z5305,Z1826,Z1826⟩,⟨Z2456,Z6148,Z2456,Z2456⟩⟩,⟨⟨Z139,Z3632,Z7529,Z139⟩,⟨Z1165,Z4691,Z1165,Z1165⟩,⟨(R Z1976 u104 104),(R (R (R Z5440 u60 60) u86 86) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2605 113),Z6398,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3818,Z7755,(R u65 Z446 65)⟩,⟨Z1394,(R (R Z4999 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2198,Z5666,Z2198,Z2198⟩,⟨Z2851,Z6588,Z2851,Z2851⟩⟩,⟨⟨Z564,Z4156,Z564,Z564⟩,⟨(R u29 Z1564 29),(R Z5174 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2303 45),(R Z5871 u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3180,Z6833,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3454,Z7311,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4456 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1846,(R Z5340 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2507 113),Z6208,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3671,Z7549,(R u72 Z185 72)⟩,⟨Z1307,(R Z4716 u120 120),Z1307,Z1307⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5502 u86 86),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6436,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z492,Z3861,(R Z7814 u104 104),Z492⟩,⟨Z1416,(R (R Z5048 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2225,Z5756,Z2225,Z2225⟩,⟨Z2946,Z6636,Z2946,Z2946⟩⟩,⟨⟨Z580,(R Z4192 u84 84),Z580,Z580⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5199 u84 84),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u109 Z2326 109),Z5992,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3235,Z6876,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,Z7384,(R u1 Z45 1)⟩,⟨Z957,Z4556,Z957,Z957⟩,⟨Z1871,(R Z5377 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2524 49),Z6258,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z267,Z3719,Z7587,Z267⟩,⟨Z1336,Z4912,Z1336,Z1336⟩,⟨Z2156,(R (R (R Z5574 u60 60) u87 87) u124 124),Z2156,Z2156⟩,⟨Z2738,Z6520,Z2738,Z2738⟩⟩,⟨⟨Z511,Z3886,Z511,Z511⟩,⟨(R u29 Z1473 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2249,Z5800,Z2249,Z2249⟩,⟨(R Z2995 u124 124),Z6676,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z611,(R Z4238 u120 120),Z611,Z611⟩,⟨Z1734,Z5235,Z1734,Z1734⟩,⟨(R u109 Z2359 109),Z6028,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u96 Z3294 96),Z6958,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,Z7513,(R u1 Z99 1)⟩,⟨Z1003,(R (R Z4612 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1945,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1945,Z1945⟩,⟨(R u113 Z2556 113),Z6361,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3761,Z7718,(R u72 Z328 72)⟩,⟨Z1359,(R Z4943 u84 84),Z1359,Z1359⟩,⟨Z2177,Z5618,Z2177,Z2177⟩,⟨(R (R Z2784 u86 86) u120 120),Z6552,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z542,(R (R Z4110 u60 60) u124 124),Z542,Z542⟩,⟨(R u93 Z1497 93),Z5115,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2277,(R Z5848 u120 120),Z2277,Z2277⟩,⟨Z3044,Z6774,Z3044,Z3044⟩⟩,⟨⟨Z714,(R Z4278 u84 84),Z714,Z714⟩,⟨Z1789,Z5276,Z1789,Z1789⟩,⟨(R u109 Z2411 109),Z6082,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3335,Z7085,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3413,Z7210,(R u1 Z11 1)⟩,⟨(R u16 Z790 16),(R (R Z4356 u86 86) u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1830,(R (R Z5310 u60 60) u124 124),Z1830,Z1830⟩,⟨(R (R Z2485 u80 80) u104 104),Z6168,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R Z162 u8 8),Z3639,Z7533,(R Z162 u8 8)⟩,⟨(R Z1172 u24 24),(R (R Z4699 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2021 103),(R (R (R Z5470 u60 60) u86 86) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2615 113),Z6410,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z463,Z3827,(R Z7770 u104 104),Z463⟩,⟨Z1401,Z5015,Z1401,Z1401⟩,⟨Z2210,(R (R Z5677 u60 60) u124 124),Z2210,Z2210⟩,⟨(R Z2862 u24 24),(R Z6604 u104 104),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z568,Z4172,Z568,Z568⟩,⟨(R u29 Z1568 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2314 109),Z5956,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,Z6839,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,Z7315,(R u65 Z32 65)⟩,⟨Z900,Z4467,Z900,Z900⟩,⟨Z1853,(R Z5347 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2511 113),Z6216,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3677,Z7553,(R u1 Z206 1)⟩,⟨Z1316,(R (R Z4723 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u45 Z2084 45),(R (R (R Z5506 u60 60) u86 86) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6448,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z498,Z3874,Z7835,Z498⟩,⟨(R Z1437 u60 60),(R (R Z5054 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2235,Z5769,Z2235,Z2235⟩,⟨(R Z2967 u60 60),Z6644,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z584 16),Z4203,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5206 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2331 45),Z6002,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3245,Z6918,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,Z7394,(R u65 Z65 65)⟩,⟨Z982,(R Z4576 u120 120),Z982,Z982⟩,⟨(R u109 Z1906 109),(R Z5383 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2528 49),Z6270,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z282,Z3725,(R Z7607 u104 104),Z282⟩,⟨Z1344,Z4919,Z1344,Z1344⟩,⟨Z2160,(R Z5580 u87 87),Z2160,Z2160⟩,⟨Z2747,Z6534,Z2747,Z2747⟩⟩,⟨⟨Z519,(R Z4058 u84 84),Z519,Z519⟩,⟨(R u93 Z1484 93),(R Z5079 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2257,(R (R Z5808 u60 60) u124 124),Z2257,Z2257⟩,⟨Z2999,Z6681,Z2999,Z2999⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4242 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1751,(R (R Z5244 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u109 Z2363 109),Z6046,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3317,Z6991,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3581,Z7517,(R u1 Z103 1)⟩,⟨Z1042,Z4619,Z1042,Z1042⟩,⟨Z1949,(R Z5410 u84 84),Z1949,Z1949⟩,⟨(R u49 Z2576 49),Z6368,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3767,Z7725,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1370,(R Z4953 u86 86),Z1370,Z1370⟩,⟨Z2181,Z5623,Z2181,Z2181⟩,⟨Z2791,Z6560,Z2791,Z2791⟩⟩,⟨⟨Z546,Z4119,Z546,Z546⟩,⟨(R u29 Z1506 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2286,Z5856,Z2286,Z2286⟩,⟨(R Z3049 u124 124),(R Z6798 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4298 u84 84) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1800,Z5292,Z1800,Z1800⟩,⟨(R u109 Z2421 109),Z6092,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3352,Z7089,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3424,Z7247,(R u65 Z20 65)⟩,⟨(R (R u16 (R Z803 u8 8) 16) u32 32),(R Z4367 u86 86),(R (R u16 (R Z803 u8 8) 16) u32 32),(R (R u16 (R Z803 u8 8) 16) u32 32)⟩,⟨Z1834,(R (R Z5318 u84 84) u86 86),Z1834,Z1834⟩,⟨(R u49 Z2491 49),Z6182,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z166 u8 8),Z3645,(R Z7540 u104 104),(R Z166 u8 8)⟩,⟨(R u29 Z1261 29),Z4705,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5479 u86 86),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2647,(R Z6420 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z478,Z3843,Z7789,Z478⟩,⟨Z1407,Z5024,Z1407,Z1407⟩,⟨Z2215,(R (R Z5695 u60 60) u124 124),Z2215,Z2215⟩,⟨Z2893,(R Z6612 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4178 u60 60) u124 124),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 Z2318 109),Z5966,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3207,Z6849,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3471,Z7327,(R u1 Z37 1)⟩,⟨(R (R Z930 u84 84) u86 86),Z4487,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1860,(R Z5354 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2515 113),Z6226,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3696,Z7558,(R u65 Z232 65)⟩,⟨Z1323,Z4730,Z1323,Z1323⟩,⟨(R u109 Z2122 109),(R (R (R Z5518 u60 60) u87 87) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2708 113),Z6500,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z3878,Z7845,Z502⟩,⟨Z1442,(R Z5059 u87 87),Z1442,Z1442⟩,⟨Z2239,(R Z5779 u120 120),Z2239,Z2239⟩,⟨(R Z2972 u60 60),Z6658,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z594,Z4219,Z594,Z594⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5215 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2335 45),Z6012,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3261,Z6950,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,(R Z7493 u104 104),(R u65 Z69 65)⟩,⟨(R Z986 u84 84),Z4583,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1925,(R Z5388 u84 84),Z1925,Z1925⟩,⟨(R u49 Z2532 49),Z6286,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z291,Z3733,Z7624,Z291⟩,⟨Z1349,Z4928,Z1349,Z1349⟩,⟨Z2165,Z5589,Z2165,Z2165⟩,⟨Z2752,(R Z6540 u104 104),Z2752,Z2752⟩⟩,⟨⟨Z531,Z4075,Z531,Z531⟩,⟨(R u93 Z1488 93),(R Z5086 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2266 u60 60),(R Z5813 u120 120),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3020 u60 60),Z6686,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4248,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1760,Z5252,Z1760,Z1760⟩,⟨(R u45 Z2383 45),Z6065,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3321,Z7026,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z7521,(R u65 Z117 65)⟩,⟨Z1101,(R Z4660 u120 120),Z1101,Z1101⟩,⟨Z1967,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1967,Z1967⟩,⟨(R u49 Z2587 49),Z6374,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3794,Z7734,(R u88 (R u72 Z382 72) 88)⟩,⟨Z1381,(R Z4964 u86 86),Z1381,Z1381⟩,⟨Z2185,(R Z5643 u120 120),Z2185,Z2185⟩,⟨(R u103 Z2827 103),Z6568,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z555,(R Z4128 u84 84),Z555,Z555⟩,⟨(R u29 Z1510 29),Z5136,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2292 u124 124),(R (R (R Z5863 u60 60) u120 120) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6802,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4310 u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1818,Z5297,Z1818,Z1818⟩,⟨Z2435,Z6114,Z2435,Z2435⟩,⟨Z3359,Z7093,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,Z7291,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4442,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1838,(R (R Z5325 u84 84) u86 86),Z1838,Z1838⟩,⟨(R u49 Z2497 49),Z6198,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z176,Z3652,(R Z7544 u104 104),Z176⟩,⟨(R u93 Z1286 93),(R (R (R Z4711 u60 60) u120 120) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R (R (R Z5491 u60 60) u86 86) u124 124),Z2041,Z2041⟩,⟨(R Z2652 u60 60),Z6428,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z486,Z3854,(R Z7807 u104 104),Z486⟩,⟨Z1411,(R Z5043 u120 120),Z1411,Z1411⟩,⟨Z2220,Z5701,Z2220,Z2220⟩,⟨(R u113 Z2928 113),(R Z6628 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4184,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5192,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u109 Z2322 109),Z5980,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3216,Z6869,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R Z7373 u104 104),(R u1 Z41 1)⟩,⟨Z936,Z4507,Z936,Z936⟩,⟨(R Z1867 u104 104),(R Z5361 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2519 113),Z6244,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z255,Z3712,Z7581,Z255⟩,⟨Z1330,(R Z4906 u86 86),Z1330,Z1330⟩,⟨Z2145,(R Z5554 u87 87),Z2145,Z2145⟩,⟨(R u113 Z2726 113),Z6512,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z507,Z3882,Z507,Z507⟩,⟨(R u29 Z1469 29),Z5066,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2243,(R (R Z5787 u60 60) u124 124),Z2243,Z2243⟩,⟨Z2991,Z6666,Z2991,Z2991⟩⟩,⟨⟨Z601,Z4231,Z601,Z601⟩,⟨Z1723,(R Z5220 u86 86),Z1723,Z1723⟩,⟨(R u45 Z2339 45),Z6020,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3267,Z6954,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3539,Z7497,(R u1 Z89 1)⟩,⟨Z993,Z4603,Z993,Z993⟩,⟨Z1936,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1936,Z1936⟩,⟨(R u113 Z2552 113),Z6351,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z317,Z3739,Z7692,Z317⟩,⟨Z1355,(R (R Z4934 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2173,Z5597,Z2173,Z2173⟩,⟨Z2777,Z6544,Z2777,Z2777⟩⟩,⟨⟨Z537,Z4100,Z537,Z537⟩,⟨(R u93 Z1492 93),(R (R (R Z5099 u60 60) u86 86) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2270,(R (R Z5840 u60 60) u124 124),Z2270,Z2270⟩,⟨Z3037,Z6700,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4258 u84 84) u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1765,Z5268,Z1765,Z1765⟩,⟨(R u45 Z2395 45),Z6074,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3327,Z7039,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,Z7525,(R u65 Z127 65)⟩,⟨(R Z1118 u24 24),Z4671,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1972 u104 104),(R (R (R (R Z5428 u60 60) u86 86) u87 87) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2591 49),Z6384,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z3800,(R Z7743 u104 104),Z406⟩,⟨Z1389,Z4979,Z1389,Z1389⟩,⟨Z2189,(R (R (R Z5647 u60 60) u120 120) u124 124),Z2189,Z2189⟩,⟨Z2843,Z6578,Z2843,Z2843⟩⟩,⟨⟨Z560,Z4139,Z560,Z560⟩,⟨(R u93 Z1532 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2298 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6812,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4332 u86 86),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1822,Z5301,Z1822,Z1822⟩,⟨Z2452,Z6132,Z2452,Z2452⟩,⟨Z3376,Z7174,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,(R Z7207 u104 104),(R u1 Z4 1)⟩,⟨(R u16 Z778 16),(R Z4347 u86 86),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1827,Z5306,Z1827,Z1827⟩,⟨(R Z2482 u104 104),Z6150,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z141,Z3633,Z7530,Z141⟩,⟨Z1167,(R Z4694 u120 120),Z1167,Z1167⟩,⟨(R u103 Z2015 103),(R Z5441 u86 86),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2612 113),Z6400,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3821,Z7760,(R u65 Z447 65)⟩,⟨Z1395,Z5001,Z1395,Z1395⟩,⟨Z2199,Z5667,Z2199,Z2199⟩,⟨Z2852,Z6592,Z2852,Z2852⟩⟩,⟨⟨Z565,Z4165,Z565,Z565⟩,⟨(R u29 Z1565 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2306 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3181,Z6834,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3455,(R Z7312 u104 104),(R u65 Z29 65)⟩,⟨Z883,(R (R Z4458 u60 60) u124 124),Z883,Z883⟩,⟨Z1847,(R Z5342 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2508 113),Z6210,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3672,Z7550,(R Z191 u84 84)⟩,⟨Z1309,(R Z4718 u120 120),Z1309,Z1309⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R (R (R Z5503 u60 60) u86 86) u120 120) u124 124),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6438,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z495,Z3866,Z7825,Z495⟩,⟨Z1421,Z5049,Z1421,Z1421⟩,⟨Z2229,(R Z5757 u120 120),Z2229,Z2229⟩,⟨Z2952,Z6638,Z2952,Z2952⟩⟩,⟨⟨Z581,(R Z4195 u86 86),Z581,Z581⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5203 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u109 Z2328 109),Z5994,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,Z6880,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,Z7387,(R u65 Z62 65)⟩,⟨Z959,Z4563,Z959,Z959⟩,⟨(R u45 Z1879 45),(R (R Z5378 u84 84) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2525 49),Z6260,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3721,Z7592,(R Z269 u8 8)⟩,⟨Z1337,Z4915,Z1337,Z1337⟩,⟨Z2157,(R (R Z5577 u87 87) u120 120),Z2157,Z2157⟩,⟨Z2742,Z6524,Z2742,Z2742⟩⟩,⟨⟨Z512,Z4051,Z512,Z512⟩,⟨(R u29 Z1475 29),Z5071,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2251,Z5802,Z2251,Z2251⟩,⟨(R Z2996 u124 124),Z6677,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4239 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1735,Z5241,Z1735,Z1735⟩,⟨(R u109 Z2360 109),Z6034,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u96 Z3300 96),Z6966,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3570,(R Z7514 u104 104),(R u1 Z100 1)⟩,⟨Z1004,Z4614,Z1004,Z1004⟩,⟨Z1946,(R Z5406 u84 84),Z1946,Z1946⟩,⟨(R u113 Z2557 113),Z6362,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3762,Z7719,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1360,(R Z4946 u84 84),Z1360,Z1360⟩,⟨Z2178,Z5620,Z2178,Z2178⟩,⟨(R Z2785 u86 86),Z6554,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z543,(R (R Z4111 u60 60) u124 124),Z543,Z543⟩,⟨(R u93 Z1499 93),Z5117,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2279,(R (R Z5850 u60 60) u124 124),Z2279,Z2279⟩,⟨(R Z3046 u124 124),Z6775,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4280 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u103 Z1796 103),Z5280,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 Z2412 109),Z6084,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3337,Z7086,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7211,(R u1 Z12 1)⟩,⟨(R (R u16 (R Z798 u8 8) 16) u32 32),(R Z4362 u86 86),(R (R u16 (R Z798 u8 8) 16) u32 32),(R (R u16 (R Z798 u8 8) 16) u32 32)⟩,⟨Z1831,(R (R Z5311 u60 60) u124 124),Z1831,Z1831⟩,⟨(R (R Z2486 u80 80) u104 104),Z6170,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R Z163 u8 8),Z3641,Z7534,(R Z163 u8 8)⟩,⟨Z1254,(R (R Z4700 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u103 Z2022 103),(R Z5474 u86 86),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2616 113),Z6412,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z469,Z3829,(R Z7771 u104 104),Z469⟩,⟨Z1403,Z5016,Z1403,Z1403⟩,⟨Z2211,Z5678,Z2211,Z2211⟩,⟨(R Z2864 u24 24),(R Z6606 u104 104),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z569,(R Z4174 u120 120),Z569,Z569⟩,⟨(R u29 Z1569 29),(R Z5183 u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2315 109),Z5958,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3198,(R Z6840 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,Z7316,(R u65 Z34 65)⟩,⟨Z901,Z4474,Z901,Z901⟩,⟨Z1854,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2512 113),Z6218,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3689,Z7554,(R u65 Z221 65)⟩,⟨Z1317,(R (R Z4724 u60 60) u124 124),Z1317,Z1317⟩,⟨(R u109 Z2110 109),(R (R (R Z5507 u60 60) u86 86) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2681,Z6494,Z2681,Z2681⟩⟩,⟨⟨Z499,Z3875,Z7836,Z499⟩,⟨(R (R Z1438 u32 32) u60 60),(R (R Z5055 u60 60) u124 124),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨Z2236,(R (R Z5771 u60 60) u124 124),Z2236,Z2236⟩,⟨(R Z2968 u60 60),Z6652,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z585,Z4207,Z585,Z585⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5207 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2332 45),Z6006,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3258,Z6946,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,Z7490,(R u65 Z66 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z4578 u60 60) u124 124),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5385 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2529 49),Z6272,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3726,(R Z7611 u104 104),(R u72 Z284 72)⟩,⟨Z1345,(R Z4921 u84 84),Z1345,Z1345⟩,⟨Z2161,(R (R (R (R Z5581 u60 60) u87 87) u120 120) u124 124),Z2161,Z2161⟩,⟨Z2748,Z6535,Z2748,Z2748⟩⟩,⟨⟨Z522,(R Z4059 u84 84),Z522,Z522⟩,⟨(R u93 Z1485 93),(R Z5083 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2260,Z5809,Z2260,Z2260⟩,⟨Z3012,Z6682,Z3012,Z3012⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4243 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1755,Z5245,Z1755,Z1755⟩,⟨(R u109 Z2364 109),Z6050,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3318,(R Z7010 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3582,Z7518,(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z4649,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1950,(R Z5411 u84 84),Z1950,Z1950⟩,⟨(R u49 Z2577 49),(R Z6370 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3773,Z7726,(R u103 Z341 103)⟩,⟨Z1375,(R Z4960 u86 86),Z1375,Z1375⟩,⟨Z2182,Z5632,Z2182,Z2182⟩,⟨Z2794,Z6561,Z2794,Z2794⟩⟩,⟨⟨Z547,Z4123,Z547,Z547⟩,⟨(R u29 Z1507 29),Z5125,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2289 u124 124),(R (R (R Z5857 u60 60) u120 120) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3050 u124 124),Z6799,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z722,(R (R (R Z4302 u60 60) u84 84) u124 124),Z722,Z722⟩,⟨(R u103 Z1809 103),(R Z5294 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6094,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3353,Z7090,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R Z7267 u104 104),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4402 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1835,(R (R Z5322 u84 84) u86 86),Z1835,Z1835⟩,⟨(R u49 Z2492 49),Z6192,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3647,(R Z7541 u104 104),(R Z167 u8 8)⟩,⟨(R u29 Z1266 29),Z4706,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5480 u86 86),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2649 u60 60),Z6422,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z481,Z3847,(R Z7797 u104 104),Z481⟩,⟨Z1408,(R (R Z5026 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2217,(R Z5698 u120 120),Z2217,Z2217⟩,⟨(R u49 Z2895 49),(R Z6616 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z573,(R (R Z4179 u60 60) u124 124),Z573,Z573⟩,⟨(R u93 Z1591 93),(R Z5188 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2319 109),Z5974,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3208,Z6850,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3472,Z7348,(R u1 Z38 1)⟩,⟨(R (R Z931 u84 84) u86 86),Z4495,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1864,(R Z5357 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2516 113),Z6232,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3707,Z7559,(R u65 Z233 65)⟩,⟨Z1327,Z4731,Z1327,Z1327⟩,⟨Z2133,(R Z5527 u87 87),Z2133,Z2133⟩,⟨(R u113 Z2714 113),(R Z6504 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z503,Z3879,Z7846,Z503⟩,⟨(R u96 Z1445 96),Z5060,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2240,(R (R Z5780 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2979,Z6660,Z2979,Z2979⟩⟩,⟨⟨Z595,Z4220,Z595,Z595⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5217 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2336 45),Z6014,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3263,(R Z6951 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3533,Z7494,(R u65 Z70 65)⟩,⟨(R Z988 u87 87),Z4587,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1928,(R Z5389 u84 84),Z1928,Z1928⟩,⟨(R u113 Z2549 113),Z6288,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3735,Z7625,(R Z298 u86 86)⟩,⟨Z1350,Z4930,Z1350,Z1350⟩,⟨Z2166,(R Z5594 u120 120),Z2166,Z2166⟩,⟨Z2754,Z6541,Z2754,Z2754⟩⟩,⟨⟨Z533,Z4083,Z533,Z533⟩,⟨(R u93 Z1489 93),(R Z5087 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2267 u60 60),(R (R Z5814 u60 60) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3021 u60 60),Z6688,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4250,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1761,Z5253,Z1761,Z1761⟩,⟨(R u45 Z2385 45),Z6068,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3323,Z7028,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,Z7522,(R u65 Z118 65)⟩,⟨Z1114,(R (R Z4662 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1968,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1968,Z1968⟩,⟨(R u49 Z2588 49),Z6378,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3795,Z7735,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1382,(R Z4972 u87 87),Z1382,Z1382⟩,⟨Z2186,(R (R Z5644 u60 60) u124 124),Z2186,Z2186⟩,⟨(R u103 Z2830 103),(R Z6572 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z556,(R Z4132 u86 86),Z556,Z556⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5148,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R Z2293 u124 124),(R Z5864 u120 120),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6805,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z741,(R Z4311 u84 84),Z741,Z741⟩,⟨Z1819,Z5298,Z1819,Z1819⟩,⟨(R u16 Z2442 16),Z6126,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3372,Z7158,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,Z7307,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4443,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1839,(R (R Z5335 u84 84) u87 87),Z1839,Z1839⟩,⟨(R u49 Z2499 49),(R Z6202 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3653,(R Z7545 u104 104),(R u72 Z178 72)⟩,⟨(R u93 Z1287 93),(R (R (R Z4712 u60 60) u120 120) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2042,(R (R Z5499 u86 86) u120 120),Z2042,Z2042⟩,⟨(R Z2653 u60 60),Z6430,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z488,Z3855,(R Z7809 u104 104),Z488⟩,⟨Z1412,(R (R Z5044 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2222,(R (R (R Z5702 u60 60) u120 120) u124 124),Z2222,Z2222⟩,⟨(R u113 Z2933 113),Z6630,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4186,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u96 Z1639 96),(R (R Z5194 u84 84) u87 87),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u109 Z2323 109),Z5986,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3232,Z6870,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z7377,(R u1 Z42 1)⟩,⟨Z941,Z4511,Z941,Z941⟩,⟨Z1868,(R Z5373 u84 84),Z1868,Z1868⟩,⟨(R u113 Z2521 113),Z6252,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z256,Z3715,Z7582,Z256⟩,⟨Z1332,Z4908,Z1332,Z1332⟩,⟨Z2150,(R (R (R Z5556 u60 60) u87 87) u124 124),Z2150,Z2150⟩,⟨Z2734,Z6514,Z2734,Z2734⟩⟩,⟨⟨Z508,Z3883,Z508,Z508⟩,⟨(R u29 Z1470 29),Z5067,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2244,Z5797,Z2244,Z2244⟩,⟨Z2992,Z6668,Z2992,Z2992⟩⟩,⟨⟨Z605,Z4232,Z605,Z605⟩,⟨Z1729,(R Z5225 u87 87),Z1729,Z1729⟩,⟨(R u109 Z2356 109),Z6022,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3272,Z6955,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,Z7499,(R u1 Z90 1)⟩,⟨Z997,(R Z4606 u120 120),Z997,Z997⟩,⟨Z1937,(R Z5401 u84 84),Z1937,Z1937⟩,⟨(R u113 Z2553 113),Z6352,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3756,Z7700,(R (R Z322 u8 8) u39 39)⟩,⟨Z1356,Z4935,Z1356,Z1356⟩,⟨Z2174,Z5608,Z2174,Z2174⟩,⟨(R Z2781 u120 120),Z6546,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z538,Z4102,Z538,Z538⟩,⟨(R u93 Z1493 93),(R Z5110 u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2272,Z5842,Z2272,Z2272⟩,⟨Z3038,Z6704,Z3038,Z3038⟩⟩,⟨⟨Z671,(R Z4274 u84 84),Z671,Z671⟩,⟨(R Z1786 u39 39),Z5271,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u45 Z2398 45),Z6076,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3328,Z7054,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,Z7526,(R u65 Z128 65)⟩,⟨(R Z1119 u24 24),(R Z4679 u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1973 u104 104),(R Z5434 u86 86),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2602 113),Z6386,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3801,(R Z7747 u104 104),(R u1 Z408 1)⟩,⟨Z1390,Z4981,Z1390,Z1390⟩,⟨Z2193,(R Z5648 u120 120),Z2193,Z2193⟩,⟨Z2845,Z6580,Z2845,Z2845⟩⟩,⟨⟨Z561,Z4143,Z561,Z561⟩,⟨(R u93 Z1533 93),Z5160,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2299 45),Z5868,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6813,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4334 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1823,Z5302,Z1823,Z1823⟩,⟨(R u16 Z2453 16),(R Z6138 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3380,Z7202,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,Z7208,(R u1 Z5 1)⟩,⟨(R u16 Z781 16),(R (R Z4354 u86 86) u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1828,(R (R (R Z5307 u60 60) u120 120) u124 124),Z1828,Z1828⟩,⟨(R (R Z2483 u80 80) u104 104),Z6152,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z155,Z3635,(R Z7531 u104 104),Z155⟩,⟨(R Z1169 u24 24),(R Z4696 u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2016 103),(R Z5449 u86 86),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2613 113),Z6406,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z455,Z3823,Z7761,Z455⟩,⟨Z1396,Z5012,Z1396,Z1396⟩,⟨Z2206,(R (R Z5669 u60 60) u124 124),Z2206,Z2206⟩,⟨Z2854,Z6596,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z566 16),Z4167,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1566 29),Z5176,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2312 45),Z5935,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3182,Z6835,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,Z7313,(R u65 Z30 65)⟩,⟨Z894,(R (R Z4459 u60 60) u124 124),Z894,Z894⟩,⟨Z1848,(R Z5345 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2509 113),Z6212,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3674,Z7551,(R u1 Z195 1)⟩,⟨Z1311,(R Z4719 u120 120),Z1311,Z1311⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5504 u86 86) u120 120),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6440,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z496,Z3868,Z7833,Z496⟩,⟨Z1427,Z5050,Z1427,Z1427⟩,⟨Z2230,(R (R Z5758 u60 60) u124 124),Z2230,Z2230⟩,⟨Z2963,Z6640,Z2963,Z2963⟩⟩,⟨⟨(R u16 Z582 16),(R Z4196 u86 86),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z5204 u84 84) u120 120),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨Z2329,Z5996,Z2329,Z2329⟩,⟨Z3242,Z6887,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3503,Z7388,(R u65 Z63 65)⟩,⟨Z960,Z4566,Z960,Z960⟩,⟨(R Z1894 u39 39),(R (R (R Z5379 u60 60) u84 84) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2526 49),(R Z6264 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3722,Z7595,(R u72 Z275 72)⟩,⟨Z1341,(R Z4917 u120 120),Z1341,Z1341⟩,⟨Z2158,(R (R (R Z5578 u60 60) u87 87) u124 124),Z2158,Z2158⟩,⟨Z2743,Z6528,Z2743,Z2743⟩⟩,⟨⟨Z516,Z4052,Z516,Z516⟩,⟨(R u29 Z1477 29),Z5072,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2253,(R (R Z5804 u60 60) u124 124),Z2253,Z2253⟩,⟨Z2997,Z6678,Z2997,Z2997⟩⟩,⟨⟨(R Z613 u80 80),(R Z4240 u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1736,Z5242,Z1736,Z1736⟩,⟨(R u109 Z2361 109),Z6036,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u96 Z3306 96),Z6970,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,Z7515,(R u1 Z101 1)⟩,⟨Z1005,Z4615,Z1005,Z1005⟩,⟨Z1947,(R (R Z5408 u84 84) u120 120),Z1947,Z1947⟩,⟨(R u113 Z2558 113),Z6363,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3763,Z7722,(R u72 Z331 72)⟩,⟨Z1368,(R Z4947 u84 84),Z1368,Z1368⟩,⟨Z2179,(R Z5621 u120 120),Z2179,Z2179⟩,⟨(R (R Z2786 u86 86) u120 120),Z6556,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨Z544,(R (R Z4112 u60 60) u124 124),Z544,Z544⟩,⟨Z1500,Z5122,Z1500,Z1500⟩,⟨Z2281,(R (R Z5851 u60 60) u124 124),Z2281,Z2281⟩,⟨(R Z3047 u124 124),Z6793,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4291 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u103 Z1797 103),(R (R Z5282 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6088,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3339,(R Z7087 u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,Z7213,(R u1 Z18 1)⟩,⟨(R u16 (R Z799 u8 8) 16),(R Z4363 u86 86),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1832,Z5312,Z1832,Z1832⟩,⟨(R (R Z2487 u80 80) u104 104),Z6178,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R Z164 u8 8),Z3642,Z7536,(R Z164 u8 8)⟩,⟨(R u29 Z1255 29),Z4702,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5476 u86 86),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2617 113),Z6416,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z472,Z3830,(R Z7775 u104 104),Z472⟩,⟨Z1404,(R (R Z5018 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2212,Z5688,Z2212,Z2212⟩,⟨(R Z2865 u24 24),(R Z6608 u104 104),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4175 u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5184 u60 60) u124 124),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u109 Z2316 109),Z5962,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3202,Z6842,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z7317,Z35⟩,⟨Z906,Z4475,Z906,Z906⟩,⟨Z1858,(R Z5351 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2513 113),Z6222,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3691,Z7555,(R u65 Z226 65)⟩,⟨Z1321,(R (R Z4726 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u109 Z2116 109),(R Z5508 u86 86),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2682 49),Z6496,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z500,Z3876,Z7839,Z500⟩,⟨(R (R Z1439 u32 32) u60 60),(R Z5057 u84 84),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨Z2237,Z5774,Z2237,Z2237⟩,⟨(R Z2969 u60 60),Z6654,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z589,Z4213,Z589,Z589⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5209 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2333 45),Z6008,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3259,Z6948,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,Z7491,(R u65 Z67 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z4579 u60 60) u124 124),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5386 u84 84) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2530 49),Z6274,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3729,Z7618,(R u72 Z286 72)⟩,⟨Z1347,(R Z4922 u86 86),Z1347,Z1347⟩,⟨Z2162,(R (R (R Z5584 u60 60) u87 87) u124 124),Z2162,Z2162⟩,⟨Z2749,Z6536,Z2749,Z2749⟩⟩,⟨⟨Z524,(R Z4063 u86 86),Z524,Z524⟩,⟨(R u93 Z1486 93),(R (R Z5084 u84 84) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2263 u60 60),Z5810,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3015,Z6683,Z3015,Z3015⟩⟩,⟨⟨Z618,(R (R Z4244 u60 60) u124 124),Z618,Z618⟩,⟨Z1756,Z5248,Z1756,Z1756⟩,⟨(R u109 Z2365 109),Z6062,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3319,(R Z7011 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,Z7519,(R u65 Z115 65)⟩,⟨(R u29 Z1057 29),Z4655,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1956,(R (R (R (R Z5412 u60 60) u84 84) u120 120) u124 124),Z1956,Z1956⟩,⟨(R u49 Z2578 49),(R Z6371 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3774,Z7729,(R u103 Z344 103)⟩,⟨Z1376,(R Z4961 u86 86),Z1376,Z1376⟩,⟨Z2183,(R (R Z5635 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2796,Z6562,Z2796,Z2796⟩⟩,⟨⟨Z548,Z4124,Z548,Z548⟩,⟨(R u29 Z1508 29),Z5133,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2290,(R (R Z5860 u60 60) u124 124),Z2290,Z2290⟩,⟨Z3051,Z6800,Z3051,Z3051⟩⟩,⟨⟨Z724,(R (R (R Z4304 u60 60) u84 84) u124 124),Z724,Z724⟩,⟨(R u103 Z1810 103),(R (R Z5295 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6100,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3355,Z7091,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3428,Z7282,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4410 u60 60) u87 87) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1836,(R (R (R Z5323 u84 84) u86 86) u120 120),Z1836,Z1836⟩,⟨(R u49 Z2494 49),Z6194,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3649,(R Z7542 u104 104),(R u72 Z172 72)⟩,⟨(R u29 Z1267 29),Z4707,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5489 u86 86),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2650 u60 60),Z6424,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z483,Z3848,(R Z7803 u104 104),Z483⟩,⟨Z1409,(R (R Z5039 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2218,(R (R Z5699 u60 60) u124 124),Z2218,Z2218⟩,⟨(R u113 Z2921 113),(R Z6620 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z574,(R (R Z4180 u60 60) u124 124),Z574,Z574⟩,⟨(R u93 Z1592 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2320 109),Z5976,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3209,Z6851,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,Z7349,(R u1 Z39 1)⟩,⟨(R (R Z932 u84 84) u86 86),(R (R Z4502 u60 60) u124 124),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R Z1865 u104 104),(R Z5358 u84 84),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2517 113),Z6238,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z3708,Z7560,Z244⟩,⟨Z1328,Z4904,Z1328,Z1328⟩,⟨Z2136,(R Z5546 u87 87),Z2136,Z2136⟩,⟨(R u113 Z2719 113),Z6508,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z504,Z3880,Z7847,Z504⟩,⟨(R u96 Z1451 96),Z5061,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2241,(R (R (R Z5783 u60 60) u120 120) u124 124),Z2241,Z2241⟩,⟨Z2982,Z6662,Z2982,Z2982⟩⟩,⟨⟨Z599,Z4227,Z599,Z599⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5218 u86 86) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2337 45),Z6016,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3264,Z6952,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,Z7495,(R u65 Z71 65)⟩,⟨Z991,Z4595,Z991,Z991⟩,⟨Z1931,(R Z5397 u84 84),Z1931,Z1931⟩,⟨(R u113 Z2550 113),Z6292,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3737,Z7626,Z300⟩,⟨Z1353,Z4931,Z1353,Z1353⟩,⟨Z2170,(R (R Z5595 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2755,Z6542,Z2755,Z2755⟩⟩,⟨⟨Z534,Z4087,Z534,Z534⟩,⟨(R u93 Z1490 93),(R Z5093 u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2268 u60 60),(R (R Z5815 u60 60) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3023 u60 60),Z6690,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4253 u84 84) u86 86),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1762,(R (R Z5255 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u45 Z2386 45),(R Z6070 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,Z7029,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,(R Z7523 u104 104),(R u65 Z125 65)⟩,⟨(R Z1116 u24 24),(R (R Z4663 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1969,(R Z5417 u84 84),Z1969,Z1969⟩,⟨(R u49 Z2589 49),Z6380,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3797,(R Z7741 u104 104),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1384,(R (R (R Z4976 u60 60) u87 87) u124 124),Z1384,Z1384⟩,⟨Z2187,Z5645,Z2187,Z2187⟩,⟨(R (R Z2835 u87 87) u120 120),Z6574,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z558,(R Z4134 u87 87),Z558,Z558⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5151,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R Z2294 u124 124),(R Z5865 u120 120),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6807,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z750,(R Z4323 u86 86),Z750,Z750⟩,⟨Z1820,(R Z5299 u120 120),Z1820,Z1820⟩,⟨(R u16 Z2444 16),Z6130,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3373,Z7159,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,Z7309,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4447,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1840,(R (R (R (R Z5337 u60 60) u84 84) u87 87) u124 124),Z1840,Z1840⟩,⟨(R u49 Z2505 49),(R Z6204 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3654,Z7546,(R u72 Z180 72)⟩,⟨(R u93 Z1292 93),(R Z4714 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2044,(R (R (R Z5500 u60 60) u86 86) u124 124),Z2044,Z2044⟩,⟨(R Z2654 u60 60),Z6432,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z489,Z3856,(R Z7810 u104 104),Z489⟩,⟨Z1413,Z5045,Z1413,Z1413⟩,⟨Z2223,(R Z5703 u120 120),Z2223,Z2223⟩,⟨(R u113 Z2934 113),Z6632,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z578 16),Z4187,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u96 (R u88 Z1641 88) 96),(R Z5196 u84 84),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u109 Z2324 109),Z5988,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3233,Z6873,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,Z7382,(R u1 Z43 1)⟩,⟨Z943,Z4554,Z943,Z943⟩,⟨(R Z1869 u104 104),(R Z5375 u84 84),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2522,Z6254,Z2522,Z2522⟩⟩,⟨⟨Z264,Z3716,Z7583,Z264⟩,⟨Z1333,Z4909,Z1333,Z1333⟩,⟨Z2151,(R Z5557 u87 87),Z2151,Z2151⟩,⟨Z2736,Z6516,Z2736,Z2736⟩⟩,⟨⟨Z509,Z3884,Z509,Z509⟩,⟨(R u29 Z1471 29),Z5068,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2246,(R Z5798 u120 120),Z2246,Z2246⟩,⟨(R Z2993 u124 124),Z6672,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z606,Z4235,Z606,Z606⟩,⟨Z1730,(R Z5230 u87 87),Z1730,Z1730⟩,⟨(R u109 Z2357 109),Z6024,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3278,Z6956,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,Z7500,(R u1 Z91 1)⟩,⟨Z998,(R Z4608 u120 120),Z998,Z998⟩,⟨Z1940,(R Z5403 u84 84),Z1940,Z1940⟩,⟨(R u113 Z2554 113),Z6358,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3758,(R Z7706 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨Z1357,(R Z4940 u84 84),Z1357,Z1357⟩,⟨Z2175,Z5612,Z2175,Z2175⟩,⟨(R (R Z2782 u86 86) u120 120),Z6548,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨Z539,Z4103,Z539,Z539⟩,⟨(R u93 Z1494 93),(R (R Z5111 u87 87) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2273,(R (R Z5844 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3042,Z6708,Z3042,Z3042⟩⟩,⟨⟨(R u16 Z682 16),(R Z4276 u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1787 u39 39),Z5272,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u109 Z2409 109),Z6078,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3331,Z7082,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7527,(R u65 Z129 65)⟩,⟨(R Z1121 u24 24),(R (R Z4683 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1974 u104 104),(R Z5438 u86 86),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2603 113),Z6392,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3806,Z7748,(R u65 Z434 65)⟩,⟨Z1391,(R (R Z4988 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2196,(R (R Z5650 u60 60) u124 124),Z2196,Z2196⟩,⟨Z2846,Z6582,Z2846,Z2846⟩⟩,⟨⟨Z562,Z4151,Z562,Z562⟩,⟨(R u93 Z1536 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,Z6817,Z3158,Z3158⟩⟩,⟨⟨(R Z773 u80 80),(R Z4336 u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1824,(R Z5303 u120 120),Z1824,Z1824⟩,⟨(R u16 Z2454 16),Z6142,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3382,Z7204,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,Z7209,(R u1 Z6 1)⟩,⟨(R u16 Z784 16),(R (R Z4355 u86 86) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1829,(R Z5308 u120 120),Z1829,Z1829⟩,⟨(R Z2484 u80 80),Z6158,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z161,Z3637,Z7532,Z161⟩,⟨(R Z1170 u24 24),(R (R Z4698 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2020 103),(R Z5464 u86 86),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2614 113),Z6408,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z3826,(R Z7769 u104 104),Z459⟩,⟨Z1400,Z5014,Z1400,Z1400⟩,⟨Z2209,Z5675,Z2209,Z2209⟩,⟨Z2857,Z6600,Z2857,Z2857⟩⟩,⟨⟨Z567,Z4171,Z567,Z567⟩,⟨(R u29 Z1567 29),(R Z5179 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2313 109),Z5954,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,Z6838,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,Z7314,(R u65 Z31 65)⟩,⟨Z896,Z4463,Z896,Z896⟩,⟨Z1852,(R Z5346 u84 84),Z1852,Z1852⟩,⟨(R u113 Z2510 113),Z6214,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3675,Z7552,(R u1 Z201 1)⟩,⟨Z1315,(R (R Z4722 u60 60) u124 124),Z1315,Z1315⟩,⟨(R Z2056 u8 8),(R (R Z5505 u86 86) u120 120),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6444,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z497,Z3873,Z7834,Z497⟩,⟨(R Z1434 u32 32),(R (R (R Z5051 u60 60) u120 120) u124 124),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨Z2233,Z5759,Z2233,Z2233⟩,⟨Z2965,Z6642,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z583 16),(R Z4198 u87 87),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2330 45),(R Z6000 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3243,Z6903,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,Z7390,(R u65 Z64 65)⟩,⟨Z962,Z4567,Z962,Z962⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5380 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2527 49),Z6266,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3724,(R Z7606 u104 104),(R u72 Z277 72)⟩,⟨Z1343,(R (R Z4918 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2159,(R Z5579 u87 87),Z2159,Z2159⟩,⟨Z2744,Z6532,Z2744,Z2744⟩⟩,⟨⟨Z518,Z4056,Z518,Z518⟩,⟨(R u29 Z1483 29),(R Z5078 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2255,(R Z5807 u120 120),Z2255,Z2255⟩,⟨(R Z2998 u124 124),Z6680,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4241 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1749,(R Z5243 u120 120),Z1749,Z1749⟩,⟨(R u109 Z2362 109),Z6040,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3311 u120 120) u124 124),Z6987,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3577,Z7516,(R u1 Z102 1)⟩,⟨Z1009,Z4616,Z1009,Z1009⟩,⟨Z1948,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1948,Z1948⟩,⟨Z2575,Z6366,Z2575,Z2575⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3765,Z7724,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1369,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1369,Z1369⟩,⟨Z2180,(R (R Z5622 u60 60) u124 124),Z2180,Z2180⟩,⟨Z2787,Z6558,Z2787,Z2787⟩⟩,⟨⟨Z545,Z4115,Z545,Z545⟩,⟨(R u29 Z1505 29),(R Z5123 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2283,(R (R Z5854 u60 60) u124 124),Z2283,Z2283⟩,⟨(R Z3048 u124 124),Z6795,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4294 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z1798 103),Z5283,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u109 Z2420 109),Z6090,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3351,Z7088,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3422,Z7214,(R u65 Z19 65)⟩,⟨(R (R u16 (R Z802 u8 8) 16) u32 32),(R Z4364 u86 86),(R (R u16 (R Z802 u8 8) 16) u32 32),(R (R u16 (R Z802 u8 8) 16) u32 32)⟩,⟨Z1833,(R (R Z5317 u84 84) u86 86),Z1833,Z1833⟩,⟨(R u49 Z2490 49),Z6180,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z165,Z3644,(R Z7539 u104 104),Z165⟩,⟨(R u29 Z1260 29),Z4703,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z5478 u60 60) u86 86) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2628,(R Z6418 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z475,Z3842,Z7776,Z475⟩,⟨Z1406,Z5023,Z1406,Z1406⟩,⟨Z2213,Z5693,Z2213,Z2213⟩,⟨(R Z2866 u24 24),(R Z6610 u104 104),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4176 u120 120),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5186,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u109 Z2317 109),Z5964,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3206,(R Z6848 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3469,Z7318,(R u1 Z36 1)⟩,⟨Z907,Z4479,Z907,Z907⟩,⟨Z1859,(R Z5353 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2514 113),Z6224,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3694,Z7556,(R u65 Z227 65)⟩,⟨Z1322,(R (R Z4727 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R Z5516 u87 87),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2705,Z6498,Z2705,Z2705⟩⟩,⟨⟨Z501,Z3877,Z7844,Z501⟩,⟨(R u96 Z1440 96),(R Z5058 u86 86),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2238,(R (R Z5776 u60 60) u124 124),Z2238,Z2238⟩,⟨(R Z2970 u60 60),Z6656,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z593,Z4215,Z593,Z593⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5213 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2334 45),Z6010,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3260,Z6949,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3530,Z7492,(R u65 Z68 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z4580 u60 60) u124 124),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1924,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1924,Z1924⟩,⟨(R u49 Z2531 49),Z6282,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3732,Z7622,(R u72 Z288 72)⟩,⟨Z1348,Z4927,Z1348,Z1348⟩,⟨Z2164,(R (R (R Z5585 u60 60) u87 87) u124 124),Z2164,Z2164⟩,⟨Z2750,(R Z6538 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z528,Z4071,Z528,Z528⟩,⟨(R u93 Z1487 93),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2264,(R (R (R Z5811 u60 60) u120 120) u124 124),Z2264,Z2264⟩,⟨Z3018,Z6684,Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4247,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1759,Z5249,Z1759,Z1759⟩,⟨Z2382,Z6064,Z2382,Z2382⟩,⟨Z3320,(R Z7015 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3586,Z7520,(R u65 Z116 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z4659 u120 120),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1957,(R (R Z5413 u84 84) u120 120),Z1957,Z1957⟩,⟨(R u49 Z2579 49),(R Z6372 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3793,(R Z7733 u104 104),(R u72 Z380 72)⟩,⟨Z1380,(R (R (R Z4963 u60 60) u86 86) u124 124),Z1380,Z1380⟩,⟨Z2184,(R (R Z5640 u60 60) u124 124),Z2184,Z2184⟩,⟨(R Z2810 u39 39),Z6564,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z551,(R Z4126 u84 84),Z551,Z551⟩,⟨(R u29 Z1509 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2291 u124 124),(R (R Z5861 u60 60) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6801,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4306 u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1815,Z5296,Z1815,Z1815⟩,⟨(R u109 Z2424 109),Z6102,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3357,Z7092,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,Z7285,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4411 u60 60) u87 87) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R (R (R (R Z5324 u60 60) u84 84) u86 86) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2496 49),Z6196,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3651,(R Z7543 u104 104),(R u72 Z174 72)⟩,⟨(R u93 Z1281 93),(R (R (R Z4710 u60 60) u120 120) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2029 103),(R (R Z5490 u86 86) u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2651,Z6426,Z2651,Z2651⟩⟩,⟨⟨Z485,Z3850,(R Z7804 u104 104),Z485⟩,⟨Z1410,Z5042,Z1410,Z1410⟩,⟨Z2219,Z5700,Z2219,Z2219⟩,⟨(R u113 Z2927 113),(R Z6624 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z575,Z4183,Z575,Z575⟩,⟨(R u93 Z1595 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2321 109),Z5978,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,(R Z6857 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z7371 u104 104),(R u1 Z40 1)⟩,⟨(R Z933 u84 84),(R (R Z4503 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1866 u104 104),(R (R (R Z5360 u60 60) u84 84) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2518 113),Z6242,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3710,(R Z7580 u104 104),Z247⟩,⟨Z1329,(R Z4905 u84 84),Z1329,Z1329⟩,⟨Z2138,(R (R (R Z5548 u60 60) u87 87) u124 124),Z2138,Z2138⟩,⟨(R u113 Z2720 113),Z6510,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z506,Z3881,Z7848,Z506⟩,⟨(R (R Z1463 u84 84) u124 124),Z5063,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2242,(R (R Z5786 u60 60) u124 124),Z2242,Z2242⟩,⟨Z2989,Z6664,Z2989,Z2989⟩⟩,⟨⟨Z600,Z4229,Z600,Z600⟩,⟨Z1712,(R (R (R Z5219 u60 60) u86 86) u124 124),Z1712,Z1712⟩,⟨(R u45 Z2338 45),Z6018,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3266,Z6953,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z88,Z3538,Z7496,Z88⟩,⟨Z992,Z4599,Z992,Z992⟩,⟨Z1935,(R (R Z5399 u84 84) u120 120),Z1935,Z1935⟩,⟨(R u113 Z2551 113),Z6350,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z314,Z3738,Z7629,Z314⟩,⟨Z1354,Z4932,Z1354,Z1354⟩,⟨Z2171,Z5596,Z2171,Z2171⟩,⟨Z2768,Z6543,Z2768,Z2768⟩⟩,⟨⟨Z536,Z4099,Z536,Z536⟩,⟨(R u93 Z1491 93),(R Z5097 u86 86),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2269,Z5816,Z2269,Z2269⟩,⟨Z3025,Z6694,Z3025,Z3025⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4254 u84 84) u86 86),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1763,Z5256,Z1763,Z1763⟩,⟨(R u45 Z2394 45),(R Z6072 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3326,Z7030,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,Z7524,(R u65 Z126 65)⟩,⟨(R Z1117 u24 24),Z4667,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1971 u104 104),(R (R Z5426 u86 86) u87 87),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2590 49),Z6382,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3799,(R Z7742 u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1385,(R Z4977 u87 87),Z1385,Z1385⟩,⟨Z2188,Z5646,Z2188,Z2188⟩,⟨Z2841,Z6576,Z2841,Z2841⟩⟩,⟨⟨Z559,(R Z4135 u87 87),Z559,Z559⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5152,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u45 Z2297 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6811,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z767,(R Z4331 u86 86),Z767,Z767⟩,⟨Z1821,(R (R Z5300 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u16 Z2451 16),Z6131,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3375,Z7165,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,Z7310,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4451,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1842,(R (R Z5338 u84 84) u87 87),Z1842,Z1842⟩,⟨(R u113 Z2506 113),Z6206,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z182,Z3665,Z7548,Z182⟩,⟨Z1304,(R Z4715 u120 120),Z1304,Z1304⟩,⟨Z2047,(R Z5501 u86 86),Z2047,Z2047⟩,⟨(R (R Z2675 u120 120) u124 124),Z6434,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z491,Z3857,(R Z7811 u104 104),Z491⟩,⟨Z1415,Z5046,Z1415,Z1415⟩,⟨Z2224,(R (R Z5705 u60 60) u124 124),Z2224,Z2224⟩,⟨Z2942,Z6634,Z2942,Z2942⟩⟩,⟨⟨Z579,(R Z4190 u84 84),Z579,Z579⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5198 u84 84),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u109 Z2325 109),Z5990,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3234,Z6875,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z7383,(R u1 Z44 1)⟩,⟨Z944,Z4555,Z944,Z944⟩,⟨(R Z1870 u104 104),(R Z5376 u84 84),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2523 49),Z6256,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z265,Z3718,Z7584,Z265⟩,⟨Z1335,Z4911,Z1335,Z1335⟩,⟨Z2152,(R (R (R Z5569 u60 60) u87 87) u124 124),Z2152,Z2152⟩,⟨Z2737,Z6518,Z2737,Z2737⟩⟩,⟨⟨Z510,Z3885,Z510,Z510⟩,⟨(R u29 Z1472 29),(R Z5069 u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2247,(R (R Z5799 u60 60) u124 124),Z2247,Z2247⟩,⟨(R Z2994 u124 124),Z6674,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z607,Z4236,Z607,Z607⟩,⟨Z1733,(R (R (R Z5232 u60 60) u87 87) u124 124),Z1733,Z1733⟩,⟨(R u109 Z2358 109),Z6026,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3293,Z6957,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,Z7512,(R u1 Z92 1)⟩,⟨Z999,(R (R Z4611 u60 60) u124 124),Z999,Z999⟩,⟨Z1943,(R (R Z5404 u84 84) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2555 113),Z6360,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3759,(R Z7707 u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨Z1358,(R Z4942 u84 84),Z1358,Z1358⟩,⟨Z2176,(R (R Z5614 u60 60) u124 124),Z2176,Z2176⟩,⟨(R (R Z2783 u86 86) u120 120),Z6550,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z541,Z4104,Z541,Z541⟩,⟨(R u93 Z1495 93),(R (R (R Z5112 u60 60) u87 87) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2275,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2275,Z2275⟩,⟨Z3043,Z6712,Z3043,Z3043⟩⟩,⟨⟨Z696,(R Z4277 u84 84),Z696,Z696⟩,⟨(R Z1788 u39 39),(R (R Z5274 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6080,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3333,Z7084,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,Z7528,(R u65 Z130 65)⟩,⟨Z1160,Z4689,Z1160,Z1160⟩,⟨Z1975,(R (R Z5439 u86 86) u120 120),Z1975,Z1975⟩,⟨(R u113 Z2604 113),Z6396,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3811,Z7753,(R u65 Z440 65)⟩,⟨Z1392,Z4997,Z1392,Z1392⟩,⟨Z2197,(R (R Z5651 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2848,Z6584,Z2848,Z2848⟩⟩,⟨⟨Z563,Z4155,Z563,Z563⟩,⟨Z1553,Z5163,Z1553,Z1553⟩,⟨(R u45 Z2302 45),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3169,Z6832,Z3169,Z3169⟩⟩,⟨⟨(R Z774 u80 80),(R Z4343 u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1825,(R (R Z5304 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u16 Z2455 16),Z6146,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3384,Z7205,Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34409 ok34409)
