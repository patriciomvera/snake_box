import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s41085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 1130538757541249062) (lf 57349)) (node (lf 128105521160359) (lf 1135007172595253302) (lf 1062939679261065252) (lf 128105521160359)) (node (lf 98531217821735768159698950) (lf 8855355976573503766558) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 123157516910646) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 3359055) (lf 1130534362850115672) (lf 42334217805837)) (node (lf 1369155863667154988) (lf 8264843990133075312664) (lf 8707908145663846449220) (lf 1369155863667154988)) (node (lf 1974497) (lf 1135017068535447624) (lf 1974497) (lf 1974497)) (node (lf 16040943819) (lf 1135024762163740750) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532435) (lf 3473791) (lf 1062940778772611080) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 8265096191712208519192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1008900880974069804) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192107241) (lf 134150821412872) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12953313437) (lf 810742501865848876) (lf 107756703318030) (lf 12953313437)) (node (lf 16980091061) (lf 9371864809538799108124) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 8855446057362144362542) (lf 6241820749) (lf 6241820749)) (node (lf 1139548160517701820) (lf 1130512368053829652) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1204363) (lf 3506477) (lf 138005084799024) (lf 1204363)) (node (lf 1417261) (lf 13423370312) (lf 1062940778772693030) (lf 1417261)) (node (lf 57729259970569) (lf 9298239963929923944478) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 12885540928) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 3342681) (lf 1130537662727225452) (lf 12013707411)) (node (lf 64324987297813) (lf 7084324427007554584600) (lf 9003074076237361938520) (lf 64324987297813)) (node (lf 64327135043605) (lf 1144037461929738336) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127639757) (lf 131955757547606) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31337759301641) (lf 107212584894488) (lf 1098986069003108360) (lf 31337759301641)) (node (lf 106115288703145) (lf 7084261378811794538524) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287332377) (lf 138550008840236) (lf 53332287332377) (lf 53332287332377)) (node (lf 13724936101522781798484) (lf 138001057775628) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 319523) (lf 1144008871808360492) (lf 8707601874500905631764) (lf 319523)) (node (lf 12953575599) (lf 138548935098396) (lf 12953575599) (lf 12953575599)) (node (lf 6510338127) (lf 7896071253637961613364) (lf 6510338127) (lf 6510338127)) (node (lf 8389533793) (lf 828744803063103510) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 1130538758749208632) (lf 13221666949)) (node (lf 129754989961386) (lf 1597518) (lf 1071964470836232240) (lf 129754989961386)) (node (lf 15772262603) (lf 900815594260594734) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 139650862661696) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339626131) (lf 3342691) (lf 91262015356936) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 9371729699350954491928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 95669054717996) (lf 134704738771093) (lf 134704738771093)) (node (lf 1957999) (lf 10402881584) (lf 1957999) (lf 1957999))) (node (node (lf 14563877013) (lf 10469531676) (lf 107756703039500) (lf 14563877013)) (node (lf 94905178124558540946620442) (lf 6641611578635998052380) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622493337) (lf 9371765740242601426990) (lf 123709622493337) (lf 123709622493337)) (node (lf 69826975260759) (lf 85222083428366) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229469349) (lf 954858784151855150) (lf 747680004737122326) (lf 125906229469349)) (node (lf 565315) (lf 8264916051025648255006) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 8855392017465150701620) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 1107970730551590934) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 1130522267014070342) (lf 13356032135)) (node (lf 131404458746023) (lf 15033983072) (lf 1108015258624950320) (lf 131404458746023)) (node (lf 1062970472097464516) (lf 900819992307105846) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 128108608430249) (lf 116561923440716) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237015) (lf 3277173) (lf 747680004065902600) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 7822284261949826400280) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 47834326425623) (lf 8855301941074556616748) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372026984762366017710) (lf 8254783496) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10478164998020038606868) (lf 107214062026798) (lf 1062950674377408524) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 8264961085922410414108) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 7822338317239982850094) (lf 1810587) (lf 1810587)) (node (lf 1144050110474928310) (lf 130852286480398) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 96218610196615) (lf 900827139937992756) (lf 8560262110191096102934) (lf 96218610196615)) (node (lf 117111747322053) (lf 7084369466302363254814) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 105565330604086) (lf 1990885) (lf 1990885)) (node (lf 3195157) (lf 137999849750566) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 138001863180336) (lf 155655)) (node (lf 1044936279962468516) (lf 963875879145463872) (lf 7969822192339821985828) (lf 1044936279962468516)) (node (lf 1035937878814244998) (lf 1008893184392675358) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 139650191573046) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750411) (lf 3375445) (lf 1130538760896692312) (lf 25840603750411)) (node (lf 12282405043) (lf 7379409281792660979736) (lf 8560262136579375169606) (lf 12282405043)) (node (lf 5704933395) (lf 123156577386574) (lf 5704933395) (lf 5704933395)) (node (lf 1941613) (lf 16107044942) (lf 1941613) (lf 1941613))) (node (node (lf 118209782210711) (lf 92369177567256) (lf 118753161773064) (lf 118209782210711)) (node (lf 35737953558581) (lf 8265105198911463276568) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 116559775957036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507124990184) (lf 10401988620) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1581215) (lf 900827139401121836) (lf 1044943972181000206) (lf 1581215)) (node (lf 1564735) (lf 10469621788) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 131953073193006) (lf 6241755165) (lf 6241755165)) (node (lf 115457101795695841518534718) (lf 1044920335634071572) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1089541) (lf 3522863) (lf 1130511270958104632) (lf 1089541)) (node (lf 26941055082509) (lf 1080976068271767619) (lf 7969885243834116915238) (lf 26941055082509)) (node (lf 128106595147973) (lf 810742502201393196) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 116561118134336) (lf 7047274567) (lf 7047274567))) (node (node (lf 1220629) (lf 3473755) (lf 1130538762238869612) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 7895981166252251250712) (lf 9076861061328427384936) (lf 93091568025198314593222676)) (node (lf 102762974726246480931749908) (lf 16912810108) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104396091597) (lf 9372081014206750490710) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 48929945329673) (lf 10201096216) (lf 1071965570347876360) (lf 48929945329673)) (node (lf 7084382990303170461848) (lf 86871887822876) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 103971162662587912732344344) (lf 7379508373079091216430) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 134706483601589) (lf 138001997414412) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1368227) (lf 819750800632234030) (lf 972858889278455828) (lf 1368227)) (node (lf 12819292319) (lf 92369580572702) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 9298023803242437673012) (lf 8523604055) (lf 8523604055)) (node (lf 3162371) (lf 891797948437413910) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 1130522266879852612) (lf 1006706695)) (node (lf 26941189349415) (lf 14228414548) (lf 1071965570347876400) (lf 26941189349415)) (node (lf 42336231399437) (lf 963865989043896366) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 117661166649416) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235077) (lf 3260777) (lf 127550328258568) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 8264952076524132401176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 810742496161595436) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856700463) (lf 16844423176) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269787) (lf 774708756708950046) (lf 82466593488908) (lf 1269787)) (node (lf 1548443) (lf 783712102304301084) (lf 1548443) (lf 1548443)) (node (lf 1008925627905638552) (lf 8855301942174068244526) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 13798732086116386390102) (lf 137999849668622) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 125906229436549) (lf 1080959579020197934) (lf 8781397859094644441110) (lf 125906229436549)) (node (lf 1614019) (lf 7084333437505344225310) (lf 1614019) (lf 1614019)) (node (lf 1843421) (lf 117659824472116) (lf 1843421) (lf 1843421)) (node (lf 3260681) (lf 137999715532836) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205143286557491204) (lf 3211591) (lf 1130533262130511942) (lf 9740205143286557491204)) (node (lf 130854635823274) (lf 1135039060579942512) (lf 8560181064089500958776) (lf 130854635823274)) (node (lf 12322920488879339946054) (lf 900825489865244736) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1080992019110461640) (lf 9371954907919625748556) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 47830836387863) (lf 3277175) (lf 972859988789870600) (lf 47830836387863)) (node (lf 101717107859607) (lf 105563317338136) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 7822320301741961707564) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144045712696983726) (lf 107762541953032) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14832345237) (lf 109964250382408) (lf 1044953867785797644) (lf 14832345237)) (node (lf 8389140541) (lf 8265006121918684200988) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 1008901980485697582) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 138005219033102) (lf 1040507) (lf 1040507))) (node (node (lf 127004935774343) (lf 12080144436) (lf 9076770944255903072278) (lf 127004935774343)) (node (lf 125908377247941) (lf 8264961087021922041886) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 8265060179407863906358) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 891803996086911014) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 138003205521456) (lf 1138821)) (node (lf 3154485291) (lf 12886237248) (lf 7969885242734605287460) (lf 3154485291)) (node (lf 48933166964805) (lf 8265105202209998159902) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 7822338327135587500096) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863536647) (lf 3359063) (lf 1130534363923857512) (lf 43433863536647)) (node (lf 8929043885775664726162) (lf 9371657641756916432920) (lf 8707908146763358076998) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 14228455508) (lf 16309215443) (lf 16309215443)) (node (lf 62129722466349) (lf 117661971955796) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7896026205551489900690) (lf 774708756306296856) (lf 134148203610120) (lf 7896026205551489900690)) (node (lf 11511056563710617616408) (lf 9298167903037351002136) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9076798001593970114710) (lf 117659287601196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662547) (lf 85222217662476) (lf 16443662547) (lf 16443662547))) (node (node (lf 1581213) (lf 94568939372588) (lf 1098997064119549966) (lf 1581213)) (node (lf 8523358271) (lf 9371900838335818137628) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 7527091336166825705524) (lf 14832804045) (lf 14832804045)) (node (lf 1148555359906676926) (lf 1071941933398343700) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 1044936279022436408) (lf 4630585349)) (node (lf 59926403915789) (lf 13691805772) (lf 9003074048749571244070) (lf 59926403915789)) (node (lf 14564270277) (lf 963864889532268588) (lf 14564270277) (lf 14564270277)) (node (lf 7449927719) (lf 117660629778496) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004497941) (lf 3408225) (lf 1130538762373087342) (lf 29139004497941)) (node (lf 103916265447589) (lf 6715398552731947221016) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 6715398563727063498796) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104127590573) (lf 9372081019704308629600) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330573028832560988180) (lf 774708756574732316) (lf 1071975465952673800) (lf 10330573028832560988180)) (node (lf 864792845361676440) (lf 92369446354972) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 12691792317210304249880) (lf 7084369475098456277038) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 134705544077493) (lf 138004279394316) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10773132750418740527108) (lf 878307492130979886) (lf 8560181044298291658772) (lf 10773132750418740527108)) (node (lf 17114325151) (lf 11275583518) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 8265060178308352278580) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 1130522263792844822) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1130533261996294212) (lf 1543626759)) (node (lf 61026184060943) (lf 1144030862041055299) (lf 1062968266563715120) (lf 61026184060943)) (node (lf 12249052438445024641036) (lf 1135002774884286510) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13282160193960349040712) (lf 138551887888456) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136348821) (lf 3195245) (lf 738671705165299720) (lf 117110136348821)) (node (lf 31339772796951) (lf 7084369463003828371480) (lf 31339772796951) (lf 31339772796951)) (node (lf 9002984002601856041108) (lf 98967589650476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203907735787) (lf 137998641561608) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302683) (lf 107212987547678) (lf 891802890870751244) (lf 1302683)) (node (lf 1564827) (lf 95667980976156) (lf 1564827) (lf 1564827)) (node (lf 1007709) (lf 900815588220796974) (lf 1007709) (lf 1007709)) (node (lf 140204310421687) (lf 107762541953038) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526037914533249156) (lf 11677491246) (lf 972859988790083606) (lf 8412526037914533249156)) (node (lf 1613893) (lf 8264925058224903012382) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 9298167918430513791028) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 1130512369127571492) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188989885655097348) (lf 3342663) (lf 1130537660177088582) (lf 1188989885655097348)) (node (lf 62125695688749) (lf 17046986878) (lf 8560181070686570725444) (lf 62125695688749)) (node (lf 16174915785) (lf 1135012670488936512) (lf 16174915785) (lf 16174915785)) (node (lf 1080992019110232232) (lf 963886874261880910) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 47832447049751) (lf 3187075) (lf 891802890870751240) (lf 47832447049751)) (node (lf 135801968418983) (lf 109961363914776) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 918828887218683948) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856946225) (lf 118757658394632) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10551816850382935736334) (lf 1376419) (lf 747680004065902606) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 9371810766343270563868) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 8265096203806836424750) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 747682760227078164) (lf 2056427) (lf 2056427))) (node (node (lf 127005875298439) (lf 864791188510081078) (lf 747687701318516772) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 7896071241543333707806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 12214452278) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 1130531060959739942) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 138004547862576) (lf 1138823)) (node (lf 15772000427) (lf 1144021520621748288) (lf 8707836070477622345764) (lf 15772000427)) (node (lf 48933166964745) (lf 123155906297886) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 9298077853035035983936) (lf 15906676933) (lf 15906676933))) (node (node (lf 1543675923) (lf 3178841) (lf 1130538761970434152) (lf 1543675923)) (node (lf 31339638464533) (lf 1080956279747117080) (lf 9076861042636729712710) (lf 31339638464533)) (node (lf 48933972369477) (lf 1135024765116842070) (lf 48933972369477) (lf 48933972369477)) (node (lf 110016824881924623630434348) (lf 9372026969911710318676) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1253401) (lf 864774695835664408) (lf 891820483057057800) (lf 1253401)) (node (lf 101717107974313) (lf 9372080980121890029592) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348809) (lf 9298167914032467279916) (lf 53332287348809) (lf 53332287348809)) (node (lf 9224480056519836713138) (lf 137999849668620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1843393) (lf 11544059948) (lf 7969669061156398088212) (lf 1843393)) (node (lf 4228243487) (lf 123155772080156) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 100067638165556) (lf 14832738461) (lf 14832738461)) (node (lf 8523849793) (lf 738675561106538518) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 2483200005) (lf 3506485) (lf 1130533261190987832) (lf 2483200005)) (node (lf 130304812884133) (lf 117653516173379) (lf 891820483057057840) (lf 130304812884133)) (node (lf 1044953874296258756) (lf 1135001675372658732) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040927463) (lf 131954281152576) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980732527781374738436) (lf 3539297) (lf 118753161478152) (lf 83418980732527781374738436)) (node (lf 134702591025317) (lf 7822203197156533583896) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007239381) (lf 783720898397323308) (lf 134705007239381) (lf 134705007239381)) (node (lf 8855504637150434525356) (lf 139654889193596) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12416393367) (lf 900827138327379996) (lf 1071986461069115400) (lf 12416393367)) (node (lf 1007677) (lf 7895981168451274506268) (lf 1007677) (lf 1007677)) (node (lf 123709622509769) (lf 7896026214343152943150) (lf 123709622509769) (lf 123709622509769)) (node (lf 1103514964915290292) (lf 134150821412876) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99517413531813) (lf 900827139535339566) (lf 8781695095570539806740) (lf 99517413531813)) (node (lf 11806208975238779568176) (lf 7379472335485979164702) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 954862082686828596) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 1130533258909286422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 1130537660042870852) (lf 4764917767)) (node (lf 91276186993368266130636814) (lf 1135024764781297750) (lf 1071984262045827120) (lf 91276186993368266130636814)) (node (lf 130305886871749) (lf 1008905283852566580) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621357445551800392) (lf 13690847308) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7822230220957885309074) (lf 3285391) (lf 891794094777597960) (lf 7822230220957885309074)) (node (lf 65424633159703) (lf 8264961083723387158552) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 100067101294636) (lf 48934106587207) (lf 48934106587207)) (node (lf 140203907735727) (lf 91269867290632) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 33537050976269) (lf 13087522846) (lf 107756703318028) (lf 33537050976269)) (node (lf 2056371) (lf 8264952078723155656732) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 8855337970971087274030) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365782) (lf 118757658394638) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10847144907794593103878) (lf 1144009971319816227) (lf 1098960780235505686) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 810734799580200990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942115) (lf 139650057355316) (lf 942115) (lf 942115)) (node (lf 3244303) (lf 1071946881670430756) (lf 3244303) (lf 3244303)))) (node (node (node (lf 111062084173963) (lf 3440973) (lf 1130531064315183192) (lf 111062084173963)) (node (lf 11216124835161333678124) (lf 1144052856904466556) (lf 8560262135479863541828) (lf 11216124835161333678124)) (node (lf 1974477) (lf 963880282695057480) (lf 1974477) (lf 1974477)) (node (lf 7315742795) (lf 1144030862041055310) (lf 7315742795) (lf 7315742795))) (node (node (lf 100615582834835) (lf 3539325) (lf 1098968476816801800) (lf 100615582834835)) (node (lf 135801968320663) (lf 112160387203096) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 112161729380396) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584194665) (lf 129752774836232) (lf 7584194665) (lf 7584194665))) (node (node (lf 86441664369572064459407374) (lf 783720896249823267) (lf 1071939182068416526) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 8265060165114212745244) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 8265105211006091182126) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527037) (lf 1130504671472320532) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8486322021408760414342) (lf 1080963973643681827) (lf 882795691481890852) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 7896107270340352737310) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 8855401025763917086774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 1130534359494672422) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 101165472088112) (lf 155653)) (node (lf 128105521160357) (lf 1144014371850010678) (lf 1071946878650023972) (lf 128105521160357)) (node (lf 127008023044231) (lf 112160789856286) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 9371954895824997842998) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887652997285959254020) (lf 3408207) (lf 1098997066737025112) (lf 9887652997285959254020)) (node (lf 1466419) (lf 85772107743256) (lf 8781695121958818873412) (lf 1466419)) (node (lf 131956429390024) (lf 1144024267790205000) (lf 131956429390024) (lf 131956429390024)) (node (lf 16040943787) (lf 15033172046) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782145171) (lf 3506559) (lf 1098969576328445960) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 116558433779736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068439) (lf 1080958476085739564) (lf 135804653068439) (lf 135804653068439)) (node (lf 16175194349) (lf 138005084798984) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302681) (lf 810742495423397932) (lf 118753161773070) (lf 1302681)) (node (lf 12684992669) (lf 963856087936253980) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 123156980039726) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 972862741596012564) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3408175) (lf 135250333057072) (lf 1335443)) (node (lf 26941055131685) (lf 1135017070347386952) (lf 7969822193439333613606) (lf 26941055131685)) (node (lf 57730333745161) (lf 138549069316126) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 1144019866924728384) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 3359067) (lf 1108015258624950299) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 7379472332187444281368) (lf 9076861052532334362712) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632900) (lf 16107503728) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127639725) (lf 9298239994716249522262) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 48929945346057) (lf 954852741401444376) (lf 972886377069330440) (lf 48929945346057)) (node (lf 106115288703129) (lf 711654508266242076) (lf 106115288703129) (lf 106115288703129)) (node (lf 48933972287513) (lf 139649520484396) (lf 48933972287513) (lf 48933972287513)) (node (lf 13724904574675183108148) (lf 107762541953036) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 352291) (lf 1144021519279570988) (lf 6789149498030877360148) (lf 352291)) (node (lf 12953575583) (lf 139648446742556) (lf 12953575583) (lf 12953575583)) (node (lf 8523620447) (lf 8265006135112823734324) (lf 8523620447) (lf 8523620447)) (node (lf 8389533761) (lf 1130504671606538262) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 13221798021) (lf 3277113) (lf 891820488761327684) (lf 13221798021)) (node (lf 1062952877763674276) (lf 138549404860494) (lf 972886377069330480) (lf 1062952877763674276)) (node (lf 13758980235) (lf 918829992770109486) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 112163608428616) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108525670547) (lf 3178857) (lf 3221340168) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 7527082313574408159256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 6715425585324827770924) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856929871) (lf 138003205521435) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 119309428007061) (lf 13087506460) (lf 118753161494540) (lf 119309428007061)) (node (lf 1564861) (lf 6715398554930970476572) (lf 1564861) (lf 1564861)) (node (lf 119311307448473) (lf 7379562416274619760686) (lf 119311307448473) (lf 119311307448473)) (node (lf 69826975260727) (lf 85222217662478) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125905424130181) (lf 1008901980485435427) (lf 7305658333195195957270) (lf 125905424130181)) (node (lf 581699) (lf 8855211861385427648542) (lf 581699) (lf 581699)) (node (lf 15101321433) (lf 116560312827956) (lf 15101321433) (lf 15101321433)) (node (lf 3178761) (lf 1130538756467507222) (lf 3178761) (lf 3178761)))) (node (node (node (lf 108862792450183) (lf 3293509) (lf 1044943975603830854) (lf 108862792450183)) (node (lf 104465350082726) (lf 16107462768) (lf 7305793459875714990136) (lf 104465350082726)) (node (lf 43435743043599) (lf 963870387090407478) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789388457) (lf 117661435084876) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 17044108140563) (lf 3162487) (lf 82466593488904) (lf 17044108140563)) (node (lf 93696104730989123407757334) (lf 7896071238244798824472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 105564659515436) (lf 65426781003799) (lf 65426781003799)) (node (lf 1080995317913796782) (lf 16844718088) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10478164998020038606860) (lf 100066832859171) (lf 972885277557686284) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 100066027552796) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 8855355985369596788782) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 138004682096654) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 127005338443943) (lf 918841538447507508) (lf 8707836062781040951318) (lf 127005338443943)) (node (lf 125908377215173) (lf 7379517371482252951582) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 9298023804341949300790) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 1130504672680280102) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 108862053597232) (lf 548871)) (node (lf 127555698237606) (lf 1008911880586788928) (lf 8707691955289546227748) (lf 127555698237606)) (node (lf 8486466154191170060422) (lf 10603839518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 9372080996614564446262) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794827) (lf 3391829) (lf 1062977065811017832) (lf 43432789794827)) (node (lf 16308936883) (lf 711652309242986520) (lf 8707836089169320017990) (lf 16308936883)) (node (lf 14430150867) (lf 131952670539854) (lf 14430150867) (lf 14430150867)) (node (lf 68726792478797) (lf 1135039055815114830) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118209782145159) (lf 92369916723224) (lf 127550328537096) (lf 118209782145159)) (node (lf 31339772813337) (lf 8855401009271242670104) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 9298113870836938735660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1990771) (lf 16844439564) (lf 1990771) (lf 1990771))) (node (node (lf 1843359) (lf 918828887084204067) (lf 1044953867785797646) (lf 1843359)) (node (lf 4362592311) (lf 8265096193911231774748) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 9298239972726016966702) (lf 8389369885) (lf 8389369885)) (node (lf 1148555360443678942) (lf 1130531059751780372) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 872488965) (lf 3178801) (lf 891813891691561016) (lf 872488965)) (node (lf 59926672416805) (lf 1080976073842098252) (lf 8560181054193896308774) (lf 59926672416805)) (node (lf 14564270279) (lf 900814494748966956) (lf 14564270279) (lf 14564270279)) (node (lf 7047274535) (lf 9298113881832055013440) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944596496403) (lf 3539291) (lf 1099009161364930670) (lf 15944596496403)) (node (lf 101716973740197) (lf 8855211858086892765208) (lf 9076870070726705397868) (lf 101716973740197)) (node (lf 119311307530437) (lf 17047027838) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104396091565) (lf 131956428636256) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 48932092846101) (lf 13087473688) (lf 1098987168514752520) (lf 48932092846101)) (node (lf 864792845495992472) (lf 774711505353801756) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12691792317210438565912) (lf 7527082325669036064814) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 139104664461525) (lf 118757658394636) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1400995) (lf 864786790262095907) (lf 7969822183543728963604) (lf 1400995)) (node (lf 17114325175) (lf 954855490583167006) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 9371810779537410097204) (lf 6376054815) (lf 6376054815)) (node (lf 3187075) (lf 1130512368188047382) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 1044942876092203076) (lf 1543577607)) (node (lf 26941189349391) (lf 14227767363) (lf 1098987168514752560) (lf 26941189349391)) (node (lf 59929625468997) (lf 1008901985317683246) (lf 59929625468997) (lf 59929625468997)) (node (lf 15503777959) (lf 123158724870216) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136316053) (lf 3309929) (lf 129749619949576) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 8855247886883911794712) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 7822230229749414133804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438291503) (lf 10401988616) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 237595) (lf 878296495940796446) (lf 972859988789870604) (lf 237595)) (node (lf 2056381) (lf 7895990175650529263644) (lf 2056381) (lf 2056381)) (node (lf 1008925627905540248) (lf 105564793733166) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13798700558169410289718) (lf 10402267150) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6641602578041397330052) (lf 1080959575597277230) (lf 9076545764274534137878) (lf 6641602578041397330052)) (node (lf 1630403) (lf 7379481342685233922078) (lf 1630403) (lf 1630403)) (node (lf 1843417) (lf 9371909858729212428340) (lf 1843417) (lf 1843417)) (node (lf 3293449) (lf 828752501791981604) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188989884648439812) (lf 3227975) (lf 1071965573368102982) (lf 1188989884648439812)) (node (lf 130854635823270) (lf 16912769148) (lf 9002983986652628320312) (lf 130854635823270)) (node (lf 12322848423038629232654) (lf 1008911880922333248) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1080992019110461608) (lf 131955086458956) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 47832447000599) (lf 3309943) (lf 1062931982679457800) (lf 47832447000599)) (node (lf 135802102669479) (lf 9298023787849274884120) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 7896107278036934131756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 138001863180296) (lf 1974385) (lf 1974385))) (node (node (lf 990895282651873428) (lf 112161461657676) (lf 1062968266563715084) (lf 990895282651873428)) (node (lf 4094074925) (lf 8855301932278463594524) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 1080959575597367342) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 698140415546802196) (lf 2072827) (lf 2072827))) (node (node (lf 100617059360903) (lf 13087703092) (lf 8781695096670051434518) (lf 100617059360903)) (node (lf 125908377182341) (lf 100066161770526) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892547) (lf 112162400469046) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 1130512369261789222) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 127553751547952) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 12885450816) (lf 8707755005684329529380) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 8855401012569777553438) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 7896125303430559924288) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863667727) (lf 3408215) (lf 1099005862830047336) (lf 43433863667727)) (node (lf 1482805) (lf 819747501359153176) (lf 8781695123058330501190) (lf 1482805)) (node (lf 14430134419) (lf 1135023665605214292) (lf 14430134419) (lf 14430134419)) (node (lf 68726792233005) (lf 123159530176596) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026202252887867526) (lf 878296495538143256) (lf 135247849455624) (lf 7896026202252887867526)) (node (lf 1405154423445291032) (lf 131951596797976) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1777753) (lf 9298122878036193493036) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 137998775795724) (lf 16443662515) (lf 16443662515))) (node (node (lf 1843357) (lf 107213927071788) (lf 1108015258624950286) (lf 1843357)) (node (lf 4228309039) (lf 8855401011470265925660) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 819754093462863924) (lf 16980353237) (lf 16980353237)) (node (lf 9408965512754617893054) (lf 1130534358286712852) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 1130531062167699512) (lf 1409392645)) (node (lf 90673421238059478307651620) (lf 1135019269370642508) (lf 9076861025044543668262) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 1008900885806055468) (lf 15638012101) (lf 15638012101)) (node (lf 7986798663) (lf 9371909865326282195008) (lf 7986798663) (lf 7986798663))) (node (node (lf 46731190542357) (lf 3440993) (lf 1130538762775740532) (lf 46731190542357)) (node (lf 103916265447573) (lf 7084333434206809341976) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 7084333445201925619756) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104127393965) (lf 138554572243056) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893333) (lf 783712100156727324) (lf 1098997064119549960) (lf 10268893333)) (node (lf 516157) (lf 11275567132) (lf 516157) (lf 516157)) (node (lf 123709622509781) (lf 7379517380278345973806) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041812513980628) (lf 129752774836236) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10773348923200854310916) (lf 900815587817930787) (lf 8707836061681529323540) (lf 10773348923200854310916)) (node (lf 9371810785588483047582) (lf 6420241643651337650206) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321431) (lf 8855355988668131672116) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 1044920335768289302) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 1071964473856475204) (lf 2617368583)) (node (lf 25841409253391) (lf 14362632278) (lf 1071975465952673840) (lf 25841409253391)) (node (lf 12249124504285601153036) (lf 1144009974139043886) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1621357445551800420) (lf 139651399532616) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 117110136283269) (lf 3244397) (lf 747678904554258440) (lf 117110136283269)) (node (lf 31339772698647) (lf 7527091320773662916632) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 9297969755648862617644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192090799) (lf 85222217662472) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269907) (lf 954870333990141982) (lf 91262686642188) (lf 1269907)) (node (lf 2056383) (lf 9371729701549977747484) (lf 2056383) (lf 2056383)) (node (lf 1007711) (lf 7822320302841473335342) (lf 1007711) (lf 1007711)) (node (lf 140204310323415) (lf 138001863180302) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526040113556504708) (lf 13087653934) (lf 1044917583901753366) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 8855220868584682405918) (lf 46734412161093) (lf 46734412161093)) (node (lf 827427) (lf 9371954894725486215220) (lf 827427) (lf 827427)) (node (lf 3244301) (lf 972867689868099620) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006739467) (lf 3162443) (lf 1107994370387132486) (lf 1006739467)) (node (lf 62126769446959) (lf 17046683715) (lf 8707755023276515573828) (lf 62126769446959)) (node (lf 1679561) (lf 1144019869743693888) (lf 1679561) (lf 1679561)) (node (lf 1080992018976014504) (lf 1008922871206674510) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 84022336846697872777953286) (lf 3219847) (lf 972867685371379720) (lf 84022336846697872777953286)) (node (lf 135801968418967) (lf 9298059816646293913624) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415315) (lf 7822338316140471222316) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584211049) (lf 138003205521416) (lf 7584211049) (lf 7584211049))) (node (node (lf 10551960965571011592206) (lf 1597608) (lf 82466593488910) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 7822320292945868685340) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 8855392014166615818286) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 1130494775867523092) (lf 2072701) (lf 2072701))) (node (node (lf 6715398561535624495238) (lf 900827140072210486) (lf 6789149506826970382372) (lf 6715398561535624495238)) (node (lf 8412670170696942895236) (lf 8265006123018195828766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 1144014369366589494) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 1062940781927301158) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 130852286480432) (lf 1204359)) (node (lf 11745452171) (lf 963880284506996808) (lf 9003074047650059616292) (lf 11745452171)) (node (lf 57729259986953) (lf 9298167906335885885470) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 963875879145553984) (lf 15906676901) (lf 15906676901))) (node (node (lf 5570207763) (lf 3211609) (lf 1071986464089030764) (lf 5570207763)) (node (lf 64325255864357) (lf 11275534360) (lf 8707908156658962727000) (lf 64325255864357)) (node (lf 64327403610181) (lf 1080987067146436704) (lf 64327403610181) (lf 64327403610181)) (node (lf 110016824881924623227781164) (lf 138552693194836) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13745439023113) (lf 900827138058944536) (lf 972885277557686280) (lf 13745439023113)) (node (lf 101717107974297) (lf 756691609286066204) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348761) (lf 131952938975276) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007157) (lf 10402267148) (lf 2007157) (lf 2007157))) (node (node (lf 1008911880251736216) (lf 11543273516) (lf 8707538824106122330132) (lf 1008911880251736216)) (node (lf 8523341871) (lf 9371954881531346681884) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 9371765743541136310324) (lf 16980353181) (lf 16980353181)) (node (lf 8523751521) (lf 1130494776001740822) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 1071957876786708536) (lf 4630683653)) (node (lf 103365704237220) (lf 117660831105102) (lf 972885277557686320) (lf 103365704237220)) (node (lf 1663051) (lf 810743601713020974) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 9298239982621621616704) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840614172431630340) (lf 3162467) (lf 127550328242184) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 7895990173451506008088) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 7822203208151649861676) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298240007368015970476) (lf 10402881544) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14563877015) (lf 918841536836894748) (lf 1099008059235991560) (lf 14563877015)) (node (lf 516147) (lf 8264916049926136627228) (lf 516147) (lf 516147)) (node (lf 123709622509721) (lf 8264961095818015064110) (lf 123709622509721) (lf 123709622509721)) (node (lf 9298262528114529304756) (lf 138005084798988) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 95119098552453) (lf 918829986595848227) (lf 9076861015148939018260) (lf 95119098552453)) (node (lf 12953575609) (lf 7527046288075924013086) (lf 12953575609) (lf 12953575609)) (node (lf 17114587295) (lf 1008905279020580916) (lf 17114587295) (lf 17114587295)) (node (lf 3449251) (lf 1071941933532561430) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 1107993270875504708) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 15033172003) (lf 1099005860212703280) (lf 91277957943850287122169894)) (node (lf 14832738501) (lf 1080962877890625588) (lf 14832738501) (lf 14832738501)) (node (lf 1621357445551784008) (lf 1144026463994495052) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 972858889278226440) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 100065759117336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 864785691690139692) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203773485231) (lf 137999849668616) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129237020685) (lf 1134996726899245086) (lf 108856349163532) (lf 51129237020685)) (node (lf 1400987) (lf 8855247889082935050268) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 109962840309806) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 127553751547918) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10847144912192639614982) (lf 1144009973803499566) (lf 1107967979624464406) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 8264952079822667284510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 9372080995515052818484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293455) (lf 1098968479434702884) (lf 3293455) (lf 3293455)))) (node (node (node (lf 24740957888523) (lf 3457357) (lf 1062968269717995608) (lf 24740957888523)) (node (lf 1369155862660497452) (lf 7084252369413516525592) (lf 8707836088069808390212) (lf 1369155862660497452)) (node (lf 16175079625) (lf 1008916278968844360) (lf 16175079625) (lf 16175079625)) (node (lf 16040960235) (lf 1008923970718318670) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879239) (lf 3359103) (lf 91262686642184) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 963853888912998424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 9298077842039919706156) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129722695729) (lf 138004547862536) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14966579351) (lf 783720904101576748) (lf 90163174998030) (lf 14966579351)) (node (lf 16980123837) (lf 8855355975473992138780) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 8855401021365870575662) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703836) (lf 882790749048438804) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8486322024707295297670) (lf 12215148598) (lf 891802890870849572) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 109961766567966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 117659958689846) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 1098969578946330662) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 138001057775664) (lf 286725)) (node (lf 101166412513444) (lf 918841539252813888) (lf 1098968476816900132) (lf 101166412513444)) (node (lf 1035945575462789314) (lf 9298077834343338311710) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 131953610063926) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797112474035109892) (lf 3457359) (lf 1130537661385048152) (lf 9887797112474035109892)) (node (lf 3691421747) (lf 9371648634557661675544) (lf 8781713136357328388164) (lf 3691421747)) (node (lf 1728595) (lf 13691584588) (lf 1728595) (lf 1728595)) (node (lf 15772246187) (lf 1135030259721961550) (lf 15772246187) (lf 15772246187))) (node (node (lf 100615985488007) (lf 3539327) (lf 107756703318024) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 9298113859841822457880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 11543363628) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194345) (lf 135250333057032) (lf 16175194345) (lf 16175194345))) (node (node (lf 12953313433) (lf 878300894926897196) (lf 129749620228110) (lf 12953313433)) (node (lf 16980091053) (lf 1008892084881047580) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 9298167915131978907694) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 972858891627593748) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3457327) (lf 138005219033136) (lf 1597587)) (node (lf 26941055131661) (lf 1144024269602144328) (lf 7305793449980110340134) (lf 26941055131661)) (node (lf 13490512069) (lf 139648580960286) (lf 13490512069) (lf 13490512069)) (node (lf 7449944167) (lf 7896161332227578953792) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161207443) (lf 3391835) (lf 1108015261108060268) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 7527046284777389129752) (lf 9076870059731589120088) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 1135039058768003184) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104396091621) (lf 138552827412566) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 48932092846103) (lf 954870333587488792) (lf 1044943972181000200) (lf 48932092846103)) (node (lf 101716973658265) (lf 8264852999531353325596) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332287234073) (lf 6715425586424339398702) (lf 53332287234073) (lf 53332287234073)) (node (lf 139104664576213) (lf 138001863180300) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 417827) (lf 810743601377476654) (lf 8707610881700160389140) (lf 417827)) (node (lf 17114341567) (lf 774711505488019486) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 8855301945472603127860) (lf 6510338079) (lf 6510338079)) (node (lf 8389402689) (lf 882790749182656534) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 107763146588293) (lf 3359035) (lf 1130512371275055172) (lf 107763146588293)) (node (lf 129754989961380) (lf 139651063988302) (lf 1044943972181000240) (lf 129754989961380)) (node (lf 1053954476615417994) (lf 95668786544686) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 13422411848) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525703317) (lf 3211625) (lf 108856348885000) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 810731501045317656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 7084360466799689891884) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826572574799) (lf 138005084799003) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14564139161) (lf 1135014318951071772) (lf 127550328258572) (lf 14564139161)) (node (lf 1548467) (lf 7084333436405832597532) (lf 1548467) (lf 1548467)) (node (lf 1008925627905638600) (lf 864786791201767470) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69826975162423) (lf 90170355646478) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 99517413499013) (lf 1008913530592428078) (lf 7969741119849947774998) (lf 99517413499013)) (node (lf 614467) (lf 94568603549726) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 9371900851529957670964) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 747687708499165220) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852209159) (lf 3342661) (lf 1130531063107223622) (lf 40133852209159)) (node (lf 1071961176664260774) (lf 16107044931) (lf 7969876246530466807864) (lf 1071961176664260774)) (node (lf 52232104501263) (lf 1008906383364194358) (lf 52232104501263) (lf 52232104501263)) (node (lf 128108474212521) (lf 123158993305676) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 30238247673875) (lf 3211639) (lf 828744798566531080) (lf 30238247673875)) (node (lf 101717107957927) (lf 8265006119719660945432) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 9371810775139363586092) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144046262788374702) (lf 101165472088072) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 85837127663780156267462668) (lf 109962437656611) (lf 972886377069330444) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 7822284264148849655836) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 112161863598126) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 134150821412878) (lf 2056315) (lf 2056315))) (node (node (lf 100616656707719) (lf 1008905279020367907) (lf 8781623039076013375510) (lf 100616656707719)) (node (lf 117111478853765) (lf 7527091324072197799966) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 7896107283534492270646) (lf 1876131) (lf 1876131)) (node (lf 3162391) (lf 882796796832153638) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 138001997414448) (lf 77978150488493595035746308)) (node (lf 127555698237604) (lf 1080971125838446656) (lf 7305793448880598712356) (lf 127555698237604)) (node (lf 1035945575395639430) (lf 8855392005370522796062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 8855337980866691924032) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863536651) (lf 3424597) (lf 1130533264412213352) (lf 43433863536651)) (node (lf 12282388627) (lf 8264852997332330070040) (lf 8781623065464292442182) (lf 12282388627)) (node (lf 16309199059) (lf 1376334) (lf 16309199059) (lf 16309199059)) (node (lf 68727060930637) (lf 16912449614) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6715326495144419672198) (lf 92369177829400) (lf 129749620228104) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 117657945423896) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076770979996205891734) (lf 9371900847131911159852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913395) (lf 85222083428364) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286297) (lf 918828892922937388) (lf 1062968266563715086) (lf 1286297)) (node (lf 4362592303) (lf 8855392004271011168284) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 138550143057966) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443678910) (lf 1062934734143586324) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1130512370469748792) (lf 1409359877)) (node (lf 33538393350157) (lf 13691543628) (lf 8707836071577133973542) (lf 33538393350157)) (node (lf 15638012103) (lf 918828893258481708) (lf 15638012103) (lf 15638012103)) (node (lf 7986864231) (lf 8265105220901695832128) (lf 7986864231) (lf 7986864231))) (node (node (lf 29139004465171) (lf 3318163) (lf 1130537662861443182) (lf 29139004465171)) (node (lf 134702322573477) (lf 94568200896536) (lf 9076897092324469669996) (lf 134702322573477)) (node (lf 134704738771155) (lf 1144052855092527228) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507057627309) (lf 138553498501216) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 48932092846089) (lf 1144003925751349272) (lf 1044953867785797640) (lf 48932092846089)) (node (lf 833265998702641304) (lf 783718704608559132) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12691760790363645214744) (lf 810743595673223214) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139104664461493) (lf 138003205521420) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1466531) (lf 864786796906020910) (lf 7969876226739257507860) (lf 1466531)) (node (lf 12819226783) (lf 963862689837924382) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 109963242962996) (lf 8523604047) (lf 8523604047)) (node (lf 3195139) (lf 972859988789911574) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 1130531062973005892) (lf 2617319431)) (node (lf 26941189316623) (lf 14228676692) (lf 1107994367903711280) (lf 26941189316623)) (node (lf 59928551661581) (lf 1080959579355742254) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 131954818023496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626117) (lf 3342697) (lf 134148203331592) (lf 99516339626117)) (node (lf 1499191) (lf 98966247473176) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 8264952087519248678956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826438094895) (lf 16844439560) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 253979) (lf 783713199668355102) (lf 90163174998028) (lf 253979)) (node (lf 1564851) (lf 8264925057125391384604) (lf 1564851) (lf 1564851)) (node (lf 1008925627771322520) (lf 9371810776238875213870) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 113039213249465437307715638) (lf 16844718094) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 8412526040113757855906) (lf 1080971124630487086) (lf 828744798566744086) (lf 8412526040113757855906)) (node (lf 1663171) (lf 783713201815928862) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 8855446060660679245876) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 882795697320525860) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205143286557491204) (lf 3260743) (lf 1130534361642156102) (lf 9740205143286557491204)) (node (lf 1071961176664260774) (lf 16912449603) (lf 9076861034940148318264) (lf 1071961176664260774)) (node (lf 12322920488879339945998) (lf 1080969474960392256) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855486620552901755048) (lf 138552156323916) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 30238650327059) (lf 3342711) (lf 747687700647411720) (lf 30238650327059)) (node (lf 135802102669463) (lf 9371810764144247308312) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 8855337969871575646252) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856946281) (lf 108862053597192) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302559) (lf 131952670539811) (lf 1099008059235991564) (lf 1302559)) (node (lf 4094074909) (lf 105563585773596) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 11677581358) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 675621316220600340) (lf 2089211) (lf 2089211))) (node (node (lf 127005875364007) (lf 1135006073083625524) (lf 9003074039953478221846) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 7379562407478526738462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 963870381587415094) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 1130522264866586662) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 138004279394352) (lf 1335429)) (node (lf 11745468587) (lf 13087801408) (lf 9002902910864219226148) (lf 11745468587)) (node (lf 40136939708425) (lf 117658348077086) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 8265060184905422045248) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448981879698046982) (lf 3424599) (lf 1130537662458789992) (lf 9961448981879698046982)) (node (lf 29140480991253) (lf 963862689435271192) (lf 8781713137456840015942) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 1144030864859971668) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110016824881924623630630956) (lf 131955623329876) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7896026205551489900678) (lf 783715955561054232) (lf 891813885987192840) (lf 7896026205551489900678)) (node (lf 1405158271937331224) (lf 138548666662936) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 53332287348821) (lf 8855446056262632734764) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880275) (lf 90170355646476) (lf 16577880275) (lf 16577880275))) (node (node (lf 1581209) (lf 1080958476085649452) (lf 675621311187435540) (lf 1581209)) (node (lf 4228309023) (lf 117658213859356) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 8264961099116549947444) (lf 14832803997) (lf 14832803997)) (node (lf 8523849841) (lf 1098963531162615828) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 1062950677531951160) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 1144026463994478659) (lf 972878680487821360) (lf 90673421238059478307651596)) (node (lf 128107668906181) (lf 1080958479844114476) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 123158187999296) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801155093) (lf 3473761) (lf 3221323784) (lf 46732801155093)) (node (lf 134702859493557) (lf 7379481339386699038744) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470319253) (lf 7379481350381815316524) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298240007368016167116) (lf 139654083887216) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101715094462613) (lf 878297595318222876) (lf 1062977062656868360) (lf 101715094462613)) (node (lf 499763) (lf 6641602571436743295004) (lf 499763) (lf 499763)) (node (lf 119311441764553) (lf 819750794927980590) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513980596) (lf 130852286480396) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10773348927598900822020) (lf 900815593925050414) (lf 8781623037976501747732) (lf 10773348927598900822020)) (node (lf 1581121) (lf 6641602572536254922782) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 112162266251316) (lf 17114603743) (lf 17114603743)) (node (lf 3285391) (lf 1130531059885998102) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 1130534361507938372) (lf 4764852231)) (node (lf 34637770711055) (lf 14362001475) (lf 1098997064119550000) (lf 34637770711055)) (node (lf 100344827939107644646129676) (lf 819754099502661684) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282160193960349040712) (lf 1008918473160114252) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 81367081844744) (lf 6641530511650192507012)) (node (lf 65424767508519) (lf 819738700300075032) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 9371756731943835041836) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203907735783) (lf 137998775795720) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269899) (lf 10940039198) (lf 828753594659684364) (lf 1269899)) (node (lf 1466539) (lf 7084360458003596869660) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 7896107279136445759534) (lf 680011) (lf 680011)) (node (lf 140204310323383) (lf 108862053597198) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368103) (lf 1135002774548742190) (lf 1062931982679670806) (lf 1368103)) (node (lf 42336097181701) (lf 95668115193886) (lf 42336097181701) (lf 42336097181701)) (node (lf 843843) (lf 131953475846196) (lf 843843) (lf 843843)) (node (lf 3162383) (lf 1044925283906158628) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2885804043) (lf 3375437) (lf 1130538759688732742) (lf 2885804043)) (node (lf 62126769446957) (lf 17047249022) (lf 8781541999571487998020) (lf 62126769446957)) (node (lf 16175079629) (lf 918844286421270600) (lf 16175079629) (lf 16175079629)) (node (lf 1925227) (lf 1080980466318344270) (lf 1925227) (lf 1925227))) (node (node (lf 84023517438318590189256710) (lf 3375485) (lf 1062939679260966920) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 7822338305145354944536) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 8265060173910305767468) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856913457) (lf 127553751547912) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10551960982613777399830) (lf 139649252352126) (lf 828744798566531086) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 109961632350236) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 116559910174766) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389566573) (lf 85222083657748) (lf 8389566573) (lf 8389566573))) (node (node (lf 8486322024707362447522) (lf 107214598160438) (lf 8707610890496253411364) (lf 8486322024707362447522)) (node (lf 8412670172895966150788) (lf 105563719991326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 116560447045686) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 1130533259983028262) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 138004682096688) (lf 1335431)) (node (lf 15772016811) (lf 13423108168) (lf 9076861023945032040484) (lf 15772016811)) (node (lf 57730333745221) (lf 9371954882630858309662) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 1008911876090347584) (lf 16443547845) (lf 16443547845))) (node (node (lf 82814444134824463330082835) (lf 3277145) (lf 1130534364192292972) (lf 82814444134824463330082835)) (node (lf 64325255864341) (lf 6420241640352802766872) (lf 8781695132953935151192) (lf 64325255864341)) (node (lf 48933972254741) (lf 15033761888) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104396091627) (lf 139652204838996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 31337759301653) (lf 918841536568459288) (lf 1044942872669356040) (lf 31337759301653)) (node (lf 106115288719529) (lf 6420178592157042720796) (lf 106115288719529) (lf 106115288719529)) (node (lf 48934106505241) (lf 9298239971626505338924) (lf 48934106505241) (lf 48934106505241)) (node (lf 64329148440629) (lf 16844718092) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1335331) (lf 13087637548) (lf 738671705970737172) (lf 1335331)) (node (lf 8523341855) (lf 131951865233436) (lf 8523341855) (lf 8523341855)) (node (lf 9298167940976408625308) (lf 7527136372163099492404) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523751489) (lf 85222217875478) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 1130534360702631992) (lf 4630814725)) (node (lf 1062952877763674276) (lf 131948912164931) (lf 1044942872669356080) (lf 1062952877763674276)) (node (lf 5302231115) (lf 819750800967778350) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 9372026958916594040896) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190675) (lf 3195235) (lf 129749619933192) (lf 99516071190675)) (node (lf 103915996881045) (lf 8264925054926368129048) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771141) (lf 8264925065921484406828) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298226494919463764140) (lf 10402881548) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 119309428007063) (lf 954870333855924252) (lf 1108015258624950280) (lf 119309428007063)) (node (lf 1007679) (lf 8855211860285916020764) (lf 1007679) (lf 1007679)) (node (lf 119311441666201) (lf 8855256906177794457646) (lf 119311441666201) (lf 119311441666201)) (node (lf 1135041811574325428) (lf 135250333057036) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 125905692598437) (lf 918829986596020270) (lf 738672805482364950) (lf 125905692598437)) (node (lf 12953559225) (lf 7822194193255813709854) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 12080234548) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 1130534358420930582) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 1130538759554515012) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 15033720928) (lf 1108013059601662000) (lf 91277957943850287122169870)) (node (lf 15906480325) (lf 12080971828) (lf 15906480325) (lf 15906480325)) (node (lf 132506789404873) (lf 8265096220299510841420) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7822230220957683957892) (lf 3178869) (lf 1062930883167813640) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 7527136356769936703512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 7822284272944942678060) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773452463) (lf 3221446664) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478020865789331144716) (lf 94569275613228) (lf 135247849455628) (lf 10478020865789331144716)) (node (lf 2056363) (lf 98966515908636) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 9298059828740921819182) (lf 1810635) (lf 1810635)) (node (lf 1144050111280234678) (lf 138004279394318) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88859811120685952352403462) (lf 1144009971319988270) (lf 7969822184643240591382) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 8855247890182446678046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 864791189248278582) (lf 1892581) (lf 1892581)) (node (lf 3424531) (lf 1107975678689460260) (lf 3424531) (lf 3424531)))) (node (node (node (lf 42333143932939) (lf 3490125) (lf 1130533263338471512) (lf 42333143932939)) (node (lf 11216124835161333678124) (lf 7526974227183351070744) (lf 8781623064364780814404) (lf 11216124835161333678124)) (node (lf 1843401) (lf 1080973873006903368) (lf 1843401) (lf 1843401)) (node (lf 15906726091) (lf 1080981565829988430) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782161559) (lf 3383707) (lf 891803990382395400) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 10201186328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 9371864818334892130348) (lf 135804116164807) (lf 135804116164807)) (node (lf 7584194609) (lf 130852286480392) (lf 7584194609) (lf 7584194609))) (node (node (lf 999903581552459926) (lf 783720897659125804) (lf 972867685371379726) (lf 999903581552459926)) (node (lf 12685058221) (lf 112160655638556) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 117659421818926) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703804) (lf 1130511268542185492) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 101716168335525) (lf 12214362166) (lf 972867685371478052) (lf 101716168335525)) (node (lf 98531217785703672605851654) (lf 918821190637289502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 9371909859828724056118) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 1130537658029604902) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 107762541953072) (lf 90119)) (node (lf 127554691580068) (lf 105558351306816) (lf 1107975676205858852) (lf 127554691580068)) (node (lf 963880284776317062) (lf 963857187447881758) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 138550679928886) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797121270128132100) (lf 3539279) (lf 1108004265991782488) (lf 9887797121270128132100)) (node (lf 3691405331) (lf 7084261376612771282968) (lf 9076861041537218084932) (lf 3691405331)) (node (lf 5839167571) (lf 1135019267558703180) (lf 5839167571) (lf 5839167571)) (node (lf 9224444023324234301610) (lf 1144037459110920270) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118208171532423) (lf 11275624515) (lf 108856349163528) (lf 118208171532423)) (node (lf 1515577) (lf 9371900836136794882072) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 8855392013067104190508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175177961) (lf 138005219033096) (lf 16175177961) (lf 16175177961))) (node (node (lf 15100797081) (lf 878307491996762156) (lf 972886377069330446) (lf 15100797081)) (node (lf 16980091037) (lf 1080949679992717340) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 9371954891426951331886) (lf 8389369933) (lf 8389369933)) (node (lf 8523800687) (lf 1130522263658627092) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 882806692436803640) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 954875284275494988) (lf 7969876236634862157862) (lf 24741897609229)) (node (lf 119310502125765) (lf 783720904437121068) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986815079) (lf 8265096213702441074752) (lf 7986815079) (lf 7986815079))) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 1108015258960576620) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 7822194189957278826520) (lf 8781713156148537688168) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 1144046258022760560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057823917) (lf 139652339056726) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31337759285257) (lf 10939990040) (lf 1062958370958917640) (lf 31337759285257)) (node (lf 106115288604825) (lf 8855148809891132719132) (lf 106115288604825) (lf 106115288604825)) (node (lf 12691792317210438565960) (lf 7084360467899201519662) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664576181) (lf 108862053597196) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351843) (lf 878300895061114926) (lf 891794094777827348) (lf 1351843)) (node (lf 12819292335) (lf 783718704742776862) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 105565196386356) (lf 6376054863) (lf 6376054863)) (node (lf 7584096321) (lf 1130511268676403222) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1105927) (lf 3391803) (lf 972885282054144068) (lf 1105927)) (node (lf 1433647) (lf 1008922877850550356) (lf 1062958370958917680) (lf 1433647)) (node (lf 1679437) (lf 954858789789138990) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 116561655005256) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516071190661) (lf 3228009) (lf 118753161494536) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 7822230218754297856024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206549) (lf 7527082324569524437036) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826572574767) (lf 10401972232) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 972878684850667668) (lf 1144021518205829148) (lf 675621309442588684) (lf 972878684850667668)) (node (lf 1548459) (lf 7379481341585722294300) (lf 1548459) (lf 1548459)) (node (lf 8265118743802991411352) (lf 8265006131814288850990) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 69826975031351) (lf 91269867290638) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125906229502117) (lf 1080959575597105187) (lf 8707610882799672016918) (lf 125906229502117)) (node (lf 680003) (lf 9297933719155262193694) (lf 680003) (lf 680003)) (node (lf 15101305049) (lf 8265105214304626065460) (lf 15101305049) (lf 15101305049)) (node (lf 3227913) (lf 90170355744804) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188963496369373188) (lf 3162439) (lf 1062958374113345606) (lf 1188963496369373188)) (node (lf 130853629149350) (lf 16107724912) (lf 7969885253729721565240) (lf 130853629149350)) (node (lf 61028197523471) (lf 12215189558) (lf 61028197523471) (lf 61028197523471)) (node (lf 132506789159081) (lf 9298167931624653324364) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 30238650343447) (lf 3252619) (lf 891795194289242120) (lf 30238650343447)) (node (lf 105015777091751) (lf 8855301930079440338968) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 7527172396562072010796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144046262788341934) (lf 138001057775624) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12684861589) (lf 109962438402120) (lf 1062958370958917644) (lf 12684861589)) (node (lf 4362575901) (lf 7896071240443822080028) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 963865983540903982) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 135250333057038) (lf 1024123) (lf 1024123))) (node (node (lf 127005875314855) (lf 12080930868) (lf 9002983967960930648086) (lf 127005875314855)) (node (lf 125907571875973) (lf 7822239229252087496734) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 109963377180726) (lf 1925351) (lf 1925351)) (node (lf 3277079) (lf 1130511269750145062) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 118757658394672) (lf 1106053)) (node (lf 1400875) (lf 12885426211) (lf 7969876235535350530084) (lf 1400875)) (node (lf 1646665) (lf 116558836432926) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 109964048269376) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750407) (lf 3539285) (lf 1071984265065775208) (lf 25840603750407)) (node (lf 16308953267) (lf 86871619387416) (lf 9002983994349209714758) (lf 16308953267)) (node (lf 14295916691) (lf 1008922876038611028) (lf 14295916691) (lf 14295916691)) (node (lf 68727060930605) (lf 17046683726) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7895918115861830975622) (lf 107213659242520) (lf 130849266073608) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 123155503644696) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061472918) (lf 8855401020266358947884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896691) (lf 137998641561612) (lf 16577896691) (lf 16577896691))) (node (node (lf 12953297049) (lf 918841537910636588) (lf 1071975465952673806) (lf 12953297049)) (node (lf 4362592287) (lf 116558702215196) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 139649654702126) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443547838) (lf 1130533258775068692) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 1130522266074546232) (lf 2483101701)) (node (lf 59926672416781) (lf 13690830915) (lf 8781623047872106397734) (lf 59926672416781)) (node (lf 128107668906183) (lf 94569274916908) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927751) (lf 8855401031261475225664) (lf 7449927751) (lf 7449927751))) (node (node (lf 46731190509587) (lf 3375457) (lf 1108016360619688046) (lf 46731190509587)) (node (lf 134702322573461) (lf 9371720692151699734552) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 6641611587432091074604) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104127590605) (lf 139653010145376) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10330573011789929414664) (lf 92369916755996) (lf 1062968266563715080) (lf 10330573011789929414664)) (node (lf 864792845495894168) (lf 900812294920405020) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12691792317210438467608) (lf 98967723868206) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 139104664330421) (lf 127553751547916) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1351717) (lf 864786790463569966) (lf 8707745989688981749780) (lf 1351717)) (node (lf 17114325167) (lf 1080956280149770270) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 7822338320538517733428) (lf 6375989279) (lf 6375989279)) (node (lf 3219847) (lf 972859991139221526) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 1062957274601717828) (lf 4764803079)) (node (lf 61026184060967) (lf 1135023667417153620) (lf 1044953867785797680) (lf 61026184060967)) (node (lf 12249124504285601153092) (lf 11678318638) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1908841) (lf 9372026963314640552008) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670533) (lf 3178861) (lf 675621309442588680) (lf 117108525670533)) (node (lf 31339772796967) (lf 9297969744653746339864) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406036) (lf 8855247897879028072492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 110620845065368920025317422) (lf 85222083428360) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1286299) (lf 900806791724818462) (lf 828752495148040204) (lf 1286299)) (node (lf 1564843) (lf 8855220867485170778140) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 7527172397661583638574) (lf 778333) (lf 778333)) (node (lf 140204310421719) (lf 101165472088078) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412490009117514285188) (lf 11678277678) (lf 882787994900496406) (lf 8412490009117514285188)) (node (lf 1728707) (lf 7895990176750040891422) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 123157382692916) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 891802896575283236) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188989885655097350) (lf 3293511) (lf 1098987171132375110) (lf 1188989885655097350)) (node (lf 35737416622125) (lf 16913031292) (lf 7969885260326791331908) (lf 35737416622125)) (node (lf 15101173961) (lf 12886278208) (lf 15101173961) (lf 15101173961)) (node (lf 1049465172316979368) (lf 139651667968076) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 47830836371475) (lf 3449251) (lf 90163174998024) (lf 47830836371475)) (node (lf 100617327796375) (lf 7527172385566955733016) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 109962706092076) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584211053) (lf 138001997414408) (lf 7584211053) (lf 7584211053))) (node (node (lf 34636696838159) (lf 131954482937968) (lf 1108015258624950284) (lf 34636696838159)) (node (lf 8389107765) (lf 9298023790048298139676) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 7896161322331974303790) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 738675560972320788) (lf 2056435) (lf 2056435))) (node (node (lf 127005338427527) (lf 1144013272338382900) (lf 9076861016248450646038) (lf 127005338427527)) (node (lf 7822338331541218279556) (lf 864777995108745246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 1008906378532208694) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 1044926383417786406) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 129752774836272) (lf 1597573)) (node (lf 11611234443) (lf 1144019866924638272) (lf 8560262117887677497380) (lf 11611234443)) (node (lf 57730333745223) (lf 9371909846634584522782) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 112163071557696) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593105863866925062) (lf 3539287) (lf 1108013062084804712) (lf 9961593105863866925062)) (node (lf 64324987412517) (lf 1008898685709058072) (lf 9003074066341757288518) (lf 64324987412517)) (node (lf 1744981) (lf 14362673238) (lf 1744981) (lf 1744981)) (node (lf 110016382146554406048989228) (lf 9298239993616737894484) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551422750854) (lf 878297595049787416) (lf 972878680487821320) (lf 7896026205551422750854)) (node (lf 106115288719541) (lf 139648178307096) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 123156845821996) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577880243) (lf 91269867290636) (lf 16577880243) (lf 16577880243))) (node (node (lf 1843353) (lf 1080971124496269356) (lf 6789077440436839301140) (lf 1843353)) (node (lf 8523341879) (lf 9371909845535072895004) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 8855256909476329340980) (lf 16980353229) (lf 16980353229)) (node (lf 8523849825) (lf 1130538756333289492) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 1062950675384467512) (lf 4630618117)) (node (lf 90673421238057828838834188) (lf 1144026468625399884) (lf 1062950674377408560) (lf 90673421238057828838834188)) (node (lf 15638143177) (lf 11544100908) (lf 15638143177) (lf 15638143177)) (node (lf 6912794663) (lf 9371954901322555981888) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801187861) (lf 3514795) (lf 108856348868616) (lf 46732801187861)) (node (lf 101716973625493) (lf 783709903281045528) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237829) (lf 7527055302971760164908) (lf 121510599237829) (lf 121510599237829)) (node (lf 9298240007368016167084) (lf 9372081028500401651824) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 119307280507029) (lf 878300893853155356) (lf 1071984262045827080) (lf 119307280507029)) (node (lf 499755) (lf 7527046286976412385308) (lf 499755) (lf 499755)) (node (lf 119311441764505) (lf 7822239238048180518958) (lf 119311441764505) (lf 119311441764505)) (node (lf 1135041812513849524) (lf 138004682096652) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 88255274414894044026257412) (lf 900815587818102830) (lf 9002983966861419020308) (lf 88255274414894044026257412)) (node (lf 4362543153) (lf 7084324430306089467934) (lf 4362543153) (lf 4362543153)) (node (lf 17114587351) (lf 9298077846437966217268) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 1062934734277804054) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 1098986071620747332) (lf 2617434119)) (node (lf 61026049777679) (lf 14362894422) (lf 1062977062656868400) (lf 61026049777679)) (node (lf 13758980293) (lf 900818892795478068) (lf 13758980293) (lf 13758980293)) (node (lf 1621353597059760200) (lf 1080976068271784012) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822122132367603810436) (lf 3244399) (lf 828743699054886920) (lf 7822122132367603810436)) (node (lf 65424767508503) (lf 7822239225953552613400) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 7084369473998944649260) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 90170355646472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286173) (lf 10603749406) (lf 101158828245004) (lf 1286173)) (node (lf 1466523) (lf 810733700068573212) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 8265042160611307880494) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310192311) (lf 138001997414414) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10846928735012479320070) (lf 1135014320159031342) (lf 1071939182068629526) (lf 10846928735012479320070)) (node (lf 97926681115943860034904130) (lf 7084360459103108497438) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843811) (lf 138550545711156) (lf 843811) (lf 843811)) (node (lf 3211535) (lf 1062939682415673380) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13624500363) (lf 3391821) (lf 1044953871208480856) (lf 13624500363)) (node (lf 1369129474381430828) (lf 1144052854756982908) (lf 9002902928456405270596) (lf 1369129474381430828)) (node (lf 1843405) (lf 954873083440300104) (lf 1843405) (lf 1843405)) (node (lf 7449976939) (lf 14227767374) (lf 7449976939) (lf 7449976939))) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 1071946878649925640) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 7896125281440327368728) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 8855355984270085161004) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584210993) (lf 138004279394312) (lf 7584210993) (lf 7584210993))) (node (node (lf 10551960982613777399822) (lf 139651064332414) (lf 972859988789870606) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 7822338307344378200092) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 9371900848231422787630) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 828743703551475732) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486285992611741450374) (lf 963877534855512118) (lf 828752495148138532) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9371810767442782191646) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 8265105215404137693238) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 1071947981182058534) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 134150821412912) (lf 1597575)) (node (lf 8633859947400709554314) (lf 13422362691) (lf 972868784883105830) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 131951999451166) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 1080969471202017344) (lf 16443547813) (lf 16443547813))) (node (node (lf 10134659219) (lf 3293529) (lf 1099008061853302892) (lf 10134659219)) (node (lf 33538661720085) (lf 6641602569237720039448) (lf 8781713147352444665944) (lf 33538661720085)) (node (lf 64327403610133) (lf 1135030262674980960) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057873069) (lf 123159664394326) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 48929945346069) (lf 83568118751256) (lf 1062957271447273480) (lf 48929945346069)) (node (lf 101717107875993) (lf 6715326497336932417564) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287332425) (lf 9372026947921477763116) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329169461) (lf 101165472088076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 303139) (lf 1135014320024813612) (lf 7231862348601457147924) (lf 303139)) (node (lf 12953575607) (lf 9298239962830412316700) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 864790089736650804) (lf 6510338135) (lf 6510338135)) (node (lf 8523620417) (lf 137998776008726) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 1130537659237564472) (lf 11074183301)) (node (lf 129753983303844) (lf 639043) (lf 1062957271447273520) (lf 129753983303844)) (node (lf 99740291179273090748661770) (lf 864786797241565230) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257831) (lf 138551351017536) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235091) (lf 3309923) (lf 90162369511432) (lf 117108257235091)) (node (lf 134702322458773) (lf 95667712540696) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 8855220876281263800364) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298240007367613317292) (lf 137998641618964) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12416393365) (lf 10940022812) (lf 1099009158747635720) (lf 12416393365)) (node (lf 417835) (lf 94568469331996) (lf 417835) (lf 417835)) (node (lf 123709622493385) (lf 100067235512366) (lf 123709622493385) (lf 123709622493385)) (node (lf 2023543) (lf 138005219033100) (lf 2023543) (lf 2023543))) (node (node (lf 99517145063557) (lf 918841538044854318) (lf 7969732112650693017622) (lf 99517145063557)) (node (lf 106115624304824) (lf 7895981169550786134046) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510338137) (lf 8265096207105371308084) (lf 6510338137) (lf 6510338137)) (node (lf 3514795) (lf 1098963531296833558) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 972886381565771846) (lf 13355901063)) (node (lf 131403384971431) (lf 15033172035) (lf 1071986461069115440) (lf 131403384971431)) (node (lf 130306960629957) (lf 864791195288076342) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404841) (lf 8855392030659290234956) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7822230220957885309060) (lf 3195253) (lf 1071938082556772360) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 864774696573861912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 7896071249239915102252) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144046262788374758) (lf 10402267144) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10478164980977407000588) (lf 94569274826796) (lf 972878680487821324) (lf 10478164980977407000588)) (node (lf 2056347) (lf 9371756723147742019612) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 9371846805035894243374) (lf 2056413) (lf 2056413)) (node (lf 1112522164304265398) (lf 129752774836238) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100617059377319) (lf 1144021519413788718) (lf 8560181045397803286550) (lf 100617059377319)) (node (lf 97926681115943859833552900) (lf 98966650126366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 8265006136212335362102) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 91269867372582) (lf 3178773) (lf 3178773)))) (node (node (node (lf 42333143932933) (lf 3539277) (lf 1071975468972752984) (lf 42333143932933)) (node (lf 1369155863667154990) (lf 7895909108658213191704) (lf 9002983993249698086980) (lf 1369155863667154990)) (node (lf 1974473) (lf 13423149128) (lf 1974473) (lf 1974473)) (node (lf 15906726059) (lf 14362001486) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488019) (lf 3408255) (lf 972868784883023880) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 1143997876692172824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 963864884029276204) (lf 118211661586583) (lf 118211661586583)) (node (lf 7584161841) (lf 138004682096648) (lf 7584161841) (lf 7584161841))) (node (node (lf 1302685) (lf 878297596391964716) (lf 972868784883023886) (lf 1302685)) (node (lf 12685058205) (lf 9298077833243826683932) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 9371909855430677545006) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054572732) (lf 891797948303196180) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 128104447402149) (lf 13087719478) (lf 1044925280483147812) (lf 128104447402149)) (node (lf 98531217821732469624815622) (lf 8265060166213724373022) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 8855446061760190873654) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 1107976778201088038) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p41085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1394437874d115a23aa0fcc1a903f150ae47888e2a85318f421486130cdd509e15d8738a74f068402680718c6a4e9a037c67b0d710006037800100e150962148668a8470bac0fc5421878200c41ee541f8cf61b8aa0ec1352665506e38086390dc550663c38caaa82f088435c54158dd6500aa00c3c92801504e3f687f8a82308741b05393a7262172a07c0310a1d50360d0863505b2076aa00c0412801502e0d0863703b54d1631f9344a813155c452940791ee501645885c0a8070edc13f5401886a0fca9ffc24d03b14ff61e181a10c6e076c1ff82cd09ae1d7a9fdc86f27e207629ecc3c30c66136c1ff53c7a7b22062420c2d3053a21049e353f9801e007c30e84bd07e54fde007801b02824fd625f80d6a7e74bac43453f1915a205a9f5c86f27d619429f7c5fd0cad4fb62f786e8a7d722b446553e98cae0ff49bc88c2a7cf093c0ec450f8782182424d83dc8a1b14342b1850ea7cb018498253e38a6e4f86245850aa7bf1c3c30e85f8a7bb12741ee48bb879222ea9edc2d9278d4f6642788cd0ca54ed631984e507fd05ee0bd93b4a7af4f0c02793d5919601b4181c8ad0f950c06180834d06054f4e308866ea6db067c9b653c783424f1a9e8c8130fb3239c3ec53cf89f2102a9e6c013001e04329e5c00f021d4f260d081d9272e01b29e3c62b00ae076a202c3cb08094f1607b8815059723643f342c785960d1416352e980c24ba2650c4f708091d262ed8749117a23cc4724c9f8866184c334473d8e7a1e943cf8cac8e7b327c3cc8ca0822b157c2ac83ab0f1d044608a801b02211cde04f80d48d7f1cf42f087368d771afc2ef86ba903f236c40f53c38c52195a9e0c21104b94efe31081d2a77b12cc2ba53bb8e1e1cd29dcc3a705f54ede2fb8026a76b027c08753b3909e23320d9c19f006a08c40d953b1813e036a3b0c70f0e711d763ae85e90ec124160d481fb8c9207ea426c90506822164426483f91de20fa9d7c75b0eb20be428453ad85da14229d5c48d0e31237e47988dea75306ac10b8026a70f013c9c353a785aa076a9d2c63707fb0f0c1fe53a38786016c1ff53a1809a016c89548e191b223829cfc28906c14e761a4835b04754e6e02080d6a73306a432285f8a4570134027922aa72f1b9c3e1539580d62016402939391e61f129c8c8c7105f239c417538f8caa4e360ec938b8dce230a9c4c8f110554e1e1e183fd270b01ac9c1c86711e21f0a9c0c21504c52236477888ca6ff17e43b787150ae94df621a8668a6f718e433541b7833e4b940db43db87820f6a9bcc8f110cd4dde0cf81b2a6eb098c37153738c7219a29b7c76f26dd4dc6371821506c14dbe3888574a6db0a64301803903694dae300841d0cad2106189880f11e221029b4c72f0efd4d9e04f80d6a6cb10f42bd84508f2316ec1d88790a6c71db42db87570f1d4d863c682eb04d54d7e0a6839501ce05d29aec14d0732024c0bb535b8e561c942fc53598eda0e943c8535789d61eee3dd87faa6ab1e5475747818b2e1e029a9c76b0efe1e0438786170bf1036606c801301bd4d4602083ee8117022c9a7c7c50f5f00343d787aca69b1a04222440d80be10323f4c8ef0fd110361e585050c8e10329a5c3af0f254d2630983eca68f18540ff866ca68b06a4174820103f14d0e37a93418c4a196299fc60303654cf61e5931aa6770eac3c653398982152298cc4f70815130e25884c30ae9002e005800126314cde1478360a66b0a2417e489d8082132406d47b58042043a296c7b5113a14b2999c09f02251e4e3b68792a6632324421c8d91085101e1e58406a65f0f240d38043004d4cb62458574a65710a498e47e191e61f82994cf631ec215d2993d32311894c96310804307e1218e4568862a64723cc40253218e1e1d7a203c4f90856101a98fc42d263b18f4989531b89f210ac205480d813e00fc15f80da8f731ee4406407982aa01e298cc6010cae4b6c1ee531791b2227298ac3cb080d4c4e1e58408a60b0f2c98252fd87420efa3fbd2fd0fed4c46235930f8f7a1ff2986c5b726171db43c853098cf61b7a983c76d03f619143248792a60b192c20453038c9207e2980c1a903f54bfe04f810ca5fb23f445740c9819e030c01340bf817e032401352fb842a09a297cc59109994bde1e5840ca5eb0f2c325840ca5e706a432581faa5e3217c3e9c8e70fa5220647e88808fc723643f148d391ce234a977c70f0e654bb63b58780a5d723cc42e52e98c9607e2973c8af112323f444848858fda22c23dec7bd1109207647b881c8f771eec44a52e590c622b440552e38b2e1182970c379259d4b7e42e88f311354b7641b88ef0fdd1e363b6878ca5b7217447988c4a5b3085413246738c7619a2338c6710bba19ca96bc5e90bde1b7a96ac5dd0bbe1b7a969c6410eb54b460d581ad06c14b3e10a8240a59b214c3f6c8f70fd94b2e0dc837d047520d647b8834a5930f341e78574a58f121c27552c585124b0e10a837d06c14b060a5858b02c122ee30e83f290af200c373c8f1101d1b9637285e70dcd1f063e0885690531f0441447ab8f5622ec2ed482591b6209295fc48b099d4af642892bb91fa1fda3ffc8b70ffd23ee47e88faa5730df411e52b78bb6230c47888baa56b16842d28c0a8f7f1efc3f952b3829615fc1b38160a56305342d2838f02e94abe343835b0ae9) (ReplayFast.packedGroup 6 0x4b5e96b8758a7bf4b549b953d7859a1d8a9e4c09727a207629dac87110320762476c8ed03b94ebe3f1800ca71f192c205538d8c7a102a9bec0890f5d4da602d93fc814b4b2405253618c924eba99fc04d27914c1e20d93d6a55f0eac9b048fd8c564e3a47bc5fd291123ce315938c91e318aca4c48ef8c5652da474c62f27f51d3602c874c91cf06a498348db8ee24aba46cc05d2981037e09f80de9183105ca4b48bf8092527245bc6f1287d22b602693fe82f704cc0bd48ab87924f7a454c3c32769229e0cf933e914b1dac9b4487d8c264df20b0c14b02c105c60a6817082ef05340bb47778ece1dda0d8c19f036106d60cf81b482c7052c0b14165829605920aec14b02b9057e0a5815e87af0f041eb43d987820f621efc3c107bd05e60a6817882eb05340ba4173829a05ca0eec1a103b9075e0d081d687ff0f0c1ff41d9834207623c4c7690f110fee1e183fa88030f0c2004859883a5322400c85910011fd642c87f4909f22dc43e47cd909e1f323dbc8ad0f6d227e456889e90df22b443747db915a1f6a43dc8db10f50276477809c906f23bc41b481b91ee206a3d9c8f70f6521de47b8876908f23f4423483b91fa20ea451c8d911d1084e47382128fa323cc3e8443f91e210fa3d4c8f10f51176e46085da90e722fc2ed45579156155a425c8a70aad21264548556908f228c2ab481b914a155a21fc873087d0d0642583408fbb21241a047b3908e0d02109c81b042502763ee809c801b1ecc00647b18f6200323d4c7a900191ede3db800ca96b190c202546980aa51a2a05c05b281550ce20c9432a77f069c9df53ab8ede4eaa0d9c60703654e9602d93a4a69b0f349a647818ed61e029aec5af26b94d461e49350880f017c203534987924d2299ec05f26794d1e31f9346814f054c05347198ede1c6210fc1ab043d1e2e3b6878a8f1f1db43c741f7835207da0fac1a903e911161e6844482d7053c0b541d3834e074a0e8c1a703a107360d381cc839f069c0e741f3835207ca1f7c3c907dd0fd61e483f48d0f1dc4343477f8ed61dfa3bec76b0ef91dee3b5877a88170f2c2054291835a0a4224ac3cf0929072e0d381ca82fb05440be47838ed61e0a1f8c3c907e10fb61e483eca607017498145058c8e14129a2c05d26894d8e1d593628f231db43c852f380c24bca992c3c926494f761aa834f05f94cc6245850691c70a4c39b4895883a2252122c2ed2641076e31581a1296a076a11fc23f068e09123d6c41d27b9176646288c311e623c43d688e3001a17643a54315876e1bfc18a93310cb5532601d93dca98f190c98954c58cf61ad2962c3a725891fce3f98341116e212aa60c09f2981530e14980da9033213c40c54c185f2044a9c6c1a12686093c9c6538f8342093c37a938ea7174e2c32a54bf90de22b4a5ec8cb29771bfc32a54b98cf617e244ac03b26d64b6c9ee44eb8aae225427554b780e252d69c58656a60706a417c930281bf0acc0b380de90cf219c47887c300d1508e0d49422a9671bcc3294ca18c8e3282a58c0612625222e47b888aa7bb0f0430093dca95f04b43e552cda59a0ee2a51c3c329454ef632482eb264102969b78575014a1252262c4c527790f761e083dca95b06840ed5449834218aca2453fb834251a412b93faa957048400041fb80ba06a417c81faa953213c3e68000a5d306a497454a7805a5296094806ca94713741ff53e783424f9aa50c4bd0a99225644a88ef114d527e2139312a5d30ba4974549d8c564ffaa4dc6010c4a1bd432a5407a80e222a3e5c8cb115a1f2c00054998dfe1962a4bc5ff2785508e3249422a92b19f42ba531b8796192c98d54939196524645687cb00d54bd603092f4a91f1e1c75a548d8eea3aca9d9c7cd27661952a45d3b30f99522637d8654a90f4e4c03654858132047c07b54378a0250daa41c7cb04f622b441853cf80be4f3a257c4af0ae9520631e840987961022282c3cb00be1414205547f8d161c82a3ec591099d10262078408a8f7147c58148d191e623423eac8f10fa9235e47388d6a87f08bc302844d287d4f16027811b01324f12a3cd38904f54f1616c84e5278a502aa26c1a1289950063099400901f203c47887c300cd500625f9400908b23f442283408fcf1f9c46c87c8a82b091ca0a54258c7a5092a3bc1a1049a00049cb81d6a8eb026408f9473893a00ec05d54718eea33ea9ffc1a127fd51be3878758a8db183c33d87010d7151ae0c9854ca8d318bc23383fca8cf024c9c354658bde1b8aa31c1a925d123b69e8809689ab1d2c476881889a313442ad84d48ba317443a5544580b65112a30c3790475517e31d932087e70f241f9545d87fa516e04b94598fb221aaa2bc5df0dc5515631d866aa8a715ac2b28506a8a30d54131544f8cd617e410e86d304d151360ec827f27134e24407544b868e098a3f2c8f10fc9512616981daa88f04e4176832ea88b4f649f88070a88704cc97f4071834201c2a20c24f18a5217642e849d11e6226c298543f8cee1a5aa1ec2bb01b150ee04c80f6a79f18f41e5842f279d50e62f585ed004d4fc69f8886ea84b184ca12543789fa15d298cc3cb0c7610bc98c543591e621742875433809e4f62a18c71306c10bde17882f706c150be380941e86230edc188542d885219b2476c84f11d922f647988bd0bb51d3631983c3276a)) (q (ReplayFast.packedGroup 6 0x7d4a3181f904c2097c94c801b001e0174ac891ef243a563c1b082ab052217840e842e7a4da44f437592ab0c8a012485490a505d20b9c17291ef2b1a091c12f81eb06c25654014959b243a010c01f916f250e46ec03983c10842180404c806b0f8a0c0c3d788cb0bae1952acdc029227a180cac892992626103c03587c526465666a9a916eab2b49b489e80492b1e4a64989840f2b2a4874017959780d6548e1819522ab2b44f4158916f0396552ca41c2212905564e417827aab1f44f40249591243a0ac48b781cb0442563aac8c62908365642ac6c2e923de0b9417392ab0c8a44f402481f70032003c0309299083618a4ac6921d2b2300bc3019576ab1b42a4852958d044245bcac7c629227a106c01580732a961f143e183030fa24de44658087294650fc32a844725464a1c2fd843107e156360e581cf0562177c10f8360ab171a0c10f54b1881e106ca589298ab1300c403655838dd61962abfc5ef0bbe1ce2ab9c6030c4a1bd4a929534aa9700ac024806aa683027c15b80daa557552c95492ab2afe560c18188cb2ae64aacaa593412551561e0fe92e8ab0744f4ac180492325561627c8427271d560eab9913d22de5606015806aaaff1bd4930557d897a55ee02183f2aaf3012c0159492aaef4ecc0355573aa964aa4abc91ef2ae648743019576aae744f4abc91ef009645bc207954b2552106c94c842325461084943802b2152429431093250086115c22d83f309e212fc8dd811b00ce4c543e186e72ae555e6aa592a9227a106c94c8423080e4a8aabbd16f081e552c954913d08364a6421192a308424a1c01590a9214a012cabb80670232046c8dd84bf0b964d442a3845708b613c2abbd13d2a964aa4210928708464a8c20d9299081e45bc01590a9214a1f143e193230dce06d4ab995772af213c422b93130bba179c1f88011088955e622d84b707da4d4430e91bb05424ab2ab9d54b25524aac0309572aaef44f4aa592a908364a642079314aae748ccab9919289e313d42788574901320240da557583fa49b2ab9c2572911527ea4f92a2aae30adc06a556f8c02559aab6c4bf26a155ae02088baaacf0f741ed8581090e114c43d8848a6574cac94352c583fe4b12a9cc6132a714f9e31893e6aa974984955913d23260124128954b0dce1f54aac92332ace025cab4c07322dd559e233929900c24c7aaa5d54b24da558c89e926100924aac3e187cf100601ac033916f00e6559c8dd953d02364a648f7862f08ce4d149e49232aacf45bc08c840f227a55949438415083e4a6495185cb0a9a130495686092a6a4c7490e800f2ac15596ab18613008255841f8921d088e08a40435563a27a00a4017802d243a46ecab0c2030c2a557e15b81d0aa97552c8b7555d80c24caaaacc6311159555614d9554aa9744f493092ab04a2012401580732ab61f0c3ea809708ce552caac555ba27a01ac033812d0242049c95191ef23764f3ca009299082a4a1aaacd13d24c2012495584672ab24a648f7931d0242018403392330f8618c437388acaab3119c94c955780be4c72aa3c6310056551aaaac60b0369554e2208686aaa30a2417f554f90ca1f34035554d8056019aaa5c42d2531202640480baaa9318f421493d2aa8f095caa2c06b272e0762aa1c6150cdd550621b8670aa7f18f4217866eaa7b44f408d812923de4f3c951553ba27a048408d926d056e46eaa9cc42907e154de32581f690cf00ac024886728d154d601a822926ed54ce26b8400aa63015c16994ac90972234425552f8c3e0742993c03d082606d499393c2a72309ec9c88658aa5b1774989552b86fa4b3aa94c0cb257d549e30a81ceaa4b4c8ca7c552391961962a90c22925c9547e24e83dcaa3b08a420e92e4aa2b1bd4a8a52e58c1a4ddc97283dca58b18fc30a81f903ee074496281ceaa3718840e85519869e0902a8bc621039d14b6296886caa2b531c95548098fc62022a61c03d07ba06d424b94c2aa271f143e193230dce06d49bb81d9295a0dac14a821107261ecc41e82dea9d70134a5344bb807653aa257c4bb095d03ce04c811d01e5528e02c94a2aa2305b40cd550f918a1962a86c70d0a1e1d2c4518860aa170e7c1df5509903622c2a2dc05528d20944a2d550785120b02a82c64903ed540e3a588a31191540614793aaa9ff08742fc54fda5b61962a7dc4df0e9553e6462865087eb13241fa53e98c5218049f454f78bce1ad2a7ad2db0ca14b5e32092d6a5e318140398037045e021c97883daa9e72c4c28d8ea0a9e305b4a77c5bd033553b631c860f0e0219aaa75c49d07b151563089454a9d30eac1b054e7a62e21b2a71d3d909b6538aa72c58f0ef5538e43693170a5d512602b9448a9c30aec26554df908e1faa42ec85d10b153762c684cca9b719ec45554d98bfe195a6f2c60907b92fe6a6c8bf901ce3792a6cc0eb01d22f8aa6bd4ad27e20ffaa6ad1fd09be481aa69c60111f923b631b824d11d9534630983f0a79309349e45459812e516420054cf8c7619baa37c63b28dd4fce2e683da8cb74fcc1ff46598cb6173432c54cd9186194245dc4c91175532e2dd817c8887110c03c4fd19f9e3f442ba54c986aa0c12a60c0ab0f5d52dea1f86010076231497583dca93b18a41fe549980a65272a44c62b03b150fe3008654a76b4ed49d253fd8bfe196a9fdc61907e1) (q (ReplayFast.packedGroup 6 0x214aaa81b502ae49b4851c2930fbb050c06c4287881e0a1a15ec5e928c90a1e06f9233227a464c04e92a90c56552c3e186e704ab22b4930409d886603cca0092a3227a0af494c841901be48cc31b83c30c26464c039802b008202a40d080492146429c1f884472a961f143e187d10f5e1b9c9bc8087010a0764a0594a307fe0dc41298255050e136404e87dc857b184c0799401255618e4020842907e612cc15e8565263a101402f850a857b03cc309804108520fcca0092a3255618e48c9913d00e600ac02490a9214a1314382931d080a017c2db91ef0dca048c123806724c21f143e187d10dce5594a61926c81e7037c919913d232601248dd802d057a49b409380670f8a03cc97591ef2a62173431b862b25324aa402f93cf25464caca9ec02d083e547aa98d193227a012406f9233237600b415e926d024e019c3e186e726fb4ffc93040f38f861f9437387c5034254c416980990baa075c9be80f2aa3b0a640d854c381be48cc89e9193009207640eb863705a64a648f7889d885a555a15ed1bb057a4aa444e9260a9631884abd489d81be48cc89e802d232601249559499102e0c0c033806b023604a420d91ef25464a64321933c857b44f401680df2466464c02492ab0c720af4a9e92990c6e49849ff8817060601ac20a928705cf1c1464f42bda27a00b48c9804900ce037c919913d057a48748c980490f8a1f0c99186e724c24ffc2e69598857b49841018615255618e489e802d01be48cc8c98049057a54f494c8637115a19bc40b840f29210af68c980df246644f41018615005a012403387c50f864bac37393ff0b9a175431b92992a7e4a8c15e809923de017c98e840f0852547c94342bda27a00b406f92330342464c02482bc81bf44f48c9804925560b9c06f92a9113a49b4ab19345040252c48f792ad2a3a46ec08d955b29864872aadc60b0542019c40281b4aa3b037c954889d24da54eca8e921caa7700fcab0551d81be4aa444e926d0402558c173913d23260124a8e880b060601ac2078670aa3b4aac17380df2552227493694b1255a182ca8ad59924c1227606f92a9227a498444e921d005e464c024955b0f8a4c8caaa92ad0c220b9c95586450cd245bca9a860d08664a1a44ec0df25520b9c44e92aaa98718549bd54b18c2208049bd4a9983fe0742486c40f0cd124263898290913b18540ff937a81bf037ca589261227a0464a4f800081bf545489e926105ce4aac32280df23762274130926d024e2a6244ed4b1227a464c02480df237600b403587c52a2a47bc08d80991212243415ed5690f5d098602e82e903f1037ea589515227a49848c992ab0c8a012485490a501be017404f81f703f2098412f82e905de0d8493682bd243a00bc301959f00d61f149759323298655540da9287255a0a4c44e42bd807e0af40e583830e6d037ea589515227a464c02491ef01be5474a9d8029005e00c490e951b250d54ee89e919300924984a58806b0f8a4c8ca9d921d2b2e45baa9dd4b1227a464c024806b0f8a4baca8a91ef01be547495685ff2556191401f81cb03a2188494383dd092e036406d838300364b3c0fb551da55a17fc149951d0f8a4c8cad081b52a75568689e802f2a774874a9d8a9aaa3b44f40358001005e54ec90e54b1a5561914a58913c81bf47bca8a913d23260124aba921d005e180c06f8293057606d4936880b02420c0c03340dfa3264984a8a9575243a567c06f951cab3f44f4020916f250e565c210880b0606552aa8ed13d005e036c24b84c909824a1c951951d22dd55d601f861f057e074206fd1ef2a2a44f493082e72556191485490a50026006c05081f703f2098412f82ff06c2037c26092a302462a6637f8a98aa2b44f49309193255619140249575253201842049515250e00c4abed49f00d5224e44984e6aa2b55d494c913d2326498402492ab0c8a0184204913d2afa01ac18188cb0cb21094a8a557dab4244f2abad13d2aea4a8cacf92872afa5686015916eaafb10c4ad085fb0c0617fc90e957d2559568689e841b0c52464c0249261297b01ac18194bcab3f18a489e841b24c2464c024959d8062566e03583031196565637f943eaaeb44f493091930092106caba949f8606232c18ac6ff0cb10b9e89e919300921bac17383152b2a527c94c841b2b2248740fe926d2b3a566c951559da27a0124ac8921d00861884ace843107e5567689e84bd097e4ab48dd85ff005a049c983549fab2a4aac3228061293e4aac322806108121bacacdd5232aeb44f40358001005e04b4aba921cab2f180ca9a55958dd644f494384212b1b00c4acb548388564c4a18ac31525550b9e8c9926125560b9c18ac70525510b9e375913d2556191402482e72b2a0c5490e802f2b224a64989840f2b2d0c56955864503f20b3489e9483008600fc94391bb084218040938314a9074aac32281f704c2091c0fc83070dd644f4a41834505fe563408c81272376059c15e8736ab1b44f4ac692992626103cac755958dd644f4030805d253247bc20d81212b1f548c00054838dd64aac322913d21524294123826104be0d84a41812123de017417781f8a90744f495586452b1a4a64030946326260a2420781cb29060002ac6c41b0c5200043e38303105e232c13d8655044217ec0e742e7a27a1bac9558645009242a4852926d05ce) (ReplayFast.packedGroup 6 0x264c115822f1e2a069c013822f02aa054c1158f15265e15842b984611e2e0d6c1a882631e12589c1268693137d589e78b835b06920d442b082631e12093497689d6ac43073c0d385e3004d264e1a4835b0482566cb0f96210ac215cc2308992931b054c0aa898d131e009a4c9c35b02a60d440aa815104c625fc4a5802713222524b13898c929705444c9898f1296589e0498f51089a3c22b10c34906b60904acd815302aa0f2499780272c42588e219820712b958861a4835b048205540a983c9004e4cbcacd895d040e17b42f29628ac3f0d241ad82412b36054c0aa8f331fe6587c01381a70bca17b47eb822912ba588c827962520ce589cb1088112646565c84596298e0a19a2b13c1a70866081ab12d3130852081ab11c34906b609047f981a71fae3ccc114895d285a200c373962120ce4c7c10356218c6e016cb0b561f86920d6c120959b1e663fcc1e5906700b618dc1e4904f006e3be420a961d80d61f0c3739617a7fe3d7aacdc15302aa06a401383c90796178cb0b8f33209e419c01b96191fae073c0ff8ef92116108402786292b3558661e4904f0c1a00dc1e590671df21054b0c561b809e01aab0bc5610ae60f2423083cb2c2608ac303898f2c2e3c8c793803d2c363cbc37d862908265494453561b8456586ab0bc22b079200d422696172096586e38286fd132d586602792a2ac2f08ac1e583c92086181c37d8629114e585699188c50ca5584e2f183cb0792584c117898f089a3f3482181cf03fe3ba4825841b0df626264c4847f132d584e0a9814f1e463c9c78a8605039e07f40ff8f1f1d8e3cbc0188421009e1bec3148655118a232c975830307ba01b424b8119024e035c78656119e6a3ccc2fe834906b6090478d815306a2055478b8265049e25fc1158f15034e4cbc0138f2307963c9c02d841311f925fe0a9815512fe25ec013560f84563c52a5bc15502a64cbc791803f1d8e3c3421094b70caa12844658f390606187c00081271e3e07f4b06417381d205ca452c59307022292296c4db0a5a4f62b06c2b90399582e0408162ac130f3c1e58508abef15ec04081632a2a57dab03c6190c2e132ab02c7710d031a042ba56038afe5582b00c5a30ed2052c2bf881aabff1434288848b0a9957f62458535099957ee0f38206abcf0afcaf355f9843609a2afbc57b2b7157d6352869d0bf157ce393872d0bf157c62f485dd0e7157be354846097ef168c2d28bf680df1c0c03755ed83be099a33ec67d088957ae1c3877eabd3121c28b84a6ab77166cadd423586ca09bc11a55e78c3e074aaf2c31f03ca0812135c5b70f1d099e135834f04cd08d61088234abc71a2497655e1890e211aaefc6d92bb1577639f878eabb7077c9ee8264abb30ebc98555d78c9207d2aeac71f054d574e1bd92ecaba3020411a55cf8422024c12e55cd8b6e4d62ae5c61b039d20a6049825d105211b2ae4c617215342a435c55c785d2017497f55c5ab820972ae1c05d03e520f63d9883d05b557063ff8826ab7f187c30d8782ab7b08441388234ab770e1c97642a5867e088c15255b9887a114aadbc61700dd56d63a887552b671a9c34f85f8ab43163c1c285b507564bb43c7930b0d465682ad3c3852b4d56c610a83af04d156be0dc82c0ab5b18fc33455ab83720812ad4c83f0ff5569e2c79562ab4b18741f855a38c8a07d2ad0c64126a5029e24780a6ab3f07ac13155998fea223a0bcc5af012605e2ac5c1fb041555ee0dc82c2aad3122c2845565887a11b2ab1c6ab25d94c3e356824092034c3c236484d8ed21d1c142884c910f191c20244e3812616bc3b486cd08da220c44387bd10362004480817909c61e22ab0c0b102c154c672685231d292e7e3498b9e909b21343c444ad895a15d211bc297046d05961b58581010202dc0b248299052221aa8ac87b0fe1535e2228574a98721ec2295491899e132ca43c04127f551de01f81caa8cb077c1314e57863a19c268fccbf0d9a347a5c3cd031cae02045c351c3991643f60498c4ca1cf017c98a50e1a386439c02d805921c1439e8e190fd00ae439a8e1c04b009a013c8e15383809a106431b806d27060ffaa16c60d2a694df6309942ca657012403352ad900a0002955c63703b14aa69c283fea5474e54a9a529981420a42943d58b06c149b601793952b2d4986025806aa4670ec42dd878ea43b16d43c751ef8e0a19b28c9c12d000145bea43850ea27b00b4a5393930f590a1e2508de481e7135c16694d681bf524440b409d850e44f48c98049013a4a1c018806b0f861b9c06f923301e64df244ec293036903ce44e8287227a464c024809d250e00c403587c5264603cc06f92330b9a18ac954953b2a2a487244ec0df246645bc8f786370c564a6444e92a8a3df0a1c89e919300920274943803100d61f0c37380df26fa48ca8ddc62b26d545be9368287227a464c02480df246647bc09082d328ee4982854c5ef0e7122ee03981d7012a03b43d74287813a4a1c89e84152532107c95192ab08424aa431c840f080a13d438286690bbe4b543718255875e1e3a04ed16f01e6010406f9233232644f404e92a90c560a1c45d92ad0bfe095495184232a96429ea45865684ab027495480f300820a1c45d92ad0bfe037c919862b227a464c03984bf07e60fbc3108447243a429c4088254a14f44f401587d12646)))) (q (q (ReplayFast.packedGroup 6 0x327c230543b8c224e2431c8705193e19a47e6840f0c0a553c1ed53898c7211341738fcc99e308bc044834906b609046784d1f894233ca4c6c22f01120d241ad8241131a33c638286fd186926360ff898d011218e4117894900523d14039870519e21f143e88087089a327c7e64cf1809200a40358d1f265526364c681ff04023f2a4c6c0890c7208bc4a48015002e0d241ad824106a207dc6788615131a17bca2752f1889a4bc2678c34906b609042b4856f1f964d14a118f991fba1c14aa08fd30a16137c688498d8c72005c0a98155265e18549cc898d1e9e409c22692f1081e19ba4c6c3570ade508c4c648d591aa218c1ed4b878e161eaa4c6d60d0e31260e991882c92bf3ba40218ed681130d6c1a8826901111b3e21b93d28d970ba4086408992920d241ad82410d9e583c04486f10d963b5c4af898d1f89257e36786cb1dae0d241ad824112920224378960f0052257c4c1930119e208047e58b87005215cc2b485610ade4e240358001009e012c0968fd11f324f3c7e953898052347c9958f449a3f049c09681211ede3f4c7cc8041279e33f67e684151f9d33c60148ed7041a3f541748f99009633c403580670842046c7e680411edd33c63788b878f8e20bc0478f449307188c325863f1f9e3f5402785fd083655da4afcc2704a23d12365c6cb06920d6c12089490d9e0224378960f0366201c417808f1d961b2c1a4835b0482252436780890cee583c37886070366201c4698697105e023c405827b0502093c7a384470606583c1a4835b0482257c1da89490052053c0a8848108fe066c08c8067009e4c147aa495f829e15a41a88b872616347a365c34906b609044a486cf0112583c2b085690ae615bc46d80291e2a3b1c303937710061b9c4af86cb1e2e01349f346cb8cee1bc478a860700524ddc99188c510160c0c40187e5033e005400b834906ae33c4797863f04024c0478f86cb1e460f044c187ab0e1617e430886631e720b0c14d8cce930718b43178f3d1e4e4c647958f09025a4caa365cf1f1e2a067c00a801706920d5c02086131e1a0b042fc82990e16260c65787ab0c5a1b2c79e875119a933c63128655081e108420d84231e463c9c79580412b0a4e3c9798f0d1e22135c1668b2b8096046ca1d495f86920d6c1209621184d023e128827a8113583c7ec8efd0112067c79a80290ae6053c2b081510366257c6138b2b174a202c0478f9100821184829844d1859023e1818f351ec201cc047932b01561eda044cf35005206cc403880b0fa60c0c04480411dfa3e444dfc5730ad215842b789bf26564ca24dfc153029e054408c81270252046c81d907f1f76172c086831d0335022679a80290ae615840a8846120a6113465b8bbb0ae615a42b0856f010e022499446cf86920d6c120857302a615840aa932f08c21b3c8298f35089a252e1178cf88f9718fc0fb46cf8ac215cc0aa8153265e11844a4803f00520d241ad82410cee1bc43e5894b1e463b1c78686050d9e3c5c0fb86230c7e52dc797494b845e252c2268cb7132632dc2b4835103ee19243c98cfd0d9a33c24a5c22f0de23ba446b8fe503ee192c31f90432096106c615847f1869235e1278c268f971bc401f815502a64cbc01481bf11ae08bc4a58ee91ef61f2c7f2898d849e18c4026827b271207623e5c15502a64cbc0fe81ff204e412c0938625131a1f2c47b498d86a20d5c207841b0846410c82392f3271e192c99e897f89ee0bfa4a5c22f029e113430288b7196e2cdc66388d5049e218c1ed83df016e3dc476781ff08423e2246bc6f10cee00fc0aa8153265e00a47918ec71e1a18143678f1703fe3cbc31294b68d9f093c318804d03b22044409881725d6235c181953d0d9e3cac784846726563c9c08d84071e2125261a4835b048215cc0a983510ac205544a4898d034e06bc997959b2c36009c23083cb129625fc11796131e6a3c8c7938f172c220994378824f1e5e27343338ec7082a26e24bfc3cb0ac215cc230835b029e0d44799909b209e419c4bf82651fe6093c4df8081126925fe317803703fe3be48458415009e01ac37a948b287d252e1a4835b04822634b0d894906a2252c84d961904d225fab0cc2511ebd252e1a4835b048215842b9815502a626349978461034e009cb0d81af12920d44b098265129526364a4834906b609041a8898d2c3e09a4b07815302aa25fcb11894b21363f5c1278ff303525864013494b92fe054c0aa89930352009c1e4894aac4725fc79a962184a23c22b07d6212c1e3ccab0fc98d12920d241ad82410ae6054c1a8856102aa11841e48027035209944c9897f2c42587c7995621845208bc7eb4993932609441268ff6932715cc2b485610ade3d1c1279328931b25241a4835b048215cc0a983510ac2055480b8f1b20363f1c4c6823108c20f2401381a904ca3f7c4bf899184ae3d2a4a4c34906b609042b981530ac205540a88993202e3c6cb0d8fc70462263423083c9004e06a42f689491fbe2574b1281b32016200c31b805b0dce07644c880931e9526367e3823102a605544c6844d200e0f2401381a90bca588c1f8561b9e36405c0a98155034e4cbc0139007079611343028037201658841ed88651dbe1f34b0d5621882a3b7ab0fcf171e123c54126822b12fd566e0a981552c41264eb0f834906b60904acd815302aa) (q (ReplayFast.packedGroup 6 0x187c7ba83d10572583466382030a86404c2108ce687cb3dd41e885610ade407c2698d1e811315842b983d108c2002478d9017089a2524014834906b609047e3804507ca022415d878328e2407a1f2cedf1f8e113430281b3185a202c106886307b6103c20a80afa63a402a044c13f089a18140a780d9092e0f7c43287b9036500260448ef901120d241ad8241129202bc82780291e660f947eb803f0012422c21086011f1a3d7c024954b227a1f0c181907b0dce232ca4c8ff307ce52ea367c42b298d0f9e3138629214a419c27b842b271d00268278009081e105498e90668013413c1f28fd70c2a3e341f387c50f861f2497587e10dce210c143909f00121b3c833843f1fe607fc31f81cd2c1a07e41499035059a049c188443f8c6e10fa367c6150c7a1b3c21793190cde02740ff82031fe601c481a46cf9f1a413c0a785610ade41ec26684bb093a10b4674808116e5002630a8009009e013402590671fe63edc31e81ff04c24f3c0e6903520f60a4c093947287cf0f9c33c806b20f63edc02793cf20cd0f96a16880b06060f9484586cf20ce013c20a806a87cb50b4405830308420f92367d42d10160c0ca4083e5aa963d7a057cf330052010c020960f1fae3be47c680af07ca0f9c83d86791f6e1b3c84588a710061b9c4a5800100ce106c02690672b0a3fca4a5c15302a2046409393cd021e40d416684f905d2419ca058ff28d9f00a433c8fb7029e05449e79067009e019c08c8127279a40d416693450b963fcc0cd940b076a395c40986eb105e0a0233cc04b0236019a1f3c12926563d7a1f2cf330f8a1f0c99186e726f24ddc0d895972a3a17342fd860b0526422c81a909f07ce41ec1f290672a9208047f9843f809a585a1f3c349097a0fb43c086be87cb013c20c8129286630ac1ff8aa3214a0c7c26b945e815f3be40218fd700823e3401483e707ca02bc3e287c326464de49bb81b12b2e182c149908b213e10a421a906720f650cc39c870f214902be207800100d604a4027907b084e419a044c0af129202243678ec71de210fca638eed0cf211344af8ee90c0e06cc99188c505ce3bd437d8629082e195233cc6cf011225241a4835b04823b1c057843f298e3bb4778822f005219e44af81b3100e1f4c765887d80e6021a33cc5730ac20f44208846119cd10fe4a486cf1d8e15cc2b0867907a21134230843e8cf3103c4af8ee90c0e10cc2128ef51dda1bec3149525036510fe367834906b609044a58ec6815f1b3c1a4835b048225240448ebb0a263b1c11780290ae605240a7856102a202bc1e883c10c0a1134230898b166e2eec2e58cf51d9616942bf85c100e64bc44578087081e1f3c3e994c710be3bb41ef887d0f521224423867908c610fa057c34906b609044a480890d9e3b1c117802912be3ba40d7819f008206cc21894c71dda0f0c43e8ecb00e602ba43ec0551d9502be767834906ae200c40387a90fa602640418ed3015e02ac056813b154e2a7c25e82c88f5b184433446cf81122524014898d0d9e3c9c321887d1e5e1bec2fe87ad19ee4c8c98988c52767103c32c47ad8052054c0aa932f007e3c8c78684210c864c4c2158f2b0f5a04a482bd4a910c921f64c686cf263e3c9a367c98d011225240148f0927123cbc31c86cf082a10647918f2b0e0a21f2367c02927123cbc027806b0f8a1f0c97593230dce415c36781ff1e2e18dc9ff50579e2a181c67b46cf8052054c0aa932f007e3c8c78686052a7a0a1c79586cf1e7133deb0793771e292636044894900520d241ad8241131a33dc82b8f5b2713013c37d85fd083618a4abb5057809e0f0c117802900e6415c9c4904b008601047ea8f89033e06cc401880710161ea43e98303010602ac0335389882a4bc282bc6fb0bfa106c31493b32a9533de0149057045e418c37d93890f8a2044416827b048e33dc0208f7f1eaa52649958fe90236049c32293011f5250ee174902a99ef15cc2b08461208611342108cf708fe339a9c4c5fd0ae6054c2b485610ade0554975932303663f4499790432107113421083daa0af15cc2b086432626103c212846120ae08bc7a88f5b089a1bec23f8cf6a0af4bc482b506fa72e552a82bd04b0df6332ea91954a931b2634303953510160c0c044894900524c7c66592a32a9633c60278f5499971c142b0834919e21e0c31c822f06b6090466584150832415c8379082a0af1c1431c938910fa415a9c4c7050ac20d243c1906f8dfa1dd468e4ccb869208bc1ad8241199615cc2b0887d08c2410c2268cf8999741bc0d783490ac20d5c2b7905f083e410c02082c91efe133c150849f199533c63039535100e1f4c31c822f005218446788087000e4a8c207962899e300a467882e78c720b9a678c44d0c22181c31c870519e219a267dc3b719c133c6207842d2546013c821498d811218e4117894900520d241ad82410ae6054c2b0856f02aa26346789389265e00fc30a81bf0406118467d8cf9089a409c7f28f7b0e0a049c02680670f861b9c038905b0e1e1ce433484370999150e0a78b370ac215bc05b80b119e62a942a184cc99f715842b984610692053c2b7878309a650ec6638b3719f633cc38f80b71f2950ee226902720ae3dec382829d199e1a346695389845e00a41a4835b048215847e2804d28761e0c7ed93890c7215cc2b0870528e2) (ReplayFast.packedGroup 6 0x254c0358a4719a6400a673c6010c06401c0218fc699a71f1499192eb005231d48118cd319ce401c674803f1eea0a1c80f870f05721ce2674c029029e3f1c02290a30369339e014804300823f1c7ba81b505260a843b0901e99a74c8c9758029092e0f7480380431f8e07240da4c758606232c62ac6270cad2e1e0e2823a948f0c0c46587c52646257c80386010cae1894314901b0d9e402a4afc04300823f1c9b68f7492a7013c026804b20163f7c7ce864b26791f764a58029002a005c80780af202600240aa81510bf6177430c861b0c2e401c7e3901f1dbe011421087dd092e02fc1ee88650f9a1ee4aaa900300d60134025895e8fbb404c76f84211f8e053c4a9880b036a555414987dd2005254e181806b009e012c805933d1f39252e807815302aa252c01385e302aa054c807894b004e0f2c80580af202600245b9900708263b7c02786011e3600dc4a984972a9e0f724a9d00f015e404c0048b73200e05540a9894b004e2e1c78d8c55203e0f2c80584130c520f2c805900f1dbe013c01b814f02a2172c4b38f7509420a1c49e8953148e216c432815b0b4a17049bc87cd115e0ffcaa58001257605ca4b3c153029e050406b494b80122dcc80380af20263c6c1ad8349034e08ec4a584211dbd252e0d381a9029e081c4b3895d129624ba62ad01316e6401c1e5900b0c023c6c01b835b0e723b7c62a900312e64c1c965820d024e579c7ba4c558526180415c93271f8d2e1e0a981550bea4eda5b9c61908622a9e22e83f0839312fc25e8f750542407a057cf1b02aa054c0e480af004e0f2480380370796402c2f885f510ce0024307835b06921c1c21a900f08222a9c11d8fc70d72183422383db10b6219437393790f9a3b7ca198b732046400c335820126d23f7a5b9c04f15492a9e1e5900b0792401c8078411006e17d476f804f0cd6080c0ff90031fbe2a94a2287c320461b9c9bc9368954b04b403640af8392219c004860f06b60d242b081a70be608ec057900f0e0e10dc35b896b8f5a1dfa057cf1b034e3f1c01a834906b608ec2f981c910ce002430780af153e199c35c8447081e069c7e38433085a401c805860d12d6216c1ed4a9f8c1e2636383866892d706a47ef805b0c6e054c0a886e726f2528c1ff8f9d09ae045c166940a815f3c6c0d3834906b608ec0e488670012053c4ae892f015e252e040847312d5219e0a981552871150e2f386bc83933b7c43386390012183c00a80170cf617e42a1900f0392401c78d841f263e402c4a5898b809e107c3e287c325d64de4a0793d9203e1c3c811495f9f3a571c7ef48678392401c2a1900f1dbe107c01480090c1e3c6c1ad83490e0e219c01f823b1f8e18344a587c525d64c8ca0783db07ba06d480f8447092e0a4c854494baa963d2a433c1c9200e150c8078edf083e406c0148f1b0ac215bc7ba8045099a04a424e80010f8a4baca9e85cd10ce07fc7ef8991267d219e63b842d2016219c7a545438392401c78d85430c7218fc31e901b1fbe402c76f805b082a551c7a54543801210d63078707086e19a20e4c00906b60d240218041047607242a1843492931c043344435886a0d242b0870708ba1eb446dc77f0d75150e7ba8edf02a2188c31c863f0c7a18ec80d8fdf2016408c02693c51f3a0f9c26b8543027a4f34166940b102e21bc20084671e95150e8118fdf1eea3f1c1a4835106ae400c160820505fa0a6416a8c5487cf054c1a8835702a2043c08b813d05f907260208f751dbe00a48078129039218fc31e863b1fbe402c81184db270507263838c9e815f183c044c7070cd900261a4835b0482252400490171e36022480380af008601047ba802907ce404c7e381b310160c0c76f843103920f94805804f083601aa1f2d33d07c907268098fc703664c8c46286071dbe188c0e4841b20161b3c80d85398dda194a0e4cfc704623b7c0a98151039230ac08c811b2bf604347ce43e780863f1c80b8f1b0366202c18188030dce01047ba8edf0052005400b834906b609040a883e70a72402c31f863b009e3f7c811940b278a01c41668f9d200604f49e64539886a184c7e390170366202c18188030462181c0cf8f75069215841ab83e7201614e438287ad0f06407c16482a10eea334a29cc3c3202e15cc2b485610ade236c80d85f90cee18bc5c343e7a79e0f9633c8f9c815f3b7c80783e5081e106421180ae87cb3b7c0208f75201e04a40218fc703934ab40d9408980123c6c80b894906920d6c12085730ac20f44302844d08c202241188fc7007e3b7c7ba81c9201e107c09490572a79072601f8f751dbe0f44014814f0ac215bc0e483e507b6216c43286e70f9a14e40e6861f203e134c2508daf16ee02c41f34539807e3dd476f815302a2000408c811b024e3e7480193cd021e07f416684f91fbe502c80543e5881e108420a80af815e404a0e4cedf037e07241f28421082a404ca9f900a87cb06fc76f802907b621943e683e707ca31d21f3c069009e0134025900b1fbe4c6c7ce43e5807e3dd476f8153029e054408c811b024e3e7480193cd021e0c5c29c819a811315842b983d108c2002478d9017089a25241a4835b0482022401f8edf1eea0f948018127154a0f9c66381bf18590f9e7ba814f166e0f442b0856f0a8602dc6738cf308421054266853720264e3480543e587ca))) (q (ReplayFast.packedGroup 6 0x12c67a4c7598ea0f2c0a98155034e186c99780271e4600a401f8f0d19e2000433c811919eb291c7884cf18f8a0c0c97588cb050e526ca1f8f391e6a189c315867b1e7a3c5c387939898eb054c0aa8f2719ce18a4027932f1e4600c4a49943e92bb0c544ae80090e061bac05785730ad215842b78c7519ce33c47e8957320d533c601586eb009e334c0358fd90606232c9a14ce79e2a3c9c669c04f2b2131d60048703015e054c0aa932f18ea3c8c79a8f270062526c027949298eb05540a9932f0dd631d4829906b0c52257a63ac15502a64cbc375862512be410c4a58f5092bf00aca1f88cb0606552c678806a92bb002438186eb015e0c540e4864f02a605544ae8f2b20fe1894ab98fd3265e411ca1f88cb0606552c7ac495d80121c0c057868908560d6c0a78351090211e498988670c9609944c98b471882355c6a78d51040e06fc0dd8d29196a0db4afb4315839202bc1ad856906a23bc418a8efd12ba0f2c2158ecb04d24c2c1288d5f0f0e3284782495d815e0c5477e8ec71dda252c765495380b623f24a5c07308ce516a483c05528b90c56004867b1d8e0c5477480370c02072477880af06b60d242b086ff0d9e1c0c7768629287e231446192eb26461b9c1ee83db2b2e125c2238ed7034e186c35c86b50efe241c32093530e1e1ce4965896e920f18a42b483510f1e1b7c3728645048e3b6402d81d88d971e3c36f43159d8e02bc0a981550d950726057815302aa072418a8ec71dd21b2e9978ed72b2e55cc9918efd118a05540a9932f1dae180c9e189071dd90c5605786cb1e460c5401588c511964c8c1819597000201ac7e6812d0246013c02690271f4a410cac38fe48d9702bc004835b02a60d240a78155265e08ec3658f150c0600bc4a588c511964c8c18181b500020a4c08c812302523c4478680410e6d252e0aa8153265e3c54301934327863cd47938907884a531a365c6cb2b2e4c8c48346cb82aa054c99786190d960c0c46593431fb224be22e806e8d9700ac0a98151000201ac08c812d024601347e58f990d963f120e4c1c9015d248e49186450c823ffa491d0af0c923fda3eec04f07fd0726a4f89230fba07249758906839300c430083d110b20f74287849703923c7caa58f4e839300040358119039201340a78ffb287a3dc20e4c06b009e0004091811902a605540d4892f03fa252c7bf80450391252e0a78151129524be0a78151000201ac08c8123009e24bc4a5d5c701b20aec7df492f9efe4ba47b5492582a6053c01f80d692471f747638ee51246188c313862b1e0a3b641759423260207f41238ed704521bfc9c84923806e18040a9814f0cae22544628ecf25d64c8c1ee850f285a125c7808ed7057600fc06e47dd8c02054c0a787dd0cae225446288cb25d64c8c18191931d8e3b3c01b942d07ba143c76b84971e0200fc485c2bf01b91f763ee8907918a0c523eec62b0c52054c0aa92eb2646216437f865911960c0c8c98ec71dda3b64767942d03523b5c01f81c98796009a0cec67b273102be0048f1b015e404c0e4819d20063b7c0158423025a00043e2830325d64c8c46587dd07920f2c803900b0c524daa3eec7dd200e180428791bb26d6315480f8fdf0c46189481186170e1e06a4a5c901a8fbb054c0aa932f12be3f1c01386030352195c3158fde87cb0f241e58438833b248c057901307ca00240e487dd19ea04e47ce851302a6055409f8edf1eea012c04c819d004e0f241e5900b0872137450d419d9e363b7c015835b0692053c0d3819d035208ec7ef820729d624bc4ae89071215248e78d80af20260f9400481c90fba33d409c8f9d0232144c1ad81530692053c2b481552c12009c0d3819d035208ec7e38fdf006a015c09f8edf040e3dd4000892f12ba241c04c890b8f8a01ec3d747dd87ca072405790130012339c4858fdf0fba408c08c8edf084631d400047dd99ce00a408c86491dbe108c4a590070fba04e47ce490b99ce00a408c83071d82052431589531f3a04d476f8f7508460134000913d0606401c465804318aa544c7e343e5839202bc809800902a605441f2810f021a0b3417482ed1fbe248c6698ce71215248e2b785130ad2141c1e5815302aa33d401381a71f8e180c485c1db009a3b7a1f2c1c902a605547ce83e512460f24485802703523f7a491c51302a615842b78155200e33dc7ba84cd093a047c4928923004d33de0a9814f0ac215bc06b94e101a9242e7ce80af03aa07241f2815302aa0f2499780271216048c76f490b840e242a67ac40f083a33a68038aa78c322a9a1f2cf9d039202bc809800907ca3f7c4a9c95319a7108c76f49538c56339c32b88cb06063b7c091800087cb0f94805864b2026339c0148f9d0a2615a42b78edf0846048c3ee90071296142c97b494ba84607f40008fc70f8a4bac991850f07ba06d480f84970526185c3b047dd8096108c6738029002a15a41a8804300823f1c7ba94a70f8a0c0c99188cb036a0a8480f8c5520461c3c17588ab0eb619ec98543e580523e748098629082e528c02c88710f9a3b7c0918068839302bc809894b19ce1f74014900f00120d6c1a4856112a6103c76f84210836401c80580430082117411d8fc71eea0fb425e81c9036a202c18183e50bce1dfc35e4a4782a6054427c810e92a702bc809894b19ce1f74014900f1dbe) (q (ReplayFast.packedGroup 6 0x3cac4ec8f2699ef08a47ec8f452a8e3f1267acf3d20b650b47ee4c7598ea0bf41028117007e051a63ac35106ae0f9c9808c75008933c60048707193f183c35c85e70cd131d609982fe93bb0124456881706064c7c4dd806a92fb1c1c307845d0d72179c64f4261815e07240048ec71dd23bf4383860f06b60d442b0856f04c20f9c76c8265049e25f4101960d2a763c0476784d30942311a4bec60f0e0e0f9c76c86cf849e137e772834906a20efc37b83b71a910f9e31f897c84c33bf438386cf0e0e3b5c1f3822904c23b941a48351077e1bdc67d42618ad215bc100942304c255047828ed30a163bc426f8c308d9f3b5c1148efd06b60d4476c8265049e1bdc65f43e79dae188c31f863d1db23bb4127805b285a215c0ec41c980121c0c1f386cf039126ee4dd8419082a411a4ddd043083e417a4b5c3490ac225aa4aec02f00563c52367c60f00de18e42398668839300241f3892f011e02bc7978ef5209600ac0e48fd5285a202c18186cf2a963d6a367c40f082a531c83141c99dea1c0c30d81c90d9e188c321864524563fbc03589bb0f851b3e33d87030c361adc037895d13ba1b3c0248f5a8d9f186c03784470cf61c0c497904b0ad20d4403587c50f864bac9bc83db0b9a18248498c291f1212ec83b86cf20c61f7426b86df0dc61e3c0ef9320985300fcaf349dd9fde11cc02694c700d6418c3e1863713771b9c4568f5a92bb069c1a485612b36073400b86cbabe61dfa1f3c009011e02bc1ad8349047625744dd8f2f044219ec381861b03920f9c83b815502a64cbc825802b034e0d6c1a886cb0c8230a48318439009e26fc4ee806b0f8a4bac131850f21261c3c2fc896903fa0edc8184c298c820f2c97b85f90e9e1b7a365d0770e0619ec2b48351212e276483186430d952766027938528650f9e01586cf20c6013c4ec862310ce1904322803f212e3fbc7c493c500d63ecc3e183e726f2135c3ee49d98d9e418c4ec89dd809e00ac03589bf0f8e091c417827693b3053c0a883b5076e40c42e58145033526fe381941e937b18e436f49bb8c720024381834906b608ec30d866b03fe1c0c33d863906b60d449ba495d815e023c004870306920d6c11d861b02aa054c0d38ef50c72257401381bb0cd525f60ff866a92bb18e430d87030cd60d241a882031dca0efc1db8a14839305540a9932f081e531c0e493731de9072620781c9082a4dcc83141c9881e4dcc825408f80120d6c0a9834902aa0724047895d265e08ec497495d881e531c2ec84230842106c6d745d99dda104c774408f8392103c057800906b60d242ec823b12ba108c210841b011e3cac78a8f231e4e00bc30c845d290e0fb478684bd1e123ce4024955b0232046c67a408f86920d5c01588cd011e3f6483f90530452565c30c845d290e0fb44058f91097a0c0c85582c9137e257e1508c28811f1bd44be895f1fa6023c7ac497d8dea3f340478f5092bf1bd41a483570c322dcc22e804107da12f4164895f1ede3d04047c2292b2e260c047495f86b60d44134802b0c9e053c4af82291e8a01cc024825113760204695897d01620c524ddcec1165925f604080ad137626f43d7495f8dea00ac4af87d12646565c7a2807300920944041897912fa32bc05687ae92bf00ac3e2882d0cf2023c13d8f432b0a264a466c5730ad215842b78fd1119a41aa4aec5d9015e3b1c77e8ed7119b1bd431286032c2a565a2ecc1c9081e02bc0a98155265e23347638efd1dd21bd43128413083a3bb47788ecb02aa054c0d383cb004e00fc7678073265e3ba401b860107823284203931526263c1476984d70c96014404c8ed90ca60b642ec48cd82aa054c99781a7081e02bc1ad856906a2108c210841b208e3c8c829904300560f2c013803f1ef609a47a880730092094498583cb1942101c82d8fa50f0e19e404c89dd13b24d3a18ac7c500cd0726057815302aa072418a8cf1265e31d4015895f119a33dc314804f00d61f0c181937911962574523d49b28d23d424aed59520a523364af8315015e07246788c7502aa054c997895d1ee23dac46687cd148d3dc61e580af06b615a41a8842b19424c4c3c9864b04ca264c2e58d5f1aae1e6c6ac4f6ba0fe526c8234a4780560004aa5806b02323d640258a471e8533de015815502a64cbc0a8906b2086526c30088c511964bac18183dd000201ac24b8119009a012c4928fe91f523dfc08681272875257e0e48cf119ee0c540578c75001225740aa8153265e36bc33d861b034e15a41a8895f20be0f2c32185f925ee1b7c3a7878e92bf180433d802b0c361b3c37f895f0c461b8c1238f552a961f143e392eb105e0f6c13d8447282d36be82386cf208533de18a80af039233c463a802b009e55f263ac15502a64cbc00486891e563c8c0188c751e6a1b3c67b8f270c52013c9544c75815e002437a8c7499ef00c43678cf71e4d347e791892f8c3224ba67bc04f0c523af40a4938700d6169c3e292eb1e12118cab74cf1815e1bfc4ae80af062a0724327800919e200ac6d78d1f1ed633dc7e94f6b885631f4760d305040d36be314804f19a601ac7e9830311961954a1f85fb0bfe3f347ed843108ba353e25e83ec99e33cac78a8603005e339c3678f350c4a1954a458cf09a3f15cc2b485610ade3f4493680491ea933de93680491eb133c6000806b0232) (ReplayFast.packedGroup 6 0x98c76f824d0c6e3b1c039804727fe4f2440b86e708ce21bc4618efd13924f6478289cb11e23bd24e5c6410e0a271ca0f8d590dfa3be24e4c41708223bd41738ee8938f10cc3828ee9138b507c9788ef8935b048c26e93829357054c0a7802d12ba3c3409f957092d7178c2f2802692c317c42f1847f08e61ae246bd59710cf564c403480f9e5e08a47ea440988123c8a367c5730ad215842b78f2704523f4226fcf5b049a3fba25dc67b283510261148fcc8393183c33d87010c7225ac35b40af9fb240eca9d8f90815b04640cd408f809a203c9f3408b811e02bc0e4808b1e5e423c77a80ad0976137c7f7804d27ce204440b932306063d6c2048867008200fc825942d1fa9137e1e5815302aa06a43258027008200fc8258fd5285a202c1818f5b08131024aa544bb815a023c0458ef5015e3cbc0e4908f06b6054c1a4835102aa12ec1348f5b04a2137c997823b1faa08a47608c2689bf02bc047808b1dea02b40e484bb1e5e3d6c8478f892096137c9828fee89bf0f04039804900560684aa393e7083e204483b87af080e02647d944bb9f1215842b7842b084a13340578f2f081e1094825842b20ee127426f8fd50252423c0a780010f8a1f1c975882f09761b3c040847f0dee2e32367c15502a60f2c0d38027211e02bc3678f5b04a232ec0dd8c468d9f423c05782470dee09ea26fc02b2a4102b6047808b03920d6c1a8906304d202b2130c153029e00fc15b814301a902b6047808b1dea07248478f2f015e02b40d482612096105426f4261815e3cbc004835b02a60d240aa83c90c324cbc22e802704760104130827720ee106426fc94b1eb509de2188d4e84c33e247ea8229033e013c1e1802b0692053c1ab90930592182c150955b2a6a331c59a80ab100601f43d440ad8392023c045908f0c5e3bd402780af1e5e00ac1ad8153069205547f7824f03b2205c181806b082a412c997823b1faa081c11488d681170724057800906b60d241a8860f0e0e022c11d82611dfa02b433581ff04063b6413286ce815b3bf40aa8153265e0d6c1a8863f0c7a18ec4338ed904ca00fc1278277015a137a13bcecf1e0a3bb477485690ac215bc7788507099a127426d8d6e84c30d241ad808b0476002438381c9015e0d4413489ab04ee10dc13093471326310213bc9ab015e0d6c0e4835104d205540a98349011608ec997810f00121c1c2b985690ac215bc4b086230c7e18f431d8993135e09dc3c989dd18a6313462286c5265125864d580af06b607241a8826902aa054c1a4808b04764cbc08781a700121c1c307814f0ac215bc4d6827703ee264c4b08027038a00fc26689af009a2cb461d806b188e1f0c05b86e71f2255647a049af9e2e3fdc7f4894b1e8d25864c9896084ef07244d580af06b60d44134815502a60d24045823b265e043c0d3822100121c1c0dd81ff040633d401389930f8e27344dc882f08fa09dc3d389c4935b069c0a98155079610b44d649ab82aa054c1a4835b011608ec99781a700121c1c307840f135626ec1e5863d135b009c0dd866c93570724057834906b6022c11d80090e0e103c9a3899306a209a40aa8153265e183c1ab80ad04c219b431e863b10ce0bf40e283bf12fa30fc61d8309187925f68158415204d0986004870706920d6c045823b015a0724057934713260d4413481a702a605540dd8867004e25ac4eb83bf0b9626c43d289c4821f00ac0188f22811707241ad835104d2022c0e480af04c2264c087426186920d4467d410f801225f41308c75039211cc23b931f032a26ac383810f135e26b421a804510cd26be1a48351077d26b6383856902a2395c21a854b288618ecaff410f8012183c057815302aa26ec4dc89b51882009c1028673021d26ae0a9814f0ade05540d389ab137626e455a8b471aae310401381bf007e34a497c80b11aa614847c149ab8e0e0d241a883bf015b080caa0408b98ea0724004897d04c211cc38380af02a6053c0aa815108ee4c7c0cd8119141a32d44dd8513027605140a0808b135e32cc4d88d4713562f245a289ad004e15fc2d285c106e200a402288b1187e4d1c0df87ed21c2349c0b1816100ce01ec056934e8117054c0a7835106ae05540a88bb704ea2f4c5a78d6b139a272c4e38d81139216bc1c780270afe17040148045115e4d1c95d82fb21c24ac40bb8d3d00ce03b40454bb7997e1e9c65e4a0d82a605544c981a9268e28341378273132e34ac6764a0d932606a40a88a0d04e2336c5db86c901263d82506c15302aa28347068d2b804e26ec0a0804499f718fc0fb8201077d31d600487070692158435d8c750efd32d665a8d5904ea350a67ac06b19ea013c8154cf79fb23f3c317938699eb01ac000804f025a417a678c7c7105e33c479a86f7280533c63e3882f0f8a4c8c114942d04f61bdc8294c7580121c1c30786b90bce19ac678842d086e07241a8856900121c1c985815502a6183c35c85f10be6009c2f385ef12fa15842b78c750eb651bc9b0850905da081401f81bf2bfa1ce263ac35b03920d441348cf1085a10dc20780090e0e05540a9860f0d7217c42f980270bce25f413080af0692053c2b483570ade0544283847d021e0efc63a819a821f15bc2b485070052054c0a781510402080c4c98045027e066c08783b521c201ac3e287c7264620bc13b8cf519ee))))) (q (q (q (ReplayFast.packedGroup 6 0x11c007834902b603dc3078c27047600cc0e8416f9da63b641a883571dca0bec1698c3c80670a4c2b0856f2a7e54ec15c8ef11d9e133c780849f0132047c01989c1275e02ea0adc0ab1dbe022c0018eed00c23b64126835106b6098c763834904823be41178c2681573b7c04580031dda018476c824d06a20d6c1318ec7069202ac1208ef9045e3302055c0ab0c1e000c776863d085a2632055c08b00063bb476f80611db209341a8835b04c63b1c023800f0692053c2b081511dea081c105862b2932204c41780ab01c63be430d8159289a09ec1da82210336074c23b84810572236a0acc6eb0dea3bf4321941e81c708bc37d827a8157022c0018eed00c23b6476f8ef529322044975820b040e0d6c0078349028a04fc1928ef11d9e21647748425277e0216992845d0481000e04280ab1dbe000c1288efd0c8a091c4e38ef107ee0f0c76380730116003c1ad834906ae05640fe81ff1dea038c3108b7308620fcc9fc8241097e0b140e940e387ee3ba407185d913890566322808b00ba3b4c7638edf008e003c2b9835b069215841ab823b1dae08a401a81591d9e056c772820d28021c1421b8ee90f5a072478082c31df2118414d844d198d056e0a9814f0286080406b8ef5092e12fc2ec92e51dd1056601a8229033e02643d488032b2e547477a82011dc9021676f80031d8e0d6c1a48151010a08ec76b8229025f2e940498c2e81371124423408581563b7c00182511dfa091cad180851dea0b34322808b00ba3b4c4e38ef107ee3b1c00f809b1dd2176407192f11df219ec30d86e127321e1438587510e9a3c12042c08b001e0d6c1a4952729da0902001c085011602ac0f089c71de23b1c04d8ee9006e000a04dcec71dbe022c007835b0692053c1ab8b7308624fdc9fc82411df23b3c780822f2a2e3b5c164895e8007022c76f8ec707ee271c77880ab00ba3b4c04281e103d60d6c1a88269008e000c0f7801d001e007c0978473013504be1fb80e31dd2172c0398483081e10dc9788ef51df2180433d81591006216cacb812f1dae125c30d89670d6a074476795f3050e3c020acc62907864de43ea87a907fe025407886ff13f1038e77487030e0a3be477a85d925e1026e774808b1dbe3b1c1fb89c71de202ac02e8ed3010a07840f5835b06a209a40238003078601cc00785730ac2111c23c846101c603dc43e87cf0f52174c0cf83db01363b5a07bc22113b9038e42d885f0f521f4c0cf80871dae0884ae540038b9601cc023800f029e000c04c8ecf12ce4fdc0a084c1092e3ba47808609025e216c3ea809501c603b4549409ba68e176477a4085811602ac02e8ed3138e3bc41e18ec700e63aec76f80470292172c04d8119028a05047728ecf013200cc0ad87a9001a1ebc3d887cf10560b2c3eb8097012a1194231846702de3bf40d1815901ee15fc2bd808481ef170407b88ae82b300cc11681590105068e76f8195076e351a07bc645108e138407b82d1108a089413d82130dd619d4371415b8292053c0a881a3034a24cc4e1894d02b2056c2d285c102de2114457409b938e3bc42e5808b015601747698ec700e6011c0a7815103360ed404d80970fb221ac13e8efd0c5e2adc5e680e9080109f604580471d8e01cc04b87db106202ac76f864504fa507c76f8ec706b60d241208ef9045e32e204dc9c71de2172c0a8814f03360ed404580ab00ba3b4c1fb83c31d8e01cc76f804706b60d24232846308ce3bf432288ed1d9e2724381827d04823be4416822f12f2026a4e4cec71dbe0d6c1a48151283e090477c822f197e2ecc54e86fb01ce047477a8cb11dca10dc72b48ed8b96003c0a7896727ee130424b8ee91e0200dc304812f10be1f4c417827d283e3be4117844d10f909f6375870304fa08bc77c412f9dd20f741ef840f0bb2111c77a8705090502ae4e38ef107ee0f0c76380731dbe022c023800f06b6053c1a881511db2098c03181a10c6e0934070813b0b96066c1da88ed08ca118c2338efd13921b944e58111059a077440892eb025e0fe404d8ecf12ce4fdc26084971dd23c0401b8de481371f4475d814900661ebc04d8083010a08841178229088e3be476b861b00dd026e04d815b0156211c55e89d7915e1702097cb4b157635e42bf85c111661fa409780332981272e2b4835109f61e3a4e4c6eb289923b6126863711da025c16687d9022221aca9949c78116272c76c805d1da6137428985690ade0fdc2848ec71dbe0d6c1a48151138e091c1288efd1392090477c822f177e024c67f49c98c8a26fa4e3c08b13963b6402e8ed30a2615a42b783f70a12271c0f089c909ba3b1c76f835b0692090477c822f186127261ad835104d2022c0f0805d1d8e3b7c023800f13ae27244eec2292b963b5a4e4c92f1dd2104476984dd0a2615a42b783f70a1233ac4e4946d0871275e1ad835104d21c0c33d808b03de078402e8ed309ba3b1c023801d001e007c1a48561044208ec30d81d113921b2e36586b49393111c22e8ee9006e104443e87cf0fa64de442f93f307fd271e045805d1da6137428985690ade0fdc28489c71dfa119c6b349c78116017476984dd0a2615a42b783f70a123b7c32289c71dea105c6aa847f1af6507c37d8ef8938f1914045805d1da6137428985690ade0fdc2848ec71dbe27244e38d549397022c0ea835106b6) (q (ReplayFast.packedGroup 6 0x1b2e7ad84211ea10d5e2ea90770f86098433c8f8884fb01acaa589aa8347068c8098f1b01163d2c0308fdf008e002413e954710d6406a13ec40f0842227480341a38116003c004861b039e07441a8835b00c2098c02f856906ae05444358993174e068c62688db11c6314435186cb0806191c62483050f2630f413e8c5291c71e8462581990f4630fa365c01d003e00241a485610d95236e359847718a21e84625489d88ba4c92435c35101160d6c0308263001220b633d86430e061b8a415c9af1fbd202626d86758f0e3a9a296c6f31d29132667e8ed6887f119c483424382a605544b541a58dca1e3c072c6410dc5002677c81a5209e090c7eb860d01ca103c0049067087e0c0c46584c9086e4f0c84544c9834a413c1218fd70c1a00f4072840f087e1f1497583dd092e1f0c9bc93230012419c83d8439281e50cc84f90a50c221c3c44e8738887f0024833804f034a413c1218fd7007a03941fdc40f00d500260d2904f04863f5c01e80e5081e002403583fb1f1a090c7eb80e5034a413c306803d081e054c0a787c525d64c8c1ee81b5092e0a4c33a80dc8013011c00443fb84863f5c072842b20f60694827860d007a103c09490572a3d090e33a81a5209e03942078243211610dc2168ef920f6419c018804f07f61324a9d9575206a07fc096806d202e3fcc3e186e7087d1326072840f0486422c21b907b085a419c77c804f07f63e3409481a5209e12742b78561099a18541a4852d214a1c3c976873287f70394121908b1df210b4833804f034a413c018843720f6103c84f940f10ca1f341fd94a51f190fee072843720f610b48338ef9081e0694827909f281e21943e6856f0ac2132c0278031124a046403642439df206948278601034e03942078153029e0554018824320ce0f2c215802720f6011c02f913d1f6e3e34091806d0f8a4bac1ee940f092e242c84f42438c520694827860101ca103c7998f5f2a960c0c46586550dfe405a0ebc04f006201ac9c387c50f86119423192eb26f2559c3ee41a59e66039477c843120f6075c7c68129034a3f5c0aa8153265e00ac2129067009e10cc8458629081e01b43e1937929463edc02e8f5f105a3fca0ebc1a51fae010c0728ef900561094833804f086241ec219908b081e054c0a781d700da0c0c46588c1213e132448541d78086039477c843120f6054c0a78119025a035415b9034834b3be401581a51f1a01040728ef9005606947c684332116180c2129067086241ec207814f03ae427c46088c52af24c1c9918fb70232238c0da41d7834a3e340728ef90866422c301842520ce054c0a784c901ae046498341a581ca3be4219908b0c061094833843120f604a498340e581ca3d7a076c60b05422022072c0ed1fe603940eb904f0116003c1ad834906a20d5c0d28fb700be3be4833841b0832422c83d940127f23e3484f83fb1fae090c16482a1202e098c126960f195d0feea00835b06920fec120951687f70d6c1a483570406090416293be834b069477c802b1e6506960768ff303ae413c0458047001e3be47998073202e09342ea87c300ce19e408c81231f1a069483d40ed81ca075c827808b008e003c030805d20ce3be47db841b0832422c83d86130c7e50049fc8f3307e23e3484f802b023603b423c866c81db07fcaad8fd681cb075c827808b008e003c1ad834902a23be4415806100ba3d7c8338fb70786405c1208f330056552c03987c50f864de41fd81e503c203b44a78bcb17c62ee43d7826f01ca2fb40ca8a8887f730aca8b960e81db0f0c02381e503c203b43d785d728ce26ca076c0ed01de34cc04983fa90573d7c7f98ef9011620ac7db805f20ce18dc416d0171e6641bc456482b9fe63be40458047202e3ccc126802b2a9601cc2ea87c283af022c4158ef90062405c7af806120ce075c023806b0f8a1f0c991937928d2426c41685cd0c52422c38293471fae583c9bb482d811620ac03090671ebe075c77c8031008e01ac3e1937928d2426c18188cb00ba3edc1e885730ac2528c83d85cb105a1184241482d8dd61c14a1f908a9057405c0eb808b008e3fcc77c8031105a20ac833482da02e3fcc77c803103ae022c023805f1ebe3edc126806b0f8617540398f32905718dcb0e47d981be22b20ebcef908421054018841f2116419c83d81d71fae1834045801f001e1ec47f98fd700be3edc7af8047202e093479980732a6a175440141d78116017c7db801f001e1ec47f98f5f008e185480b81d7206a080ca9f41d7849a0484169932b272e075a13bc61d04ed1f5e42b93768f9f10541fe47b182a605540d48061004d1d36306803d272a4dda33ac00f001117560d087d50dce07640eb80950baa03b43d445d9ac1e08c47e345d38c8e102a270c5fd0ca90b462b482cb86a24c2a13ec0f10e8e3f02116d0130836402a109c4210846411a0e4c0612a6d06960a9814f27e9068e1a4835b04821aac1a8808b00c2098c2b4870313264c2c6288c5309021e5c625416f99ce3cba0adc5cb0335056601593888007000c76540f7849e51e49f340e38c1e02ae31c894880671bfc13d40039d8e3b7c045800f06b60d440018eed00c23b64131824d015600cc77a9499102620bc0718ef901ee056413d40339dbe022c0018eed00c2017c1a8835b04c63b6412680ab02de06847698ec700e6) (ReplayFast.packedGroup 6 0x2401980af01df18e433d870106b60d449ba94ed0c721c0433d812f011502be0d2804f00d61f2442187c326f21b9c3e2808b0786025404380090066183c2b9835b0ad20d442b0856f04d203bc31f805d045a17342eb862f1e6a4ca47dd92a300e61d343d781ff153202640fa8293015e0b340908310845b013c03587c326f24e1c1ff822d1f76137421b907e845b119c7a1843709ba3d620d2c0090066038c027806b0f861b9c04a860f0e0e56b4077c3f71056264c95540958012021c04a900b01de00cc3078707027a401c0d28437201e00c4805804f0ad215bc045806b13b21f0c4c590230dce4de431d93690cd63f7c0f2805d0a121d7a0d2c0090066021c09e90070062025480580ef009e01ac3e1937901c6406ca348f4a83471c1c2e58482827b10cc55340ef881e10546744095810e002404a80ef201e107c365900681df00cc31e8435001102567a583510796021c3d8835b04c63f7c02680330c7a002478d9547285e406a043c00f011501c631b93b48067068c04a807120c63d548058f27001203bcaa587c30dce52647f487c7105e186c045800f00663c9c7aa800920d6021c077c40f0842227482140878dea332a038c009012a068c0458047001e021c20d862900e2017409e802b00d64e1c3e187c706064de441788cb034a3d2c7a194a31eb203bc7b08b73148d03be02e8f430d8203ba0d2c08b00ba002430d800f08ce03bc7ce8fbb006719ec32287030dc6091c0f081cf044200ca077c629008e0754004861b003a007c1a485611152528c4918149034a41fc82390870cf61c0c22e80ee834b0754491800f00122dcc80390530cf61c0c37181e10dfe328a0a4c601278504f6314841b0012052475e8f091e2204f43e287c325d64de41fe83ff2946118c2328f2b16e6043cab78f22827b3c4413e94ab1e3d01c6314841b0116011c007800906b60d441318071021e00ac78d8f091e2e22fc47488171e6a21bc33d870316e60ffc0728f2b09b63cf2038c35106b6098c04580630c52106c02380090ae615a42b0856f02a201ac3e183030dce4de446583ff09ae06947a58f4727ce502c99482cd0cf604440388f672b060392038c06b0f861b9c4ec80711eb204f47a741a5883618a4045804700d61f0c9bc83ff09ae1b9c1a8835b04c6018c004815128d2069480d8fdf0cf6502c38182cd01ca044481189d900e2403c09e9002834b106c004856906a252644d7867b0e0606920ebc44702df18041ed40878116011c007800920263cbc7ad802b09be01ac3e186e7010e3ecc02e8fef0c6e22b2043c00920263d6c797808b001e137c4a5908f012a068c07080630c8a021c12389be810f002400784df1296423c322867b008e186c00e801f010e08840e78703025f07843714087801219ec039802b0692158403587c50f861f1c3e89379105e021c454827b088e425c37580efa6a61ad204ac1a30116011c004835b06a205449ce895d02de01ac3e287c326464de411683c3025e091c13181eb04d201740f0809520263f547978f5b1f66067c951822900e61ebc2e68ba501de0ffa04ac3c30116011c4ae806b0f861f549bc939d0c520ffc0eb8f451e2a3e64039809501de03c44b187a883af022c023806b0f864de431483ff07861f543e2819f03ae3d2c78d8f9d00e61ebc077809483af180c3148009029249b475e8f0903ae347a116d06320161b3c4538fce825f022c097820703d2011c4ae8009034605bc03587c326f208b41ab874d19a6102493686f51e690d5e4df8008845b022c10381e900ba011c4ae8009034605bc03587c326f21f14991801d20263f547978f5b1f6650b4951894b1152412c305908f212e536c849416fa73a022c007822d09be418c7938421208624bc466412f92ba4e740d1808b001e00240a88357081205bc26f86cf1eaa04bc61344df8836106420a907716e6412a0b7c1a312ba0d5c20485730ad24e740458047029e15842b7806b0f864de426f880f02de1d347e8480f965a309c620847d08e60dc462595f7188505be045804712ba01ac3e29323081205bc3648271114e423a0b7d39d0116011c0a8816f24da08a40978f5a8e9b3d14a348fd889bf25746178c4519ee08a4138816e881308b48058f4b2026406c3128467270d0d5e0d1895d273a022c02380090cf61c0c4978357045a404c803806b0c021f1497583db0dc6111c2ee806e86af068c004939d125e1c0c0a78357165a309c62683710d9e102413a8415187e31040cc84731896310cafb8c4486af4e74045804702a20d5c0b78c35175e08a48e18f4486af09c437f90631faa412c20a874c8347022c03081a3040e0d441ad8263008e003c004882d0d960d5c7f78fc51fbe3c5c26f8fe48d97109455343578116011c1ab901b211e3f6479a905309bf1084936435792ba4e7404580470426205c181806b0d96095c6138357081210844074357a026108480342138c624f9c4c881d883470d44045835b00c2098c02f8047001e00240d1820b105a0984109901b200e3f7c7a590131e361084aa3421384260d5c7b08f5b1e8e534c7a8435784fa1f0c18186e711960d5c45f9559211d0d5e7f78ff729363f92130c4251139084e004840f113a043c36583570842084c7f28fa504c222fc7bd8817060619e21abc6cb021e3cbc7d98fef09be412c039841f06ad))) (q (ReplayFast.packedGroup 6 0x455a765c2c11ace073a763c61b0d6d078e0f182669d831dc4a084105891614d42c883e1099503fe08280ff004d3af61bb92fc9d7709a4131864503f12f465e88e349caf16449964d579aae3ab2706d2d10b36053cadd8ceb0cf61e426f2c5970f021a846754d579aae3aba6d7c7fb1adf1fa40984d678582187c1624d578f3238d2499c289126535561088d28997716ac28b8cba93b30b0c30d89d88aab148c1e984a30aaa113a6a9d185046245ea6a7c1d505f9350e2dc817c9a7b33ec71a4d338b7204240be4d2b87260e6c7014d298d92271a47cc7f511f1347e1d283be99ff08443f94cfd8ada157c2664cfb97963aba67bc5bb259110d624385ab086933b62c28cec99eb234c4634cf18b0a0d9c676c0b302c10ab6156823c99d71dac91987910b7619045d24ce986fa0afc0b54ce78bd617c436f4cdb90760b6a669c37d0e5a1ac43be4ccb8d561c22663c375258132ee2438434996b16dcaec4cb38cf625aa281c321077d018e031930b0f1a140c0884ca18e7e09aa63ad2bb17c523e647c8776988f0df46234c498cbe17e2623c1c70c220b0a622c83b0fd5310ead195d70f19100636484009877494c92786ed24a130c62078656985f02a416449c9875e2722615c517258d309e07382de97db148c74940d18b2a03425f1c5b126bd1d0e3a187450f5653325e8c9671d592f3654b830d18c92a262dd83b115111a6e1c08b4a8d330d9c1b28b3a8b9f1a6c2e7869897971e747554337866e0ee25e4c0cb058d2ee639f86c10f112ede0dc823e93931b7436d89c897671ab411f4ba78d5656ea5d2d2c926a52e3606382c096971aa43c04b4783da4b6259ac77104320d82584d2bd02e908d611a8abd903e1fc255dc56512492ad602e81f6954f145c7494aa58e660b12066c0c1019a009a54fc5af26bd2a76700830d161d2a661c6838f17a12a4e33d823c951b1774a2b4a8991ce01740be49c186aa0d1c1ad89c0948f2c240788a8c941b0d541a382c293f32b646fb80e917d12776145871893b30b0c162803f039d272e2c3858b16f127261be92c325a20a2c2fc49c7a6ba0e64ae2495d8eaa25724e2c37f029e0a244e1c3af0eda1d543a889c1a5a253fc1b049bf871e0e2c5f449b78cce1c224dac1b9040d26ce0788170935f17842ee875e9357234c403499186c24b4410c85f892d70df44b5498b838e08fa4bed2bd077125e601081128e2b1c542fc496b847a0aae155836092cf1e8c75549638b760ec43c940d181a205aa4afc6dd0bf125763a885f8929f1234265494d8db6554a4a4c851077124ce1d48360924b0864343492390020d5a427c0f10b5605d2410c84f1041242e0dc820c92131b4c36b85f8920f00e4aad42138826084a0d1c4230345138631584e091db0dc4afb48e9809a2a92152c36b0549217620e885c91c7104c9f448db8bfe3152087c60b021d1f3e02787ce82e716ac0b94679805a19e2466c5972bdd22fe1b6956091770df4abd48a9884653aa453c03b2a3d014e02993fe90830474420486b86e2160a19dc375067520b602d92aa9057187cb06480f8c7a4df23eac41f281d0a1e01d82868f6304d4ae3474d87963282367c0591151028615780a082b718740ad46cb8086545a336c59b2bd5180e030938e8baf010c9df45cd875e1b740f192d88b071624b0544df8b124b34b0544c9a64a08ea067c0cf02d511962c180b306ea058222fc1df2771116636c8790886b4d5c0ba4409869e0d0c11e43f58b5603a40ba43e7874e51921abc43d0b02155a19fc355068a06e411e433b8b16058a188c6b30f010b8e1d786d90f190b862d7878f0f160e24360890102ed0b3e1d894ca84fb0cfc1c5827d077109fe1c5826f04220ee41a0827d859e0962116c45908be15d2109c0310c024c1c3148601278600c446288c325d64de41ee85170fb9076e171833b05c102860508908834b0134a4441a38c0253d4a07415b80820fd20aac0e901d62faa097c6430dbd043e15081b481df1bcca1f40e3a7160762057c2d303b502ae22e86b480670c9c10240038066000a038c05b00e1025602d88e8810f00f430693768067002401987070012021c057812f0066056c055863f01c6055420780950c1e0d241a893470cda1eb410083bf0116011c4ae813d01de13244be811900ce1f14678932304a255547b240e3881e038a055c009006602bc207860f0156002404380af025e00cc0ad81a3012a0554127810e83473fa420a8b731fc9056e09e89ba821f02bc097835b06a209940048033010e04f404a8155021e1c1c0ad84151fd2023c02693e7102620bc40887d1023218c4207860f0ad2068c2e580ef088e3d541da808b1e4e21f403986710cd2152c13f80630d9e4f2431d810b04061b14839879312fa0b546a0415b86b60d4413290431ea2119c37b8d6a82ab41ac20a841920a62dcc83f412f801200cc31e80af081e2a7a077c14f02a2056a057c095010e0024019835b02a60d440aa8707021e02bc1e587b1085a098c4168993136a3564013804700be0d441ad8263132626cc4db806b0f8a1f0c37387d50dee15cc2b485610ade3cd47fb932911763eea057c569015e15842b9856f001200cc043813d20863c9c04a810f0116011c03587c5264650b47e887c30dce1c1c30780ef20d6084c1f38fe8815f00cc0578009010e043e09e810e815f) (q (ReplayFast.packedGroup 6 0x164426541b7836e0f7a782c01b1e094c761d28377077d4c6e93f877524f54c668978775226530e63488c38a60f057c982c8850b814c061bd877ca5f315e42cf94072bd14afe2c68533257d4ba6b0386b50ee25252972ccc7282605d2963c8bf28260fd2960c37b16954ab61d7878ca43f18f4202518f8d42554a8c1c093120134a60498d2883f30db40b041cd8396073400785dd03f12f2e3cf8bca93670e544d945ad8b4616b24a6c21d1299272e2be89ca821f00e4087482786da580a2eac35b00061a241a4824084ff209c13f405180a21752426c3971099138e1ce84e289bf0dc426f517f955a146c68850318a4a51ea161c2c32ad60b02815d02b22fe463c1279182a05740c4815921ea55703440cd52a986e2058a951c5a30b4a167c60b5287871e0fd21d9c3b306c149b632585f8a45f2c5c915c5251ca5470e9818506a37742ac857d11b215e44b283fd07f09a5102e2ee840aa30b15ac2ae84cea2af0e043c140d186fe0342499c151126518c61278630935726ac34a50aba15649e420a9288a27b42ac88d90af8826448a855c41b084249ba854c57b0af238426b0c57b0af23582851d00d1dc640548519008a14b186c35e50a3809e238a84fc6890005426e99283ed26a218741635097a0c23cb4779907d02b241e2318c6312899424e30983f29c5715f42bc8e2a9c4b1d1c7184ae1a1262b8428d8e24a127148428a8ae2a11f02cc0984b778afe15ec2bc8b769a830e646a0508b9d4e145474e5087870257cc3c1505f834e417a83fd325058d41ee1f880150bf141de14483ab05f530fe1cc8c3ea0e717942f986bc8a8717742a144b9a64a12e2837c57d0afe15ec5bf506b869a4eaa803d0070a36149472444b9899a0afc26544ad897212b24c8c37d1321419e70b8ce310d62db250eca1d0a3e2922831c3250335417e0d48204a0b71fb443550538c320fb27bac3ab0ea23dd2158c7f702e90aae15882aaa09f1db414494e8a09726bc97750479ffe2c3428a8b02a017402c71850438a421494723503b8c2a533a70cc57d0af6386281ad2bb26bd40c6128824d245d40ae12b9252a04f17a42ee8732a0472a3c2908c0ea03738a428f8e0e85bb0e2c16e501795d21484714500b8a2a38a2803cb0d0a322bc2552cd671549400e8e89109023646a27ffc51b0a423a42273c59f09cd3fee28d8e3092f300644bc4ff78bea17ac3af4ff39e723fbea09884e84a70e640a682529fd317d42f187389bcb0ec46f24fe587220e3c60e458381021a442c14fdf83222d627eec39907e9028e0a880a302f93f6633695b72b753efe30b86b89f3301742844f338b264d6c3bf4f2b816e3ccc79c48ff850a0db40588be31e560a8a129d2bb107621140b8825305b5096e36385b1029a0a141cb876904e23e9410888ff0ff2096a411c7eb117d096e41187891f7e096a172c36105ca098a5d2c14f17490316062816a93f3291c4fc4f719ee23e625d2c59b17493ece1ca8fb29fab187c39a4c11863a0c84148473b8c3e1cea051c0a306c1291e6088a46851b008414692869c1b0ec40a7876d070e3832179c2ed0655028e17980a28e2b4b2438a85748ec31d843c74de582a21db49688de48147028c7ea4fd79b7e2b2428b8dc69fab1c5c1484fd3850a3cbe1ca8f2e9fa3052c0a68b249e97039c7a54fcf8e361dea067c5950706033a7e6c16b1f9755d411d4b8b81622e2a7e2c5b927c13d9e1428f669eb33d646e74fc186c60a9a7dfc2d902e920763fc80a910393eee884910b082e441a124c24905b53ede323937e9f671fec41f8c269f530e541ce8e029f4b08441b587b2984f0a141858c269f3b17a49f64d4f8aa64d7a40ec835054d0a5e18582a68507004401080da846720743d98297046509663fc87fd0f6620941418d4f04b13dbe2458f6e9f331c4c4af4f91861225f27c6c1bd047d31263318c489f13186c35a4f6786da3d9c79c4f838d461ac44ae4ceb87621db40a892d119d64bb27bfc30b05bd33ae3518cea9ef70db40588f33117d3cf61b68f3925ba3cf27afce351ebe38027bac28f05f9306e3cc8c1a9e2f3c5c7004f718bea009414845ad8b5216b473d4f6f8a6e133a7b5c7ed1e712e2e05a8b8a86230e141884cf599ea1a5a7b3c0b71e453d9614682fe9ec31aa43bd4f5f8612373a7adc0e902613d6671a830f161d3d56387875a9ea30dec3bf4d33873e0c741df4bb98c7a17e255ec3a91a65160eade8abd0b05240e1ce85b10742077c18e8f510ffe240c1df8345068e0bf45dc82649ea30c747a7c39d0b6205d4070845f88be0f9a7a5c39510760b6c7a3c1d504c5117e1aa845e9adf35bc3f74f4583be4f741f34f4384460d027a0c615047d3cf605b95d49e730db42c280b702c1213e1ca884e9e6b010ca8d4f338fde20dc1514f2f81e216ac16f95a902e93cae41b87fa9e4f083c4224f23a5ba0a9a47cc58b06ea23e419d4f1f807e4d9a78bc7471d3d3c565f18f11a82621aa4afc6db12bd3c3632286de9e131e747574f05801e035a4ecc38113b21e0a765d3671d952e360df8b8c9e0316c41ce81749dfb0e0439785930f052fb65878bed1c952a7654e8e34979b2f346354ef99e061dd477d4ef587160ee2608c0eb01ce3042772c5ef0bce1d7a29ac53509160f8497c4ed9abb21e342db8ed78c921d7a769c1eb04cd3b3e91b91f70462) (ReplayFast.packedGroup 6 0x4d423ecd395011e01c41018ef71fe2013480a877106ba0d4c3b6904d0062098c7ae86e90c461f629cac08f00e2080c9ca8ef6a73b00c49a753959fe2013480a909127ce205c9a8c3032b023cc2969c2b70bad023e03882031dee3fc480a835d06a6103c047904d270a107c83c89df04ca42441278ff106a60d64203874d1f6a0c1484c82d91a7d277e3b8835d06a61db432182630dd1023e207807104063bdc7f89015271e52c49928623088e023c9699065083241e425f889d1e62277c846822f10263d72969d4b100e2157c2b689f70bae0ae415b93b5099d023e9c78621079201c41018ff11dee40543b8835d0ae20d7c2b383530abe0d640d38fb5011e41944fb8fb70c86175c182909904ca424415b832505b2093c7c5811b1561023e20794b10086080c77b901506ba1dbc1a5876d083241e45b984bf04823e2c4ef85d702364f1418c808f21324b4c8484df996e609024fbc35d06960984120407180e2082a4f9c11927611986832806b00ce103c9c28419024e52c49ca907881bf0134233935080e34e7403880df0cbe18ec330863913e627da6f3cde7061a383a4fbc76b0eda394472987951c9927ce1ac835305fa069c30a8bb913ee52c44f98df920e927ce1ac835305fa0d2c20c83bf274e500425e82c527d227cc7f08f73278e3ff29f4d0251f2e42cc9e3c3b7053a369a9d3d08913e63fb24fbc35906a60bf41a58a1b27aa13961df89f281bf069c30a8bb9273a01c427287710ede0d4c1ac938f0bf24f1c8228feb0062037c9e493a705fa27dc83a53a78ede1db49f940df8ede1db406f87590eb613ec07e93e920c1037e7f5804d20ea037c9d353c7a78e10549fa876d14ea1dac537879514cd4fa6096892aa78f1dbc3b68fe70c6e4f1c82e87590eb6135c27d82cd2792502c9f887dca78f4f1c7f3539da7d201c427281a71dee18549ce938f27d94e7676d8ee306ba0d4c1ac863b0c720bf47838265273a3bfa9f6cbb91dde3b6c3b8876f0eda17e49f68f0701e64f249f9c4fb0eb103ce31b805b0ede1db43ac80f30eb54fb676d93c786a60d6439f82d505fa27fa5dcc7710ede0f2c5dc50418ee215c41af85670abe417482283cb1f6d3f8e09681271f0d277e015802d1e1d27369e393a6937318f4105407180e240a49c7876d27d240cc32f863b0c724014820903d0dee523a038c20b1dce4fb481684151fc60d741a9876d034e185480289b90cbe198431c8265207a093c0388d5f0d8a35624dcd0051fc61dc41ae876f06a61db42fc93f304ca40f4127807113be26e4362866713994fce9f993f58cce28829f9c76d19cd4fb63b8876f034e0f2c9f490330c2a2ee29f4c64f0415420e01585fd21054f767f38feb04c23fd2477c04d11dd4f663b8876d025d4f3e83090492102190c9c753bf88425622057c04d07961dc43b7876d034e4e3c2fc85fb0c3e4efc9e780af0ec613dc9ec40af815e3f0a9ecc76f0ace1db42b6875b0a154f3e9df876f0eda3ed484c904d212a04843b1803100da13dc3e2907925d61f529dfc76f0eda4efc84c904d0ec6107c27b9078a77f1dbc3b684230842417482493b989ee1d8a9cac4bf1f1514e62fe8538935b1dd42e74511a0f2106c77944e586b20d4c17d835d0ace15b410593bf135a197c31c863d04ca14442729041200240947e190b105a64e52272c35306b20bec9dc84e51bf30d741a98265201a3fac9ce906c89cb0d741a982650eda4f3c7cd8ff905ae139469f8dfd0d8e37e29e7c2d5279e3ef469f824f1f3d4f3e16a84e51bf54ee61ae835304ca0d6417d90051fc63e8c816903d05b213949dc49f385aa1dac3b68de11c0e1e6470449ad834e0d641a982fb041618549df87710ede4e3c2fc820b135a0f2c1ac835305f610dc4f98a1b279e4f567839075082a41729e7c9ff05aa0b647d14a1b9db63fac20a8fe693ef0b544ff49ad87960d641a982fb13ee3b9c7f18fa3205e40b44d6902893ef159c2b683cb0a22286c7cd8feb1fda400426d82d713ed286e1e593c914363f0c7d894451f55286e16989fe935b00c44d649f38ace15b41e5851106b20d4c17d876d13e6286c5128747208240041698fc2a7934f247799061082a41229e4d3c91dd6106482253c98822107c77753bf8ede1db431d875aa773093c69c53b78de640729dac4f921cd4ebe37f93a39a3636241378e38a73b0b549cac24f1a7d4e463b8876f034e4e3c2fc904d0c3e0a1c84a538f8ee21dbc0d383c90c4217e29c5c3cb0ee21dbc0d3938b0bf2188c321938f268641529c7c6010cad4e3684e949b20a14e2e30d861f11ee18ac7fa8ffd0df64ff247bc8f729b242829c3c6590dd61b92038c24f00e14e16832904d082a3bda9c1c6010bfe416242bc857010d4dde1159376a6ff0064222498393060a0243fc87f0fea21aa9bec60108264f0a9bac49b0c121c8a9b9c62b0cad038e31580e284a70e3c1b182850772094c428536d816635bc6764d55812635524e4c76d13914da6073935f061636ba0dbc60d036d4d9e018862927aa50fa9abc37d25862cd437145018a02221a409c05310fa1f4c409535180e6095c04b534f809a01aa46ac637274522de226803711aa22da99fd28b0eea4a3a931d3e504c544569339263083e4452997d1050822441a996c415241d397e2b5855d0995341e68386931cbd4cae2d99568a64f)))) (q (q (ReplayFast.packedGroup 6 0xd64218815883cf010c0ff808f1dee07f41a58359081e104c20b8eeb1de605660f394b0811f0fdc02181fd03fe0d2c1ac808f02b2103c20c9385296241e40f3c4bd097e0b149c34159808607fc047804f07ee079c43887cd02b200ac79841e7811e010c0ff83fd0ee21dbc1e486212732079a1fec04303fe023c80a81fd2066013c1fb904d006205643e187c726f220bc05581e7a12251a47ae4159808607fc0fe8661206502ae3b8876d0c8a1ba4a0a86de811f010c3b8876f0c52106c04783c90c424e640ac87710ed64fbc32c86eb03ce4d0c055909c83cf1dc43b580ab20310566021808f271e19240f481e7083618a446193790fba135c4658303009e01ac015802d07fa0384000811902b10ff679f86cf1e25056678793331e25023e20d8629009e010c0fe808f200a5674814408f811e106c314804f0eca0564018821307fa3b1440681270981212e27d8070901b408420d804f0dfe4d9a1fec04f0ede1dac30f83fd057e20349df87c525d61ccc24b87d8901b084c018841b0c52013c3b281271d7e13069be88e3118a230c97593790fb205bc3ee8581090e129c21e85a710950ff63b7876b1fa90566047905902b204640968127024241247be8fa7098220320acc08f20b2187c02190091e4a106c3b7876d005600049c4830320a2232c32c93430dd64154673819c82931dbc3b6864905f21d8a047c41b0c52013c02181fd011e536446188cb26f20c0c3ee83fd09ae000481487710eda046409381211efa3e9c46c805d013e044c7a281e71ea61ba42339054811f106c02780312926525a038c76f0eda19243ac404380e2023c0218fe11db605647f384210e763fac0a488c525d6010c0478edb02b23f9c21080711ec63ff43ec849711960c0c44e48ad807e4d0239dc4210e763fb47b18ffd037e400446d88c511964bac18187d9092e22720dfc76f0eda06fa39dc3cb08421dc42b8835f0ace157c0d3873b20023edc30d861f1fea3ff437d94fd0fa91cee210860100621dbc3b5862718aa22544628f7325d60adc3ec850f092e1cec7fe489d80621f541438fed1ee600fc15b814301b6027c9308f9a82b3010c0388fe1011e080c1ae834b06a64e3c0ac8feb0c8609947fc86f504c209042eb83210e124e8a0acc0431db605640158f1882b3010c038808f1fc23b6c0ac8fed0836013c9c782030ede1dac035938906063fd4465845d1182150c7fe89b51fa90566218889d1e3205647fa464d8ee21db43744043811e010c771864d11861b9ca4c8ecc902f104c14348118ee21dac37586fb01563bea326c0430c9a3bac310808f0c561dc43b5881127de196477d86eb01552046021864d1dd601c4771808f0c56103c40886530bfe3d8c78148118df6227477d464d80863b8c047862b0c024df43298eef0dea277c77f41bf8c8e13dc3ac404380e23d8c04781bf0dce230c021841b0c9a205c181804d2b024e0c40888db1e75204604781bf0dce230c021841b0c561954375804d00e2204447e8817060656044568f3f0c823cda456c7710eda1b7c07990b09023106c7b1949720411936038808f037e205c18186e71186010c20d8f63009a560432688c11e7519360478071278617fc8428f57270d010e0df86e711862044975808f00e2010c3268f63115a402480887d5204122b69c1862b26e6194c21184210dea4f3a3ecc60108425082326c76f0ed619343ec93508c9b1dbc3b587d90c562dcc32688ad084a40325b9cc31113922b6326840f084a22b4834464d86ba0d2c2af856d2962133c12092d2808706fc37388c3011e18ac0388203034e3d8c32683c9008618849a88b73256e4e5437d8652a72b0d741a9906913be099484e87090dea093c6c4464d80e23d8c0df86e71186205c181881125d60134047862b0c9a103c21595811e5119369c1864d084250849df84970232425e2e5854c8c9b4e0c804904513be415437a8652837f013404780710406193420784230842106c84b8f63273a06fc0e081b906424e9c804904527ce4e529d3d351264a0f240d282470eda069c5b992b7274e11e437253a78e124eba95bc62b03421dc42b8835f0ace157c806902120323edc4ef9025203a1c2438686ed0a7219dc53292b6a73b4e749c39008a73b4f9c9c39045272b277c82a53878bae37e6021835d069637e29a8c5fd0bfe42841309070a12f40449f393ce8c9b01c43b7876b0fb2023c326909711960c0c9ce808f0c9a3da4a4c8f52a12f4e0c9b94f698c56013480486010cae00c4a494f638ede1dac3ec464d811e01c43b885710ede0d7c2b3855f0ed6069c1e486210c9a3d8c84b8fb7204a236c7b450979ec61dbc3b5900d292e3da63ec90209ec7232c1818f4d2a963c727abc2b91e751f6615c8fd48c9b01349f3808f29324e3c7b186431eae4e3c047862b293201349f3864d1186232c18195811ec619043219379295a0694123807104061db446a86e50e061f6484b84311e7e1d1c72947d9a8663da2326c04d27ce4e3c31080430792023c03882030ee215c43b7835f0ace157c3b581a7115a19343208fb7213a41b45b9845d21021af446089b51faa42b2326c8ad009a4f9c9c7864d0c861f62326d38f0c9a098484e48ad8df613823ecd38f034a091c3b693870c99023e0388203202a3bdc7f8808f0fb24e3c3119351102e22b47ae5351809a) (q (ReplayFast.packedGroup 6 0x41c43ba906887af103c0ac93250086023c0028615299e4f54130906d0f0e286c836835d06a61db4132944120190b563b6841520aa40248148787076e31ca130c63923dd05660478005081e19c400285710abe0564365870708c105661ae834b261d023e0ac8043270a3bdc8328419011e14420acc043081e00141ae834b02b24f2404286ca82b3056420d8413011e3baa0acc0431dde1084822808f800a37e4365404387ae023c0e1804302b24132021c08f081e108c16a83cb07ee00143b8857106be159c2af81a700861b2c3108f35271e4c94a58822102923edc14986230c86111c24b853904c2420485884bd215a1c3439188dd0dce4f6c2038fbc84c34e3c31194b3264a111c00286cb0442231446188d10dce098433b86ed0d2d09862b383cb034e157c3b8857106be18847db8261013a41f49ed84071f7114e69ee8ff90cee1bb467a853880870014824864d20b2010c7f3946300c2180c16694c709ae13dc82a905d0c4a194c386950280870754315804d13be415432988c30dce52b4166840700863e9c16c905c8ca7194c37a90088c9b0f2c1fb87710ede069c30f8f63029217e482090291fce277c31189cd0de6415216ac08f07960fdc20780050ee215c41af834b0ace0d4c2af8359034e17ec2fe81491f6e4f74326938320823d8c17e9029077e402416a83b718bd1936002835306b23cd4a589351057212f417e902f2112176e16a8c6687af023c7758159800a27dc365408f811e10840d383d70292107476d876f0ee20f2c2fc86430ace157c2b8835f1f6e3c1c779800506a60d642038ed5060a0b6477f8edb06ba0d4c13281591dc50f5e047841d0842103c162c61f0c3618041e0952d008e017c0308ed51db63bcc77d8f031d9a18ac4ef8eff0cee095c16281bf1e0d0b160d0870d05b2176c0ffc81903b9023e0e1808f1ded070e0d386151771023e20f840f000a0d741a99079037e42642038fb5011e518c7f882d913be424480a826502b3093c61e408f837e0d4c1ac93e50609010e3b7876d0c8e4ee2005d46312fe180a002c0430016103c9f2800b000a010c0ff8eef20ca108c210906102b24112005c005008607f40ff800b07ae023c81690650cc20b1430d861f0386070483490710c9a196446288cb25d60c0c3ec82870002125c4f98f80858b0f5c02181ff000a023c8328601201a0b14367872120d21dc42b8876f0abe3ca423088b7045e1134836898f27311c861ae834b04811b3e02181ff000a023c83281fd205a002c1eb80310ee21dac36788c511964bac18187d902de0004a558497088e04640938fab0d7a3e0448581bb27611b3e3308005011e010c0ff865920c91986002808f008640340ff90650ee21db437586f51e1a41b2260c04b02424efa218d0051f3e012c090865929164efa1fed021267a196480894351189023e0d38043029207040e1861f0c36192c1eb82c5001607f40ff855f0ada023c80a90052032079c326933d099610c20f3c7710eda1bac37686df2039023e0d38043029207040e1861f0c36192c1eb82c5001607f40ff87710eda0ff40f384c1011d079e02181ff03fa002c0d381490c36187c16283d70c96070c0e083fd037a17ec1e580310ed640cc84a908d1f6a012c090806b0f8a4bac9c883db0faa3e2c2239079085605040f3408f8cc21934850808f1f72236ca4594aa8cc33e8c025958c8c9b196446288cb25d60c0c84194ab1e250ff63b8855f0eda15b499e84cb07fa10c4260c6eb0df61bd436f909c87fb00c4819909520f20ff482b850e886300c4218903f205e53f42874431ab1e0ff608c93b11fc50f5e162800b000a010c0fe81ff034e4114814904d2012192c0a4861b20a21bec32c88cb06060004a55812d1f4e4cf482442c58016001402181fd03fe1dc43b781a7079218849cc814920da40b4832900d0dea056483094af0cb1079e5798aef0d262a8a0a4c7710ede0f2c936408fa07202748508659118a232c97583030faa52ac83e884b1f71002e002804303fa1dc43b781a71dde0f2c3258061271e17e430f94831e063bac2af856d1de6132c24d8ee31dce0d2c1a983bf076e38a2002c04303fe1dc43b7808f1dee3b8c0f3800b11864de40028eeb079218849cc8148800b023c02181ff000a07f41fb83d10872079c7738ee306960d4c1df83b71c1d04de3b8876b0d6a111c764803702dd002e9e1937d0cb217ec4088eea800b079c02181ff011e3bdc3148ee307fa3bac30094bf034e1dbc3b880050086023c0ff8ef703ce002c76a8137058a17e4012805d0276044c76681df28d2193477f42c58c8a05261628efe826f18a426b83ff00aa3b32005c00503ce010c0ff808f1dee18a477181fd1dce1dc43b7834b06a61db40d380590d9e52741ff8f0709ae19243b185f9077e077c1db864d143226c43668efe800b010c0ff808f1dee0ff4775860103ce18a477181fd1dce0f0c3b7834b06a61dac3b685dd0c36187c0e181c11df63c0c47b86fb118a4bac1438ed100160ffc26b80051daa1b3c7838763077e077c1db8ef90c9a1c2471d4005a5d60a1c76888df029204dc04f8f0701b61c3424b872107ae0f7434580051179002e314805900163b5424b813727610ff60f3804303fe023c77b8ee30ee21dbc1e4862110224e6477f865911864de4162d4691d99056602181fd0696) (ReplayFast.packedGroup 6 0x77484a90b30c524e0c32d8ffd03fe230c07986550c821bcc85641ff8cb63ff402d86290ede1db49bc83ff09ae1d6432090ad12a640820eec64d1ec60f5c044804303ba426482e862927063c1c2968651118a4bac40b94211f2e125c0a188ad03fd14b637f902483ff022484c86291f863c1c82e8f630abe1dac3b6856d0b9607fc7cb84d30942046c5838b050f2e2c020ffcf632706010c0028539056e51dc30d8221013a1be404e87750ca2231446882610b9d07763268f630112010c0ff852d03ba1b3c7c541dda09a196c7f8805b0c6e157c3b6856d0152128414384d310b61b9c9bc872311aa4e9432084d721221d7416681dd0d9a3a72296c65b0dd63d8c0218629270614b47f386cf0c8a3dca32dc76f0eda1924175875a8a5b1bac7b180430ede1db429688d509ae1d643ae8641059a1f12296d3830c524faa0ffc64d1ec6022402187710ede157c3b6856d0d9e134c34b86290a5a1d643ad84d709f60b34175865b00b61f2c46a86e110e2091c0ff465b9fce3dcc7cd828700b2196a296c04301121934367855f0ada3d8c26986970c9219043b18fe71ee63fe4250852c8ec719043268f6300860224367855f0ada134c34b93830c521db43e582cd0eba135c46a886f11961d8a3e5cf630f8b502c9c1862900861b9c46187638ca223c49db46978eda41347c582870942216c37393790e46188c32486411fe2424402d88d5274a135c34b875c8e471dbc3b687590eb6135c17588d51fe11b3e0448043000a14e415b81430bf6177430d832d05da0bac36780f31fe11b3e314876d0ede1d6426b83f721c20ffc43788cb0ca203cc37c8ff48c9b0f5c04483f7008600143b785670abe1db42b69079209242243148f630996421432686cf1f0e14e42ee8759275a1d6a367c3f70ede15b43b6856726c23fb402d82870942216c3739379274a235426b92d70eba420434bc2cd03ba1b343648e988c9b3d8c842904920f2010c23f864d1f0e010c002855f0ed615b4aba82b709964214330cc8118ee1c7c62b464d8dd61804322d4f5050d0f5e1eb8043000a11fc63f4633a02a40cc1a583530ed61db41df83b709cb13946394609876e31a2272cc6b0f2e31c21ebc08907ae4054044904d09ca423437e80051945139602187710ed6186c35a8ec71e62111c110803709ca0f6c42f87d310fa3d72272d015000a0d2c1a98609212a3d8c8198413877e0edc63743d7882618cc02187710ed6191482a860109ca427430d86b51e6e407422380370dfe0f5a272c6010c66010c002876b0eda1be432888c511864de42728efe8c8b18cc02187710eda1b9436f82470c8a193446186611fce180432886ff1fc1198602188f12786194e30090088c9b1b9c3268601105a3f9a326c6e70c6620b40218fe71db6013c7f0803129791396975863307861f740188ca7194a25b41ed87410d1622f2209c4130de6139229cc03f2abd104e04485390bba010c3b8876b0eda1e1c32690950826423435a90150dee11cc72744138f0e1bbc209464d8f0e3d8c819834b06a61db480a83bf0dee0edc71e45398a7200140d3876f0ee217e404483f70c9a1db44b789770dea1b14851464d800a010c3b8876b0c9a423435a847312d119363778a668a73186c27286ef01121bcc84644e58eda523a209c76b0eda1dd475b43d7a9ea0f6a047c43d2a11022630a808908e6144423f8437011e0fdc00285670eda15b40ac937b0cd618ec283841309ca14e41eb880921650f5e04484370c2a056423f80050cd611cc288863b0826023c9bd84e50a7215b42af84cb07ae4174377849b1d290f5e04484370c2a056423f80050cd611cc288863b0826023c9bd83d709c914e631d908907ae4212209c56d0abe132c2b383f70a0e4284828907d082602720acc0050ede1dacaba815889cb010c00290552102427485880310c0a50cc43492eb0a1e229c21fd0ad2aea3e4a16acf8f2aea4282130d05d013a113479f4089800a1854130835306ba09a402180891e3a3cdc785825108ce3542044c0050c2a09841a9835d04d2023c02187710ae21dbc1a585670abe15b40d380890482549c00b800f0bf21f2c31182d5203a4ca482a92f12139022601580050c2a09841a9835d04d2010c3b885710ace157c3b5856d0e0e14440448ec7268e111c311822105aa40747fc881326510b5616a8fe11e9a01cc12b843e85ab252c7a4824f1881023e30a808f0a221c1c2398ee30c2a010c002835d06a61dac3b68261268e3bfc76d8265049e357c6ac87951ab9023e77d861507ee00142b3855f0ada3bac04782d51e0619c433584370c76132c77985071e0e104e24d84db1d210b5630a80050ede1dacaba954102b333f4399408f9dd6181402187051dc63bfc45b8ec8808700141a5835306b2103c021808f0c2a056499294cf27aa0984209863f14360b5477f85111df60f5c7818f6305fa139477345118ee21dac38386b487af1e1c28842d5881e056499283d7011e010c002861504c2533c9ea87710ed6105482a878705aa416432686b50a71193638385398a22414216ac40f02b24c941eb808f0086001430a8261299e4f541a583531ec60efc16a45118ed61db43ba8eb88827103c04780052a850f5e2078159264a010c04780050c2a533c9ea87710ede1dac3b681a704c241b43c383d70c7e17e49e9808914f2))) (q (ReplayFast.packedGroup 6 0x1ba436f82470dd6020c02180290e763f82014c04d01c5002e00380010bfa00a421581cb0856193c021800506a60d6481e8037267a002c17d8fbd1ff2318416b80ae806f192c3238ff911de42c2014c3cb000e000402180050ee21dbc0d380290c4618ac31385f90c3e018437d808925d619644658303006e40bc7f6908909824c0c7d840898086543a030c03103ce0ff421840298002010c01492eb118a4fba014c0010bfa010c002877106960d4c3b5876d00521bec32a88cb060600dc84086430dbe072c23d8094806f010c3ea919301dd00a61e587710ede069c80e90110c861f542fc861f2041001e00085fd0086001433b86ed0c4a001c01b806120123b8c80283c10062022432a92eb11960c0c2608f9f029240440d1885911d200a481041498eda10ac27c8c8312ca141463c88bd0e824092014c005034e187caba802881df0014814902f207e2164aba8f788113189437685fd008653e2030c03700863b8c0418f691fc100de02c900c800f001c31280010dda17f402180371dd6195446188cb0dce0c0c0448fe70c9601840419313205210ac8c990488113093c0d24083800a159c2b6864b28c60184ac382eb26264bdc215850a806f000401b80430bfa22dc344949b118a4bac021800506ba0d2c120882b1e760a1c78782b728ed00de00080430bfa22dc00380052936231446188cb25d61b9c1818ec91e4200c4260816f1e2600dc123824f03923c6201bc05f006218940008689008600140d381a51e32192ca3181492606101c97b82cd0c3e098479684d72a1a3cea014c1491ee5001e00085fd00b2010c82288b71e51000602c80ef208a41a47778f29006e075c832900d00861dc43b68001293641b43818089000e111c7f5816f27264d3a003c7031e1900063008f29006e010c46288cb25d61f44181802907ba00040358221092e0464003804b01063eac0ab80b31e3e3e020ebd00d0c36010c28887071dde075c7f58473268d075e3b8876d009a4d3c3e186e727ce26f483640ef80861dc43b781a70796070c077904d211a186c79881490bf2405401b8ff10c46190c848824f1dee0134aa240ef879600143b8876f0abe1dac3b6856d034e03bc32185f90dbe186c30f90512142072c215847b20fa132c0e7c49b192632543cb8c8e83974f944ef41378a1e4b6c9b540ef84f204dc0e5901901de4b6c01441cb8ee21dac0e5909d1d8e11e410941cb8086189437a949b118a232c97583030052072c0188efa839700a43008043000a0f740eb81cf0396177430f90a1050e143c7c7907d056e10ac99e9039058a13047dc41d7808600141a5855f007e0b5477d8f8f02d610ac00080b3165d00a602180052b96084c01481d684f3010c0d3905120aa402430d81491fce23cc0268eea826f010c0d3813701de4e3430d8149271503be021901d0c4a03ba09bc3cb000a1dc42b8835f0ace157c3b681a7026e407480c861b1f6e5064812413791861b9c46292eb0796010c00287710ae20d7c2b3855f034e04dc84e861b1e6e05247db80371ff242c49ed8fbd080e420442c850f087d04de46292eb0c02010c00286250dea09e463e842b05aa186c0448137088e00c41ed42d5800a41f477d885903460b5213cc3cb06ba1dbc1a581a704f2191c1eb42798dea231c4178221000a0d741a9876b0eda127c13283132002093c6298c510f3209e224fc3cb06ba1dbc1a581a70c960f5ead98240862700143b6941884271dc43b590a483ff1dd465441dd8eea293a0acc7710c721db436f40898ee21dac7c440718ee21dbc63f865d12e617e202cc0590a2605640ee862900b2144c04483f7008600143b7855f0ed61db42b681a709964e0c0ff90590cae230c4649379108601c424f8f7d08723bac33094330fba0a4c15b905d09ae145c8148539062617749eb40718a2615b42af84cb00e107fe0ee8059042607fc24d8f0283ff0164289856d0abe132c04483f700e3010c002807083bb0164289808907ee010c002855f0ada41340ee84cb212a126c03841dd8112413402c851307ee010c002957519fa3e2c24e8071887231da02cc04307ae07740ff805900e241248178ec30bfe18a43b294d9118a230c46592eb26f20c0c2758ef280e300143b5876d00e203ce6558ca90f2e1e5464e847b194502ae39e84e4812b1cf41df84e480e3010c002876b0eda172c6408c830f2e31ea036d2e70b8101661eb8089213241e482681dd0ede0d4c3b6835900e217743ac875b09ae13ec7da82fb1dee016481980430062048480a806d0f861f1c9bc882f07fe18bc055909080e30f5c044909903ba40cc83c8043000a1dc43b781a7012a192442580710bf23ed477b812112d214f4487409580863fc40798641212202547ae41ff83ba02243b7876b03fe41e484a861f0e6640cc021800506960d4c80a8633077e14fc30441ff83ba00141a5835303fe18043298413205107fe0ee83d700861d940ff88c51186232c9759379060614b481f8ec520b23c0c275c6290062508426087dd0f9e0f6c24385a7087a1604275452d83ba010c00295750a5a40a47be8eeb009e00b4093806c8a734de437387710ede1db44b48c830bf219243208fe720aa4e94366882c8a5b0014aba861f00861dbc3b58733092e0f743ec803b1da1056630f815883ff18a4021865683bb0f5c04480431ec6) (q (ReplayFast.packedGroup 6 0x188e2af89e08c1729044ac935d13a518264f1898510d624da287d35f13fd005e2b685e3004a005c2fa83c901aa1cd426885130b8222bc45892bb0fda2564287860926be0e649ae89f507ea4d8c51d4609926a209c4d346078f7a22d42e046058af611e450245db8a7e4d722e7c3471a3d16662be857b146515c61d293590f1a16dc7fb456d8b4216944a84567816a4da22afc5c1110a209a29fc7f70b8114f61cc92c68a7303ac9b6452d850a3dea288c317263911b621e809308d9143e2d2891d122e248427cd35d087a460a275c57f0af624ea272c92b0a36295a270c70707c9131e3b68cf689831aa4add44a7870a1aac3be449f870a558a21fcf392b32129a218d28701d236ba215c2110126271a209c593080f1aacae943fd8db209a21eec5af029a121c491928687af16640b543cb870e05aa1afc3172a150d661e483cf0e5e0d2e2c984d286270f341e486b325c50bee2c984cc85d71dac0a7859b25910b5619f88ba858b289c059891c856f1a4c476429b8f4a29ba14cc0b3260d084e0f3847b04250a1e3fa835684f329d43cc8a6e84c30e3c9634213842617ac2f1847d0cd1084e1e583c90872079a0ffc01f0115079e0218a2083bb07745158693132d0776346868f131d073e2d9850883872984292892a836f491c8fd823122b505261d09380815f181c9bb40878456021a041c7db1061010e1e483cb008603bc20785e30bd619bc05783c90796010c07789bb2792007c00b81c30dd61c140ee808303ce080c96281b7076e052420a804f244e49f431b824f2899052637583cb24524a34026863081070f241e5804301de070c0ee87070dd602bc0178149040206dc1db808303fe105430681cf251507fe1e483cb008603bc0a48201036e020c0e181dd076e00bc38386eb015e49ec30381cf8456260c0da4149808600bc1e483cb01de070c0ee87050e0e02bc0e78415009e489c93d814924f9073e1e583c924de48a4945928d009a08ac42b93e681070a4c1e483cb008603bc0e181dd0e0a1c1c37580af081e0edc14d829903fe1054041928b251a1dcc33b81ce83ff178c2fa83c924fe46b493d8739098e1cd411595d325da0e144c341e7815e010c1e583c9265a48420eec0af00860f2c1e481d7a476105492141c38bc60f241e5804301de17ac48641b7815e010c1e583c924ce105493240af87920f2c02180ef081e178c2f586690086107c20c83c9079603bc20785eb0bc61c1c3829273247249d405791150cde0f2c1e4820104064894906804d005e0526303822b0fae4f9a057c149008602bc09681c314c1052602183cb079203bc38380af2792038a077d0ab0832108c20f9270808703bc05783c907964f240db804302921c1c071416f8b6e15d2071c3cd079e298428c851f14ae29342c992ed2ba60d2450a85750f3e16dc53a4043836e1dcc1e583c901de1bac9e4840f0bd6178c00f801701c6446c891816f0e0e1c14337912f221244c431786770086445c1db81cf21e64b1487f824f00b651320e7c605007a08ac4d59376808719dc1e4911b0c0a0f2c8918201040643fc87980430456233c34a414987960f240a481c98822105c88e41b7815e29844b981b70a4a070e537892b0f4a065450a41b781de178c2fa816f0e0e06dc39a931914dd06fe2ac9358836f29bc3d28797142a29d40d2c3212639068e01e81b682df0f2c1e490ae81df0f241e5840f0bd6178c077913d0cd244b2077c5e30bd6103c1e580ef08221074334912481e701cca2c40ef8792103c2f185eb22360f2c88c84170cd24472057c3c907964f2407780f30822106477480ae8293446407bc41d224903ce1e483cb279203cc77680ae81e70f241e593c9137602ba077c3c907964f2407180af879a0f3c05740e387960f244dd8ef0815f17242e2857481570a241be95ae812b21ec22740898fde223425240858eda16d496440838bc617d439a8a210796107c99f8a6e80e31bd407b40618cf619fc13440598bba179c35c40438dce016c9f340378c1608a4433953480531334ad284ce80174bb4add858f0335001672987971ca1000600080050ed61db40794001800a00041a586cb06ba0212003c15703350006003800100b2010c3b8876f0abe1dac2b681a70016411483283c10c0a1854014953b1ec63e042699071050e128442d803703ba17e201bc6230c7218ec31f906d20ea3fac33b870d03421eaa014c059000a0d4c1ac902d005218ec31f90751fd60bf42ed402980b218540008043000a1dc43b7876d034e17e4806807112de1bc436f906c8017070c003800b2122413400086050086405445b8f3080171dc43b68643039611fc36f40078002016402180050ee20d2c1a9876b0eda17f4003800b208a41549ec86430dd63bac0e586e908f6091c0558029077e020c7f3400b800e002c02c8eef000a1dc43b7876d034e0f2c77f86430bf2072c36f861f08f610ac781855f0ed61db42b684cb039e3bca005c00100b2001400580371ec641c43b581fe806f0164816800506960d4c209900c8017001c00085fd008600140058f63006e42b437c8031078217f43b5876d00c23fe40d0862b009a13840d188c51186420497586e7085606fc0b794ad1902320c858868b0e850186a3182cd05d642c4313870d0ca2068c4619081285610ac3a584d70c0500de3b8876d0c86) (ReplayFast.packedGroup 6 0x36bc0ba473da5764d7239dc5b50b1e1e3c365930a8e67460c9ae443f8b0a02dc21f472381d232ea376c02f009a1f5ca5646e18dc21e543ce8c708dc332b43d18c728dbf31b4653879919491b3e300804d277e522c9b946cb8c824bb433d85c280930124aa646b7890e167c27446b38b664cc2158c5a50562170234bc61d0f05005e00b907a8d2b005c4c8468b802e421a335c0171e65033600b80cc8cc3005c7c140ff802e03fa32dc01712bd196600b89c88caf005c4e04655802e2572329c0172b69194600b89c28c9b005c4e2419d802e0672322c0172b6518ce00b8908817f005c05f4609802e57d2302c0172be5032600b80c88bf3005cad045f5802e4ea22f8c0172731171e00b935a8b87005c9a9459d802e17e2013c017004d1666101903a8adb4c7c00795388a1f32bc6648093176907cea8282ff03e513ae00b905f18911396027841929c512be7d28852895b4f9410343e5891614cc265415f8166057a1e7c355068e0b021acc22911ad0d2e54d8c5d061e31ba042cae101090b2e00b861b033909e600993ca842739bc3cf8e16810b389c716851715c9007e4468878802f007c2f88a61002e166200fc01f069609e410985c70b860b2c0424279802e09e4530434b8be217d2189c5b50f150b16452854884f3166432241ff87564c2a012c5b72ad1005e0c480170332298400f81ff062600949ac8959146206442b685b7032a15ec4a184e50a1e24aa012c19914c200941e741e78b764d620dfc3a507c900960ca8024808754641df4025833229840ff801703321aacae985930b3a11fc51040178322066453083b5037e005c23c84eb08fe0d2c0f380250086144c2e088b10fda09e43cb84ae83cf12b40cc8a61037e005c1a583b508f213ac3758191032a079c2e088b10fda0b1448989890abe2614452859c83cf06fc23f851303cd0b161b8886b02c2247405482c501620d6430444ad8322250a0dfc19914c206fc0ff837b0b260f3c97684ad12c2079a256c37b032a066400f92ed26b2258425641bf8322250c0df8195033215340f341bf83322984302801f08e6258431989970f42267c1bd81bf25d918ce533819914c229043258a308c4b0dc46764605833217d61e78a6085cb0e741fa41ff83fe0b921e7ca670f3629d21e4c3a50f190d2e2d183c884f3251c51b886b134500961a58a60803f007c012864c803f28541e78279004a298410985c30b8e007c3b5808b25910f3e0128a61079e084a2f8c5cb0425143e2e0855f115e27ac95d835f0a1d13ae27581910c09166600b85988bd7036c0b545e392fa4a1a1e4c5a114890d7e1bb835e804b009400b83c90b310a6629082988b3328543cf8a748793009400b85f10bd61ba41e480250e06574c2c9837b26024bf42cc85bd1fd20c8c2ce847f12d116661908fe88793009423f8025002e0d2c02185130e060f242f885eb0dd2064497084af0f2e291451b8947056e268a257c599146629e44a2899f0b460f36982886a879311e4012434b94461e5c51242eb8b46157a0ffc01714ea1e5c53741dd81d218920a4d3210f1d0096175802519ce05240ff81dd0b1e18cc1a492ec83ff07fc25742eb804a17c42f186b70d12339c1758a61000618ca175c64503ff07fc0cc8a6105ca0d2c0cc8a61029200940c882eb0312144c2cb856d0b8222c43f68a31133a21ac4a141dd8eda16d42e385f10bc61adc1e683c92592118400481dd14d2267c3488a32869717d4673876d029219441a58593213e574a328c1ff0b1a0b94530464d833229820ffc5f519ce1db40ff92c88beb065467385b514c2156401285f50be2178c35c95d305c917d667385b5029216dc239854a895b16dc2a542e585ca12b453442e58f42299a012c5f10bd61b8c10a8ce7075e19345308a6703fe1db4012801f0bea12b41c283610ca20f9460882e51d751946257864d8b960522319c58f010912be3228a60895b1e8453743cf8b6a1db400f808b0b8e4b221a5c3cd07920f3c25784ad0695160e1b8858287cb0dec1df41498be217ac36f8a670426298431981e70be217ac2f187a114de28543718a4108e60e941bd819114620f941df89430cd608040a4899d0c971a444764645942a18ce3d38a668c63049c8cc462b8afe157a312c36726d9188e9828f388c170e54270c0f108690bae2bf85791279023e243808e85370ed40cd40e38a3614fc943401781c6005c17585b7070e19b42cd818d2b7605ac2de93390086138451040178536005a2cec40f0b390ff61d783fc8b3b15340214571a0b622c20e1c38525d9038e0e180170536250c07181830c1611e41d786d92bbe290451895b10ab20ff44ce8347098f578c47640e3802e15fc14d876d0b7a0f341e487f925761fb445788cd146221ac4ce81830d5615b423f85c101c628820e1c0170536005c1da85bd0336054426385770b2629044958943149a16841b385210b82221467640178eda16f400f847f142a005c0ca808b1442010c2a6854b0b2616dc96440178ae216940e18479142a0644275847f0b7a007c0ca808b002e16dc272854b0086246c3118938802f15c40b681c308f228540c884eb0eda16f49ac95df25921b0400b859c8ae328540c48958838728541bb8d1f064606242b68479032213ac23f85bd0ae24aec45785c1038628822b8ca150a2215c436c81890c15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ea0d4c25b0352284200bc1ab034e518400b48d787021ce22f6c3630bd908d6040823510d5205e1be904e8a67122c299850a84b7205c12d8a0a848713141f5824285eb518c8e142ef85ea0bbc1b048d5885255aa433c0af0456219a076c09901d923462c3843d0aad233e308860f0ef5233615c952e919300c420f916e8227004c007811281bf095c06f93d11059231e3cf879715d50b2e1c2876b074e08542ea93370595230e8d5811b222d23061d38355051e1f4235bc5150d6d1f5e29b87d682bf16140af41c98832072242ac2711aa9000600092c48d6714cc35943e58b1a0f9232bc61127750cd61a78656856700047e44167827e0acc0b380d884670dac119427f90aa09fa146c76b174909f619a827c82a7054c14641ad835a3dc245bc3831f9922b61d78ed889c7053427148a7861623fa155c001055522761ca8c2690f30e146754857864a2e3232bc35d0cad21362db934b0f8a1d8a421c5b70ec61e3a418cca30f3632aa409c5b70fa70dec1d287658eca4d6239ac38f187d17de1d783608be70e0c11d45ed871e3e4442745e586120a147e043cb8612137a1dec2bb06550e8e24a94d6856b1c0c133422d86ce16240b041a989020e8a086c487087d007618c87d2802b00540c98a5d002e00540c6801d0be617942fb873520be0cac42183ab077a284200ec017142200540c9801d04b5008e2d2935e803b417c2f982b5002a0aec2cd816a802b17cc82f8307002e0074011822d1422266449f8365002a0c6419282bb056a1cbc4fd892714920e2c67880b30fda214c1dc827504de298c4e78b4b079628b44aa810d0102039c8a34015942224fc18389e703520c7c493801506ca062c1e58a5d139e209c1c6826f2599005649f89270046005406a8a1106ca06ac4aa819b071e21320d4ca1106ca0c1c2f689fb06560e2c0c181970352255452e8a5326421e9c3cf884f14c629c495d82e310a2273c1a8c26f077108b600b905f1422266449f8a6b0f4a29740c5835112a906a62f685e5035200742fb81a7063e0c9409c8145027e1ce42c9848b099a58942f685f72ad208b428645f3906217cc82f8307035a069c4cc83650316060c0bf83cb14ba249c49f89cf04de0e341dc88530fda4acc41380a913ce0b241c08812906317cc82f85e5035200540d38831028a04fc103899912aa065c0c68a5d127e16942bf87a71026298c3338857145a0fc443584d10fda2874a0248578b2e3d82418c92712aa17cc82f8017133220c40c9893f06a229ac2c78193127e0d941c78307002a06ac011877f07020cac06a884d909a0ee413783e7139d2136428885325761fb49438cf114a62924299885686a30e3c18383510f3229c441589cf04de137c23a8a2c906329740cd866d102517ce00b8a10879706a40d583ad04c50ef63cf8a70874729ac1a8c7a314c5096e4098a5c845b16dc3ad40338b360f2a00bc01700660c844b84033a0be25c200bc3bd074625541de83a5002e08b40198974845b0ef41d289ef04b60e941d089db13de0e7c501892d0616039c011801d074604341dd8191045a45d212dc3a5073e280c496830b01ce008c00e83a3021a0d4200bc017077a0e8412d897b032a0e7c1d089a9134a1da40a683a3003a008c086891501ce17cc3fc8f008be70e7c1d089a906160a141b58389106a1ecc15283518776473212dc3bd073e096c4fd838913ce1da40a682851f4a266212dc3bd0ff20e7c4fd8be3032a249a116c023002a03540d481a7049a468c41891f30452455200bc999002e0ef41d2839f07420e8c1c489e714e225544fd89cf06d61da40a68285042221143f58191127e21ac12d8a2d2582298a00bc3bd1332005c8398a6b002e0e941cf83a1074625540a689fb0ece21e42fb85ed0eb61c6c1c481a9003a008c4f38a71139e0a147d287f9113a2974116811714a603c43a389b3239609348ed422d8b220d4c1a8848b07ca16cc1164017874a005c5318a6b0f2a29c200bc3a3074a0e7c1d0801714d611d452e83a51139005e45688b710f21c6c2f985ed0bca17dc00b88a714ba0f944608a7713da256c50089d514b20dac0a685b1042221343668a42918317dc2f6875b145a1a4c04e8a7113f61d1c52948ad90f2163445648b788f622b652e88a7913a29aa1dec199077a1db4453889d14b9229e1de876b14d522763cb8a70877b06ac00e81ad077a0dec0458360877b0ef444e85e5035617dc0d68361077e06544b883210e6a229c3ba8a6a914f008c0a7801501aa069c80f8f951fb608ac418487994d621e44f3489d80060ef4968487da41648dc114916090f31c7c52443bd8352069c4b883bd040900ce0d481a7006521be3a38f2e90bf145c29c4859850a3cf242bc58d0be617b42f285f70916133423b847d002d212e18784309087053c3b5838725a120c64c08911016224c2415c5b52bbd20662d285b10b5e3a1a40bca1110271e945354811850a3dfa406c3091fa5202634e8809261615642b292ed068e1a1a404c343069e4bb42ae86868fef195499d47dd8ea61d623edc3091ecd1f5e39795288fa7077c99a45d980061a242ec47d184d2067413147cf839244623e5cd6f198d1f1e39e87ea8f8b08748c745558b0215523d5c61125dd1d96365878e8ec71d4c3a7859c8597085497d8263259e0b2c11d47598b6e1e2a3a1c38f0e83) (q (ReplayFast.packedGroup 6 0x23b44ca455794e624f404a43c38bce17bc16f806d012a4b0430488092602574c38d855d0b261a1c10c86070786168c2ab460780da02542dfc1951231155e0c780950afe052c1e083c7078a0f0c3b48847112e292a1e1c18f012a15fc1e083c7146a29444d084a32b3221aa16fc557012a0b7c51f85a100da063c2bf814b07861b449ac83c90b6e1cfc536876714aa224c28d819512510f0e1e1855794da02543cb8a728787025451f85a1003e01b41da818f0afe052c1e383c3078a0e944218a6d0ece21242ab8a550f7a2004479846912ae1b0442787f713f9113e1bd866a803f02542ef85dd00da063c2bf83c1078a007c1bd866b149612a498086890d621abc4cd844f145d12a60c780950afe1c6c30284a913d1007e04a801f0b7e144c2ef85dd00da063c2bf814b078e0f0c1e28a6d147e1d9c3cb8915109229cc05487bd08d21b049ac83c90ac615642db893f099a1c64267401f831e02542bf814b078e0f1400f8a3f0b4229b43b39408803f007c2ef85dd00da0dec0bb866b0c0a181c525401f8bbe177403682df06f619ac525801f26021814303c88d13d1007e2ef82df0bba01b41bd866b1496063c358861b0d5e185c4cd8a2f0102007c05480b3016e24a44f48323058d0b7e04a8a6d0f4229920bbc6a5260101b6509887f012a181c3d2879f14da29cc51f806d05be1b5436c86d113a205dc4ab891710861a9449181831231248e2c985c70ef5245e36886d5012a24fc2c985c70e061dea16fc09500da21fc303879f14e64c2c2db8a550a3211fc50f406d812a21fc3cf8a73147e16840c7857f05be1b04985878d0b6e1cfc0368a5490ff0254509879f14e60ec41d7893712ad139e0c780950afe052c1e383c50ed2168c2ab444f90fe113a036c18f012a15fc1e383c300da139a479c18f029602542bf88f311061e4436092330e7e224c4918917030a281a238c0950b3e0f1c1e18470911b02540c78f39016e1fbc446893a92430c5c75e4915831e052c1e383c512290f2e13783ca911f3f3c3ed43458b261dfc3bd83450d5e1a8432a87f72756196a254c4a9111e1fd479c491f8922277248ec6d110111eee36483992b9d12a60c783c1078e02dc254418f831e0252051c0a3246516161c1816a89df086410b94d6831f063c4a0447181e2213c3dd84ee831f16140c78470922f28e428d891e90eb1d8c4218759075e190c3714471831a24620c7c91714da161448b8935031e24a42928a1f0b461da41e083c7078a11c4517857b0f3e56ec50986890302113c4ab892110e911c62388a650f3a24720c7c18f125524d60c689290a3629b4539893514a9246649485211495245e0c687970b0a245c4ab81810f4a284a48bc7a50b4a1d9c2be814d11e61fe40c88919142e146c9af8917141124fe52a8515149524f63cd8a648b0b25040c8858492770f041e38579094916162c2809512571e7c5094585812a2504495858514da29cc2cd88130b6e284c49d8a4b0af238344ab85a50f4e2994add869d0d4a1d8c3c58a3f0d820b7a49dc935128124e632d893793a205dc51f49358b2a204c3038931ab7619b434e85c7125b1b543ee45858b0a2952495c0950f4a247204ac09514bd249e2d082de92470f0c1e285a108d116162c28940924305344234585831a1612303ca130f4e29922c2c58512510b7e1e183c50c0e11a213ec27d05bd16162c2894102fe255a3e9c5930fa516162c28941123b0644509491b84520a8a00fc3c1078e0f1400f4893878e0f0c449401f8b02114400f84a482ef0e640bb4917a6c627c204ac199012a284a48accc70b16537a299c5b30a65025604a8477145d244e20293150bba003c1f8491187e20f9204ac09509022992449c8f31125102e1f783ed001e102a484c3ed20a618743bd4095832602522c2c5ab12121eec94340958b0a111c3d18a2f0f3a29cc4a08a6d032e244404a89e9070224344e84095871e24a42c483c1078a22fc48787f10dfa0252488c38f02ee28fa487c367061e4b3445f4177812605da486c3af0e7516160c58956821304243ab8fc481131614059808919e1225e44484a282ef0f0c1e285af262205da274c3c7078603c427488971002213a484c3c7078603a427446ed85b21bb20dec1bd0cc6083247ecd5711fa23fe3d2879f1d7123f66ab8e3f0f2e3902271c43d09c523de45f8c45102123ce1e283c7103523c61d395da91df0e0c96748eb91d60c2c1868da691d72b341848ae891d3392428f8e908e3f373c749871f1d59238e09f83bc91bb1c1c33948db88ba414a00ac3a506f6165c00a48d9843601e2455c3af25b11b8644f88ea8dbf1b8436f47658e1a53ea00ac0150ec91f4e00a87d2902700544094843802a210a426c01510991fde00a87f68ec700543b146cb802a1b2a39dc0150e751de600a8bb88d1700543454715802a1c52335c0150cd5033600a80cc851b00541464661802a198207fc01501fd196e00a865a8cab005432a4653802a194a322c0150c8918ce00a8632817f005405f4609802a1822302c0150c09032600a80c88bf300542fc4719802a22aa2e3c0150b8d170e00a85c28b3b00542ce4027802a009a02bc0572819096ea18877e83570d143bc871883531b3421541a78326035a076c3b9257a4d7a01cc11f0252438a00bc03901d9005600b8971002a06a41c281a70356) (ReplayFast.packedGroup 6 0x4061be893d0762279c12081c701230864421407f82fe01fc70b408d81020a6203fcd4b02022ba42dc82911c42390403f8abd1bc101fe1cd876916da052c03f90170b26229424f8da719c6419c1b6828519fd01fe2bd839b0d9a1da421e85a10296283c26b85bd0b82157c45788b11b4e23ec44088470fda22943c489bd08d21214714873f0e8a023404883f70a0e057c244854d00fe1a0420788f285232584080cae902020a44710495b87021cb43be42918762247442186a524661d4c49190170af616842e088b10fda2db483388bf12b6369a080cae926c648cc3c88a890ea6507c0368e21202e15ec2d085c1116222cc3f687e9059e03840809363076216e40a88b6d20ce0e1414890171c5202cc09883072b5631ba4f3c93d047d1b1e3638e1e93c7093c0ed49e1849e26f24efc0cd0065074e0e9803f0065276e0668d668d9f108436749d58c7a141a4dbc6e9136d274e29084e6920f012c08d89069347268c37149498b3a21244a449d18c7e21224e0c76b2b76166c4e049cf962e1e6c58949cd8da226a24e4cb150f2e2c5a2c8c59107d213320fac1f52b4618fc38442918f1e0a4498549c786f21aac2538241047e0d3c46683be938b307c3cd8c249387363c3cb8d8c92d33a3c5d189691d39270612d8848937b1684ab249bb8cc61672175cba11bae0bac75c49b19c9a1e84728496b8e420de44b583be93570de4372876d074a0efc135832d043232ca4d4c3a51085269e2908e60934b149400249a384322a4a4d0c9290f2e2c542908e9a84d71b94072826a933f36343d08d888bd72c4c3d08b148a1b143428393cd091617aa4ced2ed0efa164caf8499b9d361e8474a4997971e37d46e189971ae9266665187a11951265e1c988f685570aac11d416f8eda05ba4cac57b0af2398217dc48b05f526463078f40931f55d411f49898372261e1e792ca8f074fecab58782930b07ec2844983a7ca26e44a8c20b12a20812473c5b711ce4bcc7cc46b58bba53da030c3a1042a0de4970897f00c21ad24c0c1b9141a4b2a4bfc2410c3608ea03cc079004d25f69af8d3492f71f1c79c4977923a1d8c2ce86d50eb10dbe1b7836d16dd25d62bf851f0c450a5e14280b1052d25ce6d587971b5125c629282b092df10f404982e092cb25944b6c7a70f4a3aca4b4c5a10531259671c87a11c7d2586720879b1c711f5e2c987d692bf16dcaef495d8b6e1a8c35886590ec64d2a4adc4a7123a24b430249598916141c02f93e08d17165c34549578b4210f423549558cb621322bec57d0afe2dba285c57f0af22d9207dc50b0a0e03eca6349539bb23a7479c8ba2926b46a4250923a89230e142ad84910efe24d497649518c2a19a242cc30910b1252610c82408bef1db410a85f685231d3c3b6894905222cd43b1494b848208fc01f85f4929317742f085df05224dc2376c6350c1a1bb2085c10b11d637824a0c0e52615042e47589408207042c0818026928f06e495c49458b4a2ff24a1ce2126ba352a4a0cadb061e36620fec23f048207f4a64493f9c0e0c3458a493d87621a7c353884292770e0c0a78361166a085437445eb8ab6124c2f5493987d24c9a49bc0210926535a06dc01101b600ca49ac6b10e7124ae35592ce92532c5c2908e9c924f39dc2908afc9233308c48bc7a1183d245661289018f2e308a479c86907fd22f658688271b91225e32a82e29127006c00780da911b1cfc16f48899d421e6c753487fa08e3a7a13ed2bb06c60c3c4a4425d871a039c13e825d02e121ce2c4890e84bb1ff495d873f104a214412e878a8bcb02a42f248498d621a8c2ce48098daa191217bc2f70e2e3b5a3dbc6450e1112a62548ea88f5f0db40b1445187a6114239dc5a50f5d1a1e343873a8f5f1684603425d8d82097213ec38f061a039c0b887fd0ff64aec412883f10a209f23d4c76f266d007e32a9232801b007c0064749803e1ea239dc01f10e51c6600f88bc8d0f007c3db4681803e1eba32ec01f0e91181e6be935d1cfd0cde2c588be84bb0cdc12e45bf8f2e3a9a2aed413104d155e2d78e7a89d31e8475044e781ce0ac2254c7971d4909263fc87fb0f6620fc12443c58b5e0f12251c3850e7511c63498234878f14842af43c58d9213e21e1c5a3078310f49ae80930d9a240216fcfb326bd079e320876b01ca4d5c1448ee4831f3dac45841858c6609a204ac5b706860d249859605108501b62db848b0b261dac3bd92ed0e560d0c1a488430d024c2a00fc18f012a15fc1e283c7003e29cc2d1814b0ed2211c44484e70fea01b416f8557258228bc1e0886b1336101c25385930e36292c2df84a2803f01b41d281e705be007c04a818512ae169449c85e90bde113c4218a4b127e295425484e91ea227f432a8114830b01b40f386c105be063c04a857f0b761f4c0c28927147d06160368095030a24620f3c01f00da0f0c2ae8557074a079c1e488430fee1cfc4ab8a5508e227f22aec2df00da02540c792c10aba4d642ac84072ba61a245178a3f11da266a2aec18f012a15fc0a583c7078a29cc3b485a309ce211c3fa888900da0b7c9608a2f0786063c04a857f07820f1c435899b080e129c66585930e36292c25484a30a3e197450f43c385be01b404a818f0786155c9ac83c90ab216dc77295d30cc21a24350855d145e28fc325899a8abb02540c78a29147a))) (q (ReplayFast.packedGroup 6 0x282400283771a46347c1908c36800b00142db9359131627324fbd35d13ed00161cc8e0901ce25c423f80049413281c5048a0583222812504c5a50b6e0e943c789f10e7e336416f8cd093e316dc4f89358940f4d8c1af8191139228165d181db9bb222fc0ed87ea8acf14842b34a03940e01fa1cdc39b00fe280c0c48c0315f2168c5038e610a42170450288ae940f06246018af9114a36d40c88b7d104e1fac502d2bb26ba3962501c7971cda0e6e1cd879b00fe062460f83c31d11271e290862a9203504c5f1439b8736064403f439b80fe0e6c0c48a8f07862bf2175c2eb05620d7c0738e06873701fc0c4839b098f168c4808b291816131c8118c0f0c5602345ef8bc50d5608fc5db81c5138d131e1bd84130b26131c5e2473d8d1223b21cdc39b0b461e5c3b4807f029a0f0c7468b891406249c315873d06be36f2501c37b114a104c6de8d05104e0db410887bf06820a146f88d33191928062bf857720de204c5c049ff8d12256a4fece6f26c637aa4fdc189180527de7478c0b15fa4d7c9b18df093eb2ab42908d0892fb25f455b49f193e227324f9cbd91646209c545498b8d4e262a4f8c3790d4e347c7c6832c8d0b1a1422249ef8d1a1a445e349ed968621ac6584985930a141a4f5caff15824d7454849ab969221ac65c46858d0a0d824d1d04320622bc2135c26b1356268c0dc957e93d314846ba8b8f1a12160c74a49e795062c4c2c18aac93c71494721478380821e0a03cc5f500f127863f18e208923122c24848d18ece234214bc36d052d237630788dc93bb25945e8436f86c60dba495c385125500761d3801c84a70c24129427f86ca09fa4cbc51b25f1038e2d580e2826f107409b428d870e0a324b4c7a71cd524fe1c6838f17a924c61c58e0491e724741c080950c0a156c3be86a50c121d8c4ee48858f4a39b23f1c7a51d19097605892e4812b0e04302877e80ff025412e87a51b1a09743cf80951b1e4d8c12e87a7012a01fc55f8bd51aca362469f838f0af6039c6b682b10a4235d42c9806d1262127c3448b5111da330212ecd4b012b01fc3f1809504ba16f447e425d812a1e9458a8c2326c616dc3d28e6d1c0e24fc74685a526be1fec41f87fd0f7a039c049896f04ba26f439f89e2812b1e9c3cf8095184a0e343d3879f04262c5c75a88850b26229424f8dd91a460c3c1b1826f0772076c42848858af61e7c2d289290b8222bc0edd2bb26ba3a3a04ac88511e6076c245859300da22944b4891d0d4a02544bb85e90cd525a62d293630b6e39ac7028dd505be1cfc4b78e8883b7221447993630b6e0e344ca873d0a42249c7308df526ba024c4b7830d01ce1ff43fd825d0e7e1ef441f89e103b51cf62d282b10b82039c457873d1be124de70289d31d2923ce2db8af91626247457e935d12de1fe43a9874f0ec61fb4304806d2b76256c5818a831e722b32442ca8f183e300c2bd92b5110a408c2c9893100da127c5948689046a2f12442d36317d60c342e08885181e24c4452855f9652157c5ef4885871a22c445c87ed0f8233c45948ba7178a0d941a847e3910a386403f8ae90b7a2fd447e8e1707324d8c3f18de101ce0ac480b8e210b4a16f447e93631bc24d7c3fd883f0b6e25bc39f889d01a2369a442c8f3110a390410983c31c4123ee29082b0910b385c2db88f307321dac03f8ae90af622140a7859b0cda56ec30b88fb127a38e448e8977126224dc9b780db088924f61e28e2091f74d8c06890170562039c6f04885a6c6169444290171bc22db4452935f0aba369a442c57b26c60e642d282b10b82039c45792bb110923ce03f8bf48fc701fca77400d8fc60032475ccd30ec522d659088bf17ad22165f0935d1bb91e262d085a517dd1d162bd857915e91a0e1378aaa85331e9c6c4408d8af602320e3c86b117e331203fc07f05321e946c682990b7a23f403f838d0f4e1e9414c936324661e4458a893f1c0e3acc73686d10ec6071c690826f09be05fc5d041c79cda15ec0bf893d047e2e840d781c70a5a375a14cc07f05321e7c6c78299042601fc14c817f0f3e0f1c2bd838d162e2e8c691826f0102243c4b488a51bb10f1e3d3879f078e12262d08e8e878f15ec58b8ba31d6a127c2c989291d3a0ab62e0888519e10a6603f8e0d05321e9c9b1923315fa35b472c8b891be23a243a9874f0af6052c1b3830d12ee1824036895b01b239dc1958cf101661a0c08087bf1eee09fc68242999c1a01fc2d082990f4e48cc57c8b7d1cd61d4c3a7857f12ee1824036895b1cc20f1c6da42999c1a01fc3d392330e9e1d4c2bd85a102020ab455f8d8916a23304304808100da0a646ba42ad8f221b04919874f0ea64d8c2bd85a1071a0ab424489770c12256c036810b06561a0c4de88830f7a1fb445a85c10a42370c45f8b8e8d071cfc54482cf01c213ec4cb85212446093491a4489a7462e747028d1b061a137a156c38d26c62a0c5568b1304de25dc30484df12b6042a080d2330e9e1d4c3c883b102a20e14080887910921df413585930d0655fc1568b3482030ec448e89e7094e187c421407f82fe388470b807f02022db471f82b719c50a462e088b102131fb4833410180fe16f447e807f1c322ba44b289e7035e0a44289901702122db46f0810111d614b46d3429195d201fc70c89650b42170445887ed02022db470c88bf1b4d) (q (ReplayFast.packedGroup 6 0x23ee23f8e0e89a315ec26888a511f62e8c982886b19ca33c468648fb8f3e338c5b6808d1c5113462bd88fb17464c1426848fb8f3e2db4475c62b1b4d01fe0c8807e8acf16942b343e3915e22c495d87ed26be22fc4358cc285d71fb449b407f800a01fc175891907c630942db87d32046307c59492b51816192c3158bc511d62f7a1f1c78513890bae4af84c7184901fe1f1857b000a01fc175881f174616dc9b1881f17462e845b187d3072a25aa175c95f17422e8c1bd92fd125616941d0857b167e0bac5b18be3257622bc47d88a5171e14842e048fb873a2d8c0738be30ff620fc3ff8769060e05345ae836b050a0d0416d820f1e8d0bae4818b3280ff0f8c00282eb00fe274c4b885a5000a0e842bd89d7138e282c47d85b70fa64d643c786db0ec6256c34489e90b8227d4476892693d322bc45892bb0fda4d7c4358cd893af0dec9b18a1692e325c400248f981ce0e5447c497193a616942bd82cb138e25c447d935f11d6229495d892913ad271e2d288270fd64aec9af8e090b6e1f4c4e38df491f715ec6ec8d990b6e1f4c073839511f6370a4e9c3a106f60efc183857b0f36274c70289031945274e5f180e70ff21fec3f687e9117e37544528e950a42423a03fc5a5074201fc27c85b72bb24d8c3c786db0e7e1d8c50389d3142221ac3f592bb26be381a4e9c37709cf08544bf42eb8b4a257c17584e712561cf61bd8a171415139e4af8eb885d70bac1bd892b13a61cf445284e693cf4d7c6f844e7873a16942bd84e710d602343f58c751be9139e4fa84e68e7b16942bd89a50fd64aec9af8cd90b4a4aec9af808d1bea164c976873d1be1274e49585a50af6240c1af89a50fda22c42e085250a42274c64688ed0d12574c2c98c9093a724ac23f8cee934b22fc4358cd085d70e744af857b134a0baa4b8ce0911d6366249bc8bf10d62ed248bc35f1bb5134645f886b19a90976073839504b90f8e3b98005074215ec4e989e70b6e1e8448b95d926c61e3c5ce85a50db6381439f876301ce0e544fb8971126e4b9415889b10e6202a428983e309a1279e4e987730f2e13e24e9c00512be1dcc3cb8ba3122a1e5c3b9857b139a269623f89a4939b16942e0862b115e376495d835f26be3822414c27104220e6421e86c91051207e3cd8b9c84d71e5c03fc79b1d6500160028d65000a01fc40f89e7157e2734409859b0b6e1f4c9b1826b13d2274c0c48bd493a715ec2d289d30b81279e4e6881f00fe16f40bb49cd80fe207c002899f032227346c68d6d16a20adc66049d3915e22c495d87ed26be27b24e6d3630b6e4d6450489cc903f00146b2857b000a207c4e1cd890f36363a40fc00500fe06240c889c306f6363c55f8b5117aa207c660886b0fd64aec5f18d3f1a66313a40fc39d0b462afc2098d750a420ac431580e71a5e0d7c69f439b8af615fc5be400580fe06441cd80050af6280c5bb439b800a01fc0c8906e83b71a445cf4005873601fc00281db103e27f457c839311ce27ec03f48e78b6e1f4c07389a70561207e1cd8e6f03b701fc00281db1026166c473881f03122ca240fc8e703b601fc002881f13a6160c1358a0493a7062460f48e780fe076c2db80051026166c9b187d30732239c4b5cb63171e274c54148e780fe076c40f80051026166c2db87d311ce23ac4f3839926c624dc2c189e909cf139c66c48eb8b6e0e943c787530e9e204c2b088eb109208644b548e79026166c9b185b70fa609ac4f383990b4a24dc2c189e90c563342135c5b7074a1e3c3a9874f102615849ac93630fa60dec424826b2601076e03f839b03b6062461241db903e00141cd807f14320e644e781db114a0d7c49484e71c11076e0ed89ce903f001403f85bd103e05de2db83a526b227349b188130fa606fc36a81770c3e18442ad88f3065a11fc103854d11cd207e03f81890736309403f800503120e6c40f8a1b13d6283c55749eb8b4a062420989290a7e27aa50dc7eb257627aa40fc07f0736207c50cc1911745207e2d2807f000a0e6c40f8a1906be282e7048a0b1a4528662d28a19143633545058d9a9437169445f87eb25764d749af8df294330dec50bcd331955207e1cc807f000a0e6c2098929103e139c1af8e08942b371447cc0b30e81207e6ec85a50c550dce3d08e6a800b00141cd807f1cde16dc1d2819126c61e3c0c48af90e7e2df46f58c030726039c47b8db506ee0efc1908c84846f0dcc349876710d602043f587f111f2211440f8236941f21ac0c88a84800b01fc0028a0f1427062448c4a119a421e8468d4a0f80fe0e6c00284f90b6e0e943c7873f26c617ac5038377077e0c844cc4a078b4a27dc6eb82df1c0d27de2d287a11c0a0b7c6ea44f99d6a1e8475c400580fe001427c81910312308c3498c0b11da2ca227cc00500fe27dc2db9359139a13e40c4898b178913e627c89f1140b06245e249f78312245227cc18926c62452002c07f000a27242db93590d822bf4236c5a509f1001603f839b000a281c502819106ee169450685b726b2347c4fb86c106421fe43fe87ed0f7a21ac2368b30941b16947048ba314173c449af4a05940e28142d285b7074a06449ac878f0d821cfc4fb87f90ffa1fb43de886b16c60b7c2368b5693ef16940b689f6800b01fc1cd8a07000a27242db9359139a2ab4504c98b13e1001603f839b140e) (ReplayFast.packedGroup 6 0x170445788b125761fb41f1844926ba134669788bf16a10f8e28d859f171227cc31583f5073234b21cfcc15079e504c30342e585ca05fc172839f032239021cfc00505ca15ec0c8896b1ff6281471842e585ca00141cf85bf139a167c28d818909a10b962de82e503350ce6a09906685cb00141cf85bf0f2e0b9495185bf17461cf461242e5800a146c95185bf0b7a2304452835f0a9225140aa875d07c647a4172874706721fe2460c51b0af6170445788b125761fb417284488f2f38c4753837b1a2230545ca886b0fd64aec5f18dfb1a66325a2dfc917118212a495189ed122a16f447e85bf0f2e0d7c50647978f2e0b947888ba08b7f146c2bd85bf174618ac6ec45bf8f2e0e745d092c71bad12a62df84a8873f00141cf89cd122e127c2c984a70e361aacadd818916da38a44cbc0b3132d27360c48e30922f16f4263c18911f90e7e48b86ab2b7600142de8a010336127c2c98005208e131c6128005254615ec1cf892b0a7e27321cfc0e9093e164c35595bb070a0b2c1cf835f077e0c1c5048b9116a62d7c1cc80b50e8128260748a0906660e649b68d76941303a49638a14898f1aacadd84c70af62816074839d0561280671886ab2b76127c2c99047254615ec4958a01172e305c6bf8399056218ac0738dcb06be37f2500cc151afa0f0c73f4917800a245a4fec0e907320ac24e6d35f1a820fd248bc9cd122e2e844f6c5bd032223f248bc915139a12a4074851b0b7a23f4951857b056218ac1ce8395122e382a4e6c9150b7e1e5c28d85bd11fa15ec4e68a1893c7247444b86a525d9275e77292ac93a722945de49c7964e026c60649a78c3e08fa4bcc3b529dd25ce10f8979059d25a6008800f13bd25161bb811104f20a2418b8d331d9524ce6838e9681ff057c07f4931894e247491987910c821812408c21507f91cc604d8be68e53209c408839316890b2610a8379074a1db436c88ab05a21e3417b85f681ff1db41be8933042e0eac1448151166a03fc16487290e621a5432a86d512c503fe06980fe82bf1db41be8933042e071407fc0ff059d026e0a5848719da057c059809a894b209c5b64449965222fc5ef43cf917a2e520f2c38707ce078c10e866a819b0c640dc92cb079e085c06681e52b550ce65b184491be9026e25283390135112644587ed0a3615ec24380b302be580422484a4924f146c7ad48e79a724d7c5e748479c4a37821f1cc2502aa2fac3a391e885d722c41f182ea8ab711fc2a541d58b42251203fc30f00fd05ae1a3859513da05aa03fc30d1b2100160ea807f000a084c2db95df091325a470b41d583aa01fc57c41d583120644244807f180601fc50081d506e627f41ca8e6f11ce39b2244c1d500fe1e6c73541d580fe2be4002895f00fe062473781910736168c3cb8e6d18060e740ea8deb26be039c3fc82b10fda269c452810683ab06445be85a306be36d4315847f13c5041e5be88bf1b6901fe083807f03aa0f1e57483978f4e2c4a03fc07f000a075408383ad1a8603840bf8abd0af616f44b089dd24661e444b8874f0cb6271c68d839712b61a2474488ed17390e5e4b092330e7e38e44988e05173a23dc6ea428d8b26581c03641d5831201fa083c07f000a257c0838b17000a01fc08381890f3e2ba2083c17f0312257c08381d50912257c5d1895f0af621ac3f688b10b8211fc91741d58f3e2db42d1857b10d61fb445885c10a4a1e7c47d410782fe06244af810703aa27ac4af85bd078e23f20eac95f0b7a339449588fc820f0eb46a1810701c205fc0c48abd12be275c3cb879f042a24ac75d826313a6378c96581d5072e25cc413830b050a336c3f5407f851a01fc547428d940a001442383af0b6e01fc2ad8cb50f1e17ac36d86dd12e20a344e38b128ab700142db85a50af617ac9b18cb5032225c440987d30d82156c50387eb0fda4aec44088b10b82144c493843d08d20fdc28480e102ea0e5456d4a05800a257c423c07f162e01fc4e7879f00fe00145028ae90af616940c88a090ed205344e48aad1506281c04087eb0fe221ec57e843d11da4d9442385c10d121264ae985931605282645887ed140f2ab44358a82940b24ac4e446d786424bf20f1c6d703c527ae69189d78f3e338a27ccd230f36346a135c26b09f1230669187971a4115565e1869318410bfe1d3939e80ff00142de807f13ae0bfc2db83af12be32d43c789dd0db61b7414642ff80fe258417f807f12d616942aa879f0af6170423f922a8aab16942bd85c10a4a23ea17fc07f12c2275c03f896b115e4aec00285a526be0bfc3cf88b1111621dc0a785bd11fa38243b583870cda56ec1d3871b0d121a9446083610066086c4f58e9d0aaa280e23f8e5285ff22bc95d85a526be378400285bd11fa56ec38188af257639041d395bb0d3a1a941c3859b1e02038413388c12bda07b44fa83310b860bfa0f7c1ef04cd139e1c184e68c670e9c0a78383042a4b3c4bf87a90c8a18cc5a349fb83be53241f349f78b3656ec02c809493eb1dac0a78387074e0a241b0821b03d6277a064c0c902d527b61d382672bf207ac06449eb81921cac39281eb13d318cc13349d780fe53ba4e9cb6f0f2e2dc24e3c7a71c42338c3258b6c92e30ebc2db95d90f1e1d3c36e8215070a212412049618b7a25845e587a71d6925762ea895d2a5525ae612879f17e9)))) (q (q (ReplayFast.packedGroup 6 0x23fc4bc8ea50a36167c3c886c10f4a0ed42bd89e1087a1704457888108d20fe423f8e508137026c0bf80608137054c00282f1066604c45b6857b073e167c28d85c1115e22c43f6888b038e21ac04d88a519b904c61998153026215ec0028b6b1c5e33842cf851b07990cce178815300c204c40028b6d0af6258443c859315c238c42cf85c1115e22c43f6888b013638a2178c15302622592136c81f1745054e0c4806180c206445fa813102a6018419981912b7619b430b8387029e1db42bd80050abe1ae433f867b1c62146c07482b107120e643c6836100660284178826d1a95157e0a98061066606442bd80052b761a8c3368617070e053c7fd8e3101d20ac41c48399072a352c6f082150fee1b744e0455b84f24ec2199c061026216f40c889dc80c3054c09885bd00c20ccc0cd439f99be192c70d4333800a0e7c199855b165215ec2af859f0a36170445788b10fda222c49b886b0136274a2afcbbf0c96301a2adc55b18250cce002839f0af616942af851b01d2170415888b106660e543f6837b0b7e2d8c6998b328b7f15ec43589a519da16fa326c307037d16fe4528d088abf00141cf855f1a222e543258e7e8abf16942bd8b931a1e53cc1e6439f8af60e7c60a859f0a36170445788b10fda222c2af88a51652026c607455f8a3615ec2cf855e8ab72c9c28d859f0af6170431588af11622f743f6888b114a271a1cfc1bf060e15ec2d2839f0a3603a42e082b111620ccc1cc83950fda156c2df88a516c64db46fa45bf96c618ac6cc455b862e0b2c268439f8af60e7a252c55d00450e7e2d28b95073e37ec011839501ce1fe415887ed1ffe229445e439f972a06fc18b8dc90c563ffc2c98f512ba60e7c39587250cc2196c1e44061826253bc03080050522284448c80e90a36167c2bd85c1056222c41ca87ed10d62d8c1af84a509db1e845d04061800a018414844a58fda2e7445f8dd480c32464074851b0af60ac41cc8061133d0a462748ea482a704c40a9819112c1054e002813105224a8c0a988890af612942e088b10fda2e8c43584f8894b15ec50289c482a70014098826b0522054a172c0b11add0a4628d888882a722244e2857b01d20ac41cc839d072a382416589c2826304c4172815307c60014172815303123fec0988e0d24661e4436a86d10af60a443af82ff070213b42cf85c111621fb40e384a516a90a467fd857b0ea21954304895b09da167c14844ed9c36168439e43e38f221b5436892330d56129c49889230e1e269c39c413185ca054c0c4800524661cfc3c886d508b215ec7fd89e10b42170445788b1116620ec3f687e9059e03840bf906707c61d7c6f0870f0e2e1ca46d38131117631ba098c37d01c20c1ca238131037230ba1f1c7910da248cc32a898b094a369a17fc7910da2116491983b102a21db43878717094e25cc1b042b786f2347a10fc3950561054e00282e5056e054c1f18191043e1b64171851b06fe053c3b6857b17ea03a415883951bc20bfc144864d04364abc76989da843f001415b821f07c706447184153800a0b9415b81911c62054c2cf821f05c61cfc6d38de105be2fd2175c66d0322042c19591dd267200ca10fc19105d5054e0c88e310a36167c2bd85bd05d61b6417188970e7e27845fa80e90b8222bc95d889102e613b4233826705f2156c8f240db8fee1b540a9866b0c121ea406d821e85d7146c2bd8d4b13fa2fd215bc2e50b7a0f8c15b819b000a04442de83771a3e0c1c19082eb0f1222942a4873b0a36167c2bd85bf087a170445788b111664aec3f6888b0fd21e5c39880eb1f5a3ebc40d848717551cc63988b1e8f2f213c9ae89271a6e02cc5a145bf8b7e2ea23c4c2eb06ee347c19080050f120ddc68f83211762146c2bd80e905620e641ca8d3e8b7f03a428d859f0af6170415888af07324aec4be42eb86ee347c19080050b7e229482382eb0e77577c36c82e30ab23d4429fd3bd04cd0bae1838bad0e7615ec3cb853f05d51e5e5c18ded11f239c22dfc0050e7639fc60a85bf0f130b2436c82e31dca26bc35e870908fe533a2dfc57b05d64aec45785c1089311fc80342eba6ba239a15bc3e305ca16f40cd8005056e06fc287839f0a36167c183857b0b7e170445788b125761fb417584488b7f302c5c480e90b7e0e549af92c70e821fe405987ed1b72104c4b545bf9b2614f469a450f837e0dec48e95df05c6156419681e30b850bae28d859f26be4d74692862b16850ade00282b70a36167c2bd85bf0b8222bc45882eb25761fb45b1884f08910ade2df82b687c70b9400285bd07c60d7c0cd43e38af60f8c28787891ff61cf43cb8897923a1b64aef88970ab21a9446787088e7b2d9c3158da08a1f0dec699873d116a2454287496b816221ac664450f8a36167c2bd85c1115e22c495d87ed12d626ac28789371639143e28d857b0b3e170445887ed115e4aec0b989cd168221ac28749cd8c562cb24d5d35d126e2c6a4b5c8b10fda22bc95d89ab1fba27ca48ac91d080e1aac25388c1822a269c32a48b5873e1cf61bd95df0ab2278a1f1c3e30e791e5e2e088af11624aec3f688b507ea0e645a288bf1a4d1cf63c48da71ff6173e3158b6c87c715ec2df82b707c60f3e36c83fd255e173a15bc57b0e7639fc1e787ed116217048bf8ea5056e2e522dfc57b05920e7c1f1c51b0b3e) (q (ReplayFast.packedGroup 6 0x25ce67d83b5088e239c9b18eab04fb0e3c68b8e9f04ea09f41fa496b874e27ea460d4510609074e1c3859b2b7e074a45ac8f91d5521be1f1811517b520a6af2821701791f3e47382a51052360c43786ab123a127c25385591b9e181436a87ce90df206475783c11d0513ae48582190e4e13aa422ce010fb63a4a3e3c7c71bdd20a647382a5073622d40c18c19093e164c1498d83105208b43f592bb26ba3a0a3e8c49f0b260a4c253957f0d562302228c34d05170d5414587d0854b345c1cd88e710de25cc15284508e6311647574451873622d4040886b0fe221ec6e788a51d2611fc74184511c950a9668b82931ebe22d44be818318320e443b4814b06c60a4c43584df0fd61fbc41b8e01050a1cc449888451d3e02a4414896b054925f664e8eaf03c60ff41a38979923a0b8caef85590b8525ce1cd88e710de24b468b88b50306306443587eb193a4aec18f8f4e92d71c6c2c98f6e925b225c757486f90de0e6a479c91d11e51f3e3e7878a91e70a344bb88430ec61c94835486f831a345c6c1818311e51a9648e89230b8e1a94437860891e730645cc85bf1d050e26178935c866724b44794115923a0e2408a87550665239e4738e64895f360468a8dcd095e37fa4adc39f1c3924de6a383c51c3924c62c4808125521fbc41b87bf06120a141518f4309bd249e1c292ce862b2d3459d87a91709031e3408314817b02f4063802691cf277471a839b116a34f4755839b11ce24360c18c1891cf239c1c288f9042a0b2c4b88e9f1c02213c3fc87ed045a4b3c11d8c9d0d4617340dc866b105123e674183c51b05239e45d8eaa851b14dc245828c88bf0c7c22f48cf97820e7c60448bd9a0239ec4408dee8b0722f42c1839f1ad122f668083c5197922ee68b88b9873e3a0a45ac18d173122ce3b1891e911706e41928986911309cc625485790ae009a442c537266122067f7886a90df1954a8048299b9e02dc749481f8e8e2b6a3f4c5a72bc111462c0843d08a11a0e3f4868315cd1fa6139827115411f3e31d87088f83052c0b28287890e0a1a22ac49908a91ea62d788288f2f16342674789935e19ba39ec80111a11cee36886548d731ae42024731850a21ba32cc1e3074e077caf683e70da60d541a385c306090e6e587848107350b264af82c8895f0e341848285095e071a2dfc7c710d50e7e2c48691010221aca8a95b883cf0ec43c8923302a2334c32c810103cd0e6e5878199073616fc1cf464b84de17b21cfcb130e620e7c5508add1566160c0c98a7a873f2be455687310c960e7c55f464b84ea1cc43258e0d157e084457e8d29151d1cc63258af9121a0e1c5568a0715062bf434887f10b12020421e94c28b7f2c4c2df8af88e53082c4da832a8e2f46ec07787ce8d73190c30182668c9b190c9f282668b7f16fc325cae90f3a2c5a303c6c10fb916fe1cd858f10f20e144868abf151e0f1457e439b961e06641cd439f8b062a0a1cdcb1515d21e8c58941d5820e026c046800502620d4470681d501b6398c28d839b1bd60e7c70b40dbab761a945d3859b123a0e1c0a7876d07560e244f180da86a302342af81318322041e0468131091202345be809b011a00142df87910daa181c083835107020bfa1a8c57f1cc6146c6f580eb09a236d2083c607000a16fc04d857f011a0d4473181070b3e146c9824607826202342af45bf826253ba2afc8851c2d0dce28d82e581d20b9217fd23305fe1d7a098c005031202345be857f1cc6146c60180e90262087c6f54131800a0234731809b02620624601851b16fa15fc1b9835f1b690dce074864d05c904c60c48131000a0234731906f06be37ac1af839b0a36087c6014131800a0234731813106e5134618582e4826341bc5be8c03072a04c21b9c005011a026c1b98e6285cb0b9445f4373980637ac5be906f1b6a39b429e8373079e35921cfc30d006602a43a18c02873703ac0748be48713247404a82ad8bba0ab21a8c91d0f2248cc36a83338ea21954304895a855b1b543fb4153a826189204dc09b011a0644109409b813602340c482128137026c046839b180639bc28d8a0482634b1c6da409b800a398c046c13102fe001404d808d0f4e3a843d3857b01c6307a098c09b011a1e9c2bd8131055a054a175c0eb18550ab628d859f0f4e0ed42de89dd173a22941568e9482a7146c2cf8152858b4db46e04153973a18ac6ea4131800a026c04687a71d41023e187836307710236002809b0262054c04683330a3656ec352866d1c1a24742de82eb114a0b1430286d50fee04440aa8faf1f5a146c2cf857b01c61704605808f181d0bae199851b0b3e38345d3857b0b7a038c2e08bc517be22e418787c1038e2f5444b811102aa0baa199ce0d0af630541c784490b4a0ac42e080e7115e37ec95d88970c0d02360a981310136001448e89790f2248cc22c86d5011a167c28d83e306660e04302877d0d4a182432a82fe866715ec2e088b111721fb43e089a509a22cfc1998b5c811b1e4436a891d172a39fc1f185a11a2223b4046868912463a420a9c35102fe054a1a8c13101361e7c2bd800517463a9c2cf851b0b8218ac4588dd90fda22946788e9c86670c3c0e34153800a026c3cf857b1d4e038c6124131826205fc002809b0f4a054a178d2bd038f0d941c6835082a715ec75280e3184504c604d87a5000a) (ReplayFast.packedGroup 6 0x19ac6e78b991d06399474f87c11d25079617b823282eb066c047c2331eb22c3c003889702fe3f9417b81e508f2345c6e783650ed20e1c2cd83a703be30647418e651d2605342d8843d016a160433695bb02ea1c6cabf95f10d121fe495d86090b8620d443b881b10a20a3c18282a9011e038411484550e810bde496800682eb05d4070865884fb16c41e042339eb209f41198e35000e0e446c18d17173209bc26f82af88f2399213ec17f1c6a30641198d831a2e099613781a983523a0a119c0071d5e08cc06d819b24660bcc1674233923a036c0cd92330caa198cac582ce800f001c7554227861638020a9c48b02dd001e003818904c9001e003819504c901fe29b848b046616dc42689550e9e1c942a740079a2e3064132807f02a6001c0c88b0f1c022e645f187f90fda18944528e92800f001c757407f82a609940038eaf161e373c0c88fa906d638045cc830b17c6229c05887f90fda01fc230415d8c4a21ac72e415384ca001c1578eaf1206327203fc22902b9001e68b8c1904ca064400385b7002a089a003c00700fe099458788a503220e0413e85970f023d443578b990e4e054c32d88ad04cd054e1b08153126109f61328191044f399445c8b9880ff001c1328317037d001e113807f000e373c71a8c190b2e3d4438d881303222e645878e010f261fe441a8296800f09f400382a386f634cc64e427d84ca09d60c88b9884cb01fc71a42279a2e0e6c03f8265054609f413a83a505ee0c54113830b1bd1089e0588371062a39546f485af072a0a149af87f90fda20d4113891b02b90c562c4839f117a37bc2db839501ce577447b42f7919e2ffa151cdb1073e36ea13ec07f04ea0dec6998e65073e322213ac95b1c2909961cd807f04ea09f413282a316d22de45b083a5062a2e142d782df0e7e0f243c786db0ab2574c7df8f5085470e6c03f827504ca09f40c88e151bbe3f6470e87a90b5e351c16f829b8e7e4ab213ecfdf1b4509d65f981911649099603f827517324d8c1d5876b029e0e1c7ec95bb0cda4ab402c86172b921c94328833505ee099213ac9a5032224dc70a40ed87160d941dc822710a503962a883450d421abc392865b0fed01fe7558d1719f60a6c07282a304ea09f434c80ed00fe05445cc83a9071638021d4c119076a2a7413a868a844f052c113407f8d322de46f4814b07160c3403f83a907711a2e1dc885308c3052c70082271b9d0ea642987ed19e2229472e40e5853603b473280e51e120b3c1d48de524660d1c17c826283db147472540e599f60a6c076827d0546399434c80e502a30e046f240e5973203941c68d8281cb07b42dd859702a209d43b583b910a61fb467892330f223a4c17e80e50ef611042618460844f02c4142822680ff2de46d8807f1bd202c404782850d150a6e151811904fa0a6a345c22710a507b61878dce833b0e0436592ed033a4cd200ec59706360a240f6915713b20bf400e41ed87020ebc39681ec8aa325341a289230e561b743fb42a3961e060c60c82a319f5153e08280fa854723c41da88e704fa0abc15182a7854e1a8435789550ec61c9c48f42a78b2e455c4a6868b0e5a1b7442642a38d324d8c1c7816d04ea0ed47af83b910a2214c95d87ed1732066c15385b70a6e122c2a880a902c2153c0ba80e1054515462458597099e16443928954854f0e3c13a83b51ebe0ee442987ed12fa373a151d3e30e9e2554119c72b1271089e41a87ed02c2057415182a70aa208c411382328f8b024c36489b32b824f020f6c727134e196c99a87c503da1812478c3b511ce165c13e869911e2261c1c082af075e25ac1838c9d0efe4bb439687270d42167432d88ad0f1a18ec1054987876a3d7c4b5c275071e261a478c3b511ce0abc4b58307193a077c7ba820b040a185432d87c50caa23c24b5c557071e09d413e8699077225ac58445578b56155a4b5c2af12d60d1c1f38c9c92d703841da88e7055e165c4b58c9c934f165c36587c50ca925ae0ef896b0d96099a4d2cb4d10aa2e12034c40f00d1261e1dc885125761e4e700884f1d3d0d863c9884f06c125f679c8e92926335c442a8e728f2735e442a8e7a85fb1a84357865484fb345c67d827d05f90d8669d88551bdd09f61b089a506ca09d413e89a702ae0abc3c989871b9d1e4e1d785b7126225f43c949a782fe26fc08c83b5153a0ee442892bb05e10d860bf827d137e09d41b289a501da2ffc6f4830d0772214495d935f0b5e395213ec27d05fb05fc60c427da6c609f212fc36104be0c12157cd8310aa3a0a13ec387134e0f5c4d283ab04fa56ec3368dcf0d421abc39382af057619543fb819d05f9269e0768e64934b0634587497d8dba1b6c34586050d5e247c4aa4931870e166c3a787530d9625543e288f98d5e1a2a2c1c14b06ca02c449845538a2e4db21fac8510aa640d218ac58306290bc61fa897c81db3aac07682f091770cac0e9820c85e330640bf88bb173103b675583b5088e239c08c82f1153a0e3c68b8e831c020d9413a85af01d90bc667d82f107563aac2238dcf117623e41c082891732053c76089f692e70464a8842f199f60ed422388e7023205b40038973076a111c47382f11d56261e1d7827d173216dc65a859b070e12be365878e85e30c3c14988f91a2a360417884ae92fb37dc54f8e7a895f05347028d4f095d))) (q (ReplayFast.packedGroup 6 0x60c16a817f03ca0bc4083839685e30b541da838104950b5616a896c85d70ed44ee42d583061e9423c835116290aa62cf85a11cfd099647f8183076a1e9c3cf896107022d2c13242a58a2a35d20bbc6ab02ee1df2151c7a51bad09961328275820e383404d42659626079458b424b9bca2d2c4b0423d8afe15e45c742338f4a2e82112c6ad176d05c60a680e7049205c4126824b107907b61c785e283cf05341ca8767109e1fe43f687b3044a0cea0bcc45911f905b61cc817882931b64171895f0e1226bc77284790d79045e32b93bb0c2e1c2207cc0f91ec90406009800f022d023e02083f0800f001c188808e815b07b474f40a3813e4e6a047c08f0312028a01cd0030072465409190d48147327400380a3015a1aac5db40ad8146001c04781e71a79023e051808f000e02b464e40c182320a8a056c38506420efc1a792ca811f001c051808f042a02b42cd866d259622da047c08f023203040cd4091869e0242060c08f02320304080832f179a001c2cd849f02da306469e8007020219b405195bb0b3633a43518cd3011e04640a485f3239a0d3c4218110844f334c0dc838525da1df419f84090ab215843938b3526161e3c320859c8183023c08c8007014604040cd81b9006625a4add866d018217cc35188e30c0a17d40f495aa8293001c3558101011e039c0a441018146001c165835f020105b663588891935040604781190202066c05180071a7a1aac01980cd131e19b20aec5610ad212bc16841018146045411940a3814606246e7808f02ba089c05181010742001c10a8191173238041428e65183216247a5882282bb04041658006829334ec0ae8be88203028c080823d1b9e001c04781190292089c6c182751a56023c00381891d5e1da420385770d560e14132828502d909962bb8be90f8e22fa0a4c4070ab20e14355899d094e27c41d281488227044c39b4101800e028c1c28101047a1aac20984a7133a34ccabf86e9094e332c23f93d2847b028c0c4823283a3003c06a4101800e028c0c489150465028e0038101125634f40e88101075e001c10a83850ed602b42dd80a283a3040469e8007006608542f9803f09ce07440a783850b9a0ebc4e0416d81620db40a58f7b02c206bc3f58f270479040671a81011b9d05766ff8de9078a37ba080c15d000e04045d384a7093e1c6c2c98845173104060ae808f02320cac187800704ca05b467d8c1910f2164c0478119000e03645c5819b020204642a491ab05472a9c43f416d82da09960bf8233846630620aec15d04ca0a8c6e7808f1b061e1400386ab02320e14253849f133a2e642c980b1193a0364abf89b71d061ba42a68bed0d9a46d2151c2a302ba001c152886f1ba50a960ae8eaf0fa2001a0b6c16d015b02b404742a382ba023c4b98265974e001a0aece35046605740474233916a39920aeceab1cca373c6c18c19071a09cc0bf88731731023e003831107360654003815d125638d41cd808f121906a63558947064a13ac16a415d800e0c440ae4177847e090430f834f0ec105761cd819511cd023e3e78e64800f001c04783811696345c04781a9114a06240ca835f073606440ae8c1902ee38020aec08f000e05741998eae82bb023c0d48191032a0e6c1af8189114a30645cc815d28261e4a0d4c1a91c69079608a8264835306a4047800706ca22940f2811904660e441518a9d1cca3a4c0bf8b9902ba137c3f5826f1122360c1d682a51a8603849b6847f17d90a967008f171d3e16a417542a3846606a40bf8e65173221ac55e87f5011e2294749814b0ed23a7c2d4848706ae3a0a119c1e50232023c0d4800704663abc132c3810f220ccc36a82fe8467023c00381151d5d07960d481830735078e1198978835338d40f2808f000e0e6c13281a903c6380445282a882ef05dc5cc41e3937e229460c8eaf06662e64178941302b906a6132839b0352023c0038d83193a19b439395bb03c618220d4c1a9153a023c003866d0e5a1c9c7578977137e071c42892bb05e23062132c19b04ca023c003866d0e5a1c9c6c189f513d10996003808f022a0992047c08f032a38d4047800708f2079608c81e484cb30641328eae852f214c0e341a984de06a460c41e5854a3992047c08f1a2d05de480815c811f0bdc00381e525820e6c1bd8189011e06440bb85930efe1c6c182829716b22f6c6d88f151ba50a5e1cd82a317320a5c419883925761efc5f1886b17fd0a8e1cd8b9b05464b7414b43058b26574c34e837b0efe171c0df87d310261b5419685630792197c324847f0a96081c2eb8c29099905de0c892c1031205dc757839b05532e640ae87eb25762f8c60c4177832203640c48fd125820e6c0df850f060e05dc5cc8a4702220dc40ae82a90f7e0a146c18b8b04220e4c7b6834085ef023c70041e59a2e07946e742a99b7e2b246e38fd70a71079671a82a903ca023c0038b0f1c020e2c5cc82f70ed2160c15742f79c021cc41878b9901da09bc6c142a983ca066a151cb9b10d639a20f2cd1703ca3272147c6d912f20b8c119c64904cd0796003808f03ca19b4add872b0e4a1a742ce865f1175079600381d3011e2a74195820d0cce2fb42a69235241208a48af408f8546023c64e4175923a0ab4352408f9c6a023c003823303be07943b4817504ce078c1f38abd0da60d1c2d68d171696) (q (ReplayFast.packedGroup 6 0xe3c1ca8ad0820b0014275826514fd02561498033012a16f40ce89dd0bd60ddc1d083bf0a361484292899b13620414148419d914a411c153854e812b0a4c01985bd012a27740ce8998812b0a4c01983810f02165c35080950436110c0c8896113be1b740f74443852600cc1c087810b2e11cc2de88a50a9a1dfc0a8819b033a248433883a1077e0ae454d82bb0886251401c824708ba1ae40778bf9229647848df86ff06b1110e4528151052600cc15389c5139e13e413685a50afe110c2e044619c0a1e847034443915e22c495d87ed004618946fa421b8436110a215c5dd0bbe23e2082c105057614d20e4c8c715da1e9458c40f78afe15ec53e40efa3761c5c07781c901ed05461498150876f1e7c58b4399903e2c5a1a6ca0715f105861b8857f02c10cd661d83350de21bd494d4335a53e1bec94e419d86ee1b5a0b6c21506fa2e1a071c73d02d900ce01981e5067a089c07184d7033a27244e78773114a411c547839906be2c0c56d8335076d06760d28a9a82ab18c487440e3844e0cf40f2803302aa0d4423c80e301d2146c0c8839909da15fc158415583ca089c19e803301c622940c8823d0a3627f2071c35f02aa038c23c891881c7055445292c101c627120aac08d1805038e1d2837709ae16f42a481110a36347c1908c4302aa45dc8e2824d069900ce113833d03ca00cc071819d071a1e943cf83b789ae2a3c58a8b1707022d2c08a88a5132a2b6c823833e833b2ba4071c033044e0cf40f285bd076e4aac0ce81d50d361e9474d857901c50ede215819d0732075434d851b01d238ac158419d88c20752019c965078e00cc188850e806725944b081e50b7a066c1c08227067a07940a7859b05ee19b4add872d0e4e0edc1d5904f0cfe00cc3fb82bb03390ede26b88a50cda0e0408884d70b7a1524823839909d20edc287c08d09110ede1eb80a9057e0eda274c68323a203c470287a715a10ede26b85bd0a92411c2cf80e90e820d348a591bf076e08a4671434d8b7a411c2a491d085ef307c3d38bf4844f089c0ca82f7069a11e40ea8b0c869b0cf40f2822705ee0d340ca850f09d2143c3d08ea48a1f30541da850f088e018458583c515f5143e0c8831109d7041c57b434d844e06540f2833d044e0bdc60a834d09d21e842758d1289d313a475144eb90aa1e84740434d914a06441a68d110afe16f443f84eb095e39f2275c8551cfd0d365c98b3910aa2e0a17bc2f7032a089a17bc227069a139c19e8005032213ac4e782f70a1e153e4e7852112521e6c74a42f785ee143e452826a85ef1694135826d05ee15fc28793050c49143e28788551d29143e73a879b1cf113ae00281910b4a16dc00a93630bd613ac95d88af09da143c2928473136113b62768b9c8a1f15fc2e044eb8b4a4d744f3434d844e065411381e5069a139e23c8004869b2464002859710262712113c34d09ce089c19e81e509d6143c2a78c150f4a3a940c68b950aa234440d48c968aa316fc73f454f811a2c32287c34d1c6113ae1a684e71cc50d362738005044e0cf42de84eb069a1e9428785390a9e23f411985511a4227842db846d12de1b043a9874f261a19141a789471951153e2bd879f0b4a0ccc3eb8e8f26ba4aec457847f08c617021a6c4eb09ce0014113833d0b7a143c2b0818d0fae23f45b685b70a9e1fe43f6886b19c62784236896f0d821d4c3a7930d0c8a0d341a789470e124ae423f866f0b32311a2a7c7d70a9d1586854850f0ac227842d2935d257622bc2e0847f203515861998e21078639022a8c86b0fd64aec2a7d35d13c114e60c680048a1f157c199821289d7089c0f284eb0f3e11541998c2489d707945fa44e788f2089a257d35d257622bc2d285c088c73a7428f8e5288c31a6c22acbf50f4a308a215c5bd2555089e19e81e5044e3a84209c7a71c61089e2de89dd114a25849b18413183e0e6471c8e951c0a11545ce842b000a12242de89dd12c23a242df8d1b044e328a215c5bd13ba0e044b0859706221e043508e891a364e8c04a8607085511562d28381031a001458983d70a42039c18680a90e81104e2de89dd0f4e101e5fa8407127a1222203c31119c6215471043c18a2a0cfa19ec2991a5d0cd63a384e085e30e5419f42a587561b8c3c64299866a065414c833d05aa0bc445282a51af90cf614c81e5067a2f5416a88a50d3635846a58d7d071e1e7c6c78115075334fc19fc0f105610cf614c82d505e30ccc1788d4a844f0c944c095ab1216089c39389d0866b0cfc6974173890e03a429085790b4a05342e082b1115e22c419e92bb1122206c19a817286d74b04098433f86d62afc1d48191067d0ea64cf89c3114a06445a881070b2e204c7a8871b1aea265c6be439781e247a21b5c36b05330a646a5436b86d61a6c16ac2d51a950dae0ea8abe86c32b2c0468db284971e846eb41e58312092c0f28da6868b37643cd8dd48497060c0a8c24b03ca0624574817f020e06242de834502a227721a2c17f067f11e408340d381a6541a19dc51b15d1092e0c1824a866b118c35b43179c62146470743158d9a1b1a182c515171d0bfe3648e228497079448b83810312092c04d8ae885ef0e041888b4b09f107960c181e505ee1e9417f827515990bfe6db808d159d0bde0f287a708f23752178c79f1b1d0b563d28d8c84cb21ac55441e584ca) (ReplayFast.packedGroup 6 0x2ca4541847904e9054604280610b3e08cc1a884550a3605420c7c08500c211e40838ae882a318ac0f2411581d6134206dc479020d021603080db0352074c0e4811508f20e642c9849f114a05d42cf818f02a20924042823c849334fc4408cc0810b10f49ae80930b7e1ff466c8cd10f7a0214406415182ea15fc0a88d6d047b164c24f88a502ea37c4682864b1b79063e6b28deb19f2192c6da4151871e167c04a83a8822b036c0d481d30732045423f8150822b11e403081c9047a04540c78e611aca39644bd8db4831f15fc2cf818f1cee188c6de418f8afe02542e08d75031e0cf211ec061039215fc1c7833f0b5107260e481750b2622945b1849f16ba2cfc40685ed0e7e09bc1718b5083930e3c26b823d03922e3c5c4825f16a2225c12482e284bf167c2ed42498e7e13845b141d38352036c030847909ae385c124900b1c52074c6a5889705c63784182825e849305d42c98de1093e0aaa0e9c59f09ae402c04a8e20835311e403080db03a609240c18c03035214640fac47f17f506a62bf859f0352577c2ac849f0b8215c45e241a9927e2f540d48c0f02ea164c4528beb093e2f7c1e58bc483532f542cf85bd090e09c45e284a708fe1c6c0d4843f03e909c62bf83cc8493060c59441d383062fd206dc47900c241bc2af80db0f4a092436c81d32b6234820e9c0610466167c43587ed1162074c2e0424981b6157c16a818308aa1f8c2cf809503a7146423f858081b7157c030823303a61b644f080db11da1a4c71f41d380c208cc0a5855f05aa060c22a89e10b3e0254049935d0ffa200471f87bd11a213644ab40dbab62338a042c4db08d501860c880850b7a143c2bb8e0d00c2063401980852b7619b430b83870b3e135c2de80db06220f5c35081d301520f1c17b93390a3603a42bc82fd0fee0a9425d95fb0e6a0d2c3a0419d899e067456f8d9f26d237720ced35d0ffa20940ce824926d2331442a8da48493381442a8cd6833b1a0c57387bb1541036e0c6808502f5026e13887c4810b06442bb84c1010a026c0c683b70aee01840c680db0982021404d8aed15662b7456f857b09c5036e2bb84c1010a026c0c6817f072d02162bb859b093e13040308e0d010a05d4452818d03aa2a3c5748acd155a2afc3258ada810b15dc26080610b3e063406d803303aa16b40ce808505e209245638ac50b062b0a178c34915620f0455c424986c6053470684d701b6044426081d505e203c418482850bda213c124832b1f410bc62cf8ad315aa160c56b408583aa135c1a485bd010a0bc456845ad8aee1304706818d03aa2a3a2d4c59f1bd634fc6f88df50b07145404a45819c1e1e9472844cf867a34c49b48ab284bf1cfc27040958af6176a030c4d7032205fc2678577070e0a3c0c680610f4e097c18883d7012a0f1c17b94f30152212c6ea425f831a0a3c0c8817b891202341e34061899e15dc0c6828f2b7619b430b8387075e1db40bf8191029e135c2de806106220f5c3508095078e0bdc19d933901d215e407286550fee1ce4449878f0e2605ec12f45798222042c19591dc80c30634147817f0322122403083c6851f0e1c1474577832225940c8818d06a211e40ea44cf8aee133c0c683b68aef133c0c8818d15d1133e0c885bd11fa026c0c885bd0982143a24cd31505ff19c4077425b862a0bfa0d6c49926c9057616583af070a08540ae92ed0efe17dc12d86b1035a22b44554305872a0e3c6f041a9822a06a20fac18317bd06a6355891d094e06a4182860503ea1b5481544cb8b26133c3c184ca8ad3060c61245618e0e242a228c76d075e249c34486b108a2000c961455786da3caa0bcc17913b908ce1198b6c8aa3135c423454f8b5e1cca1b5c11906d514d63d0935484eb046413a40c19ffe0302292c5e1116504c608c813080c3111c030452193462fb2287c9611a790d263a2839a85330a4c14c415d8692057227cc5a50aad0ab62f382ac83ab04640ea41ef823207ba019c293006503de14980f6844f0a4c113409b8232026a046c4470119041e08c810684930e4c124425b8ede096a275c3951b3113a62cf85a517e1110e28a8e9486bf0d7c750416182c2337479c8cc482c321ac0b08e11016e36721ccc3fd068e0a3a1afc5191c990ce61848b62860b2294199854485570ce4427428b8526065407b4265909e37820e4c3051729054628c85151c8d03de01980f703de05441e38811125607220f7c1ef01ee0df41498033042a16f41328311261e2772132c1d50a1d07be07b829302a200ca0f1c3af06fa078c2ea85f683c70df410a824112fe0a2a0a8c37d042a0e8475e85d5055503de1498033012a0d7c171873f2bbe15642b186d901ee0754002815103c60d4454781a50a223b944d786bd0e1218eca679321086610dc26581ef04c9078e1498033012a0d7c17186d90702078a1cbca910f3e2a1a1afc09501ee0754002815113920edc452839706be2ba21cbcb0d0b7a15248238a8f0eba04441cc839715b50d4657487a5162909965818b0d0c162b6a10dc9af299d07be4d0895f208d03de23c8095812a03dc1a885ea81ef025414980330702041407b828912420ebc0ae8ec1078e27dc08340f7812a041400288a5208e0544149803301ee27dc7ec89d6820b026c4e740f7820e03dc54785a50b8222bc45892bb0fda04144278ada833b))))) (q (q (q (ReplayFast.packedGroup 6 0x39606d801d1c624d8c6f0895f05aa16dc3b6814f02fe11542d2818d06a2159c16f8e290e7e395c3ac89e108761b042a740db803a38c44af82d50066157c0c1845500c227842db846d12de4d7436087530e9e1fe4986810906860d3c322824080c30074030409b82a238c4046c95f044d021613881ad06ad01860c68033800a2b8c0468e12803b16f4030808500660074287826d04d60e842bf837b077e06240ca830701ee27144e7837306890076019808500c2026c00e8189032a036c07b8b5d159a2f7c6de857f0a36041c0b980e91b860ac407284ea81b717ac0f78248803b036c3d3809b1b4e03dc06d87a7006616f404289dd0136369c2288ce309ae2294805806116da15fc710859f03060bdc1cf85c1091222bc00e92bb04c9036e04d8033010a018426b80db0312065407b8b5b15960d845ee824901d20c440df8ccf060e0dc407894f30afe039410f8d9681e3110c16240db813602142de89dd1baa03dc45280851d2a110c01985bd13ba026c6ea84511a360e040308b9d0b3e060c17b8271091210ac2cb801d0efe3814393839501e2196c14d8434813700cc1d784d70136043408a857f0066026c0c483af09ae065482380db06f606fc125830705ca097c0b28ff316050456019809b03120214030859f09da2ca45c4837b032a2a0c08381730f021a845c7844f01ca1b745b1888d079104360ca80db06f606fc2c9877f25da185c392865b0a7e0f2206dc033010a01840e489991a66077ca25409b80660214030859f01360f1c28d80db0f4e173a06dc5bd13ba05ec18883c7173a346c08a8e0501ca036a04dc5bd010a2774149803300c2167c26b818305ee026c3d38e2116da15fc086859302ba338c1cf848901ca0c146f080f1056211cc18b410d8afe38a4805862281370214019818305ee16f44ee8061173a026c70282cb1a36036c072848910d61fac95d8e392562038422f8ca281b716f44ee83af0b3e110c13884890b2e3a54086871b0ef61dfc35782fd26761e3c32d85630355026e0308085173a0db42bf85bd13ba0a4c01983af1c72213c406809b0ff21cfc2c987ed255a1e3c0ae81630db61b742b18d1b010219ac49184890d5e06ac32d409b9fe63a52019c1490066036c0428061013608f41bd81891a66079c19e8acd020e0c4462d8cd11b7a21545ef41e780c2021406d8149013608f40c4837b1a66079c2bf824b04ea14f4627427581b6052404d823d06f6097e6998a9a8497167c547851b0c5508f606d81490066021403085eb09da267c124857f0a7a284a04dc14900660214030823d067a07941248acd020e0c446ea8d9917be33446de8395013509261258dd4847b052406d808500c207240c4823d0afe092408a8beb0a7a34fa124ca8f16262afc57e83c510aa2be41888aac847b07240f3cb511506041c1888b8916522e7442a8b3e839317ac230811509d905962bf859f15ae145431141158afe04520a4c19501b701840b280db0f4e2db401980850b3e0f1c19d88ea81b7059406d808500c205245ce818f8afe00cc1e3817b1b123754188838d2746243a08ac51b022905960b2808512c105960b287a7010a3a240b280850f4e063c7028183183e01845ce857f1b12036c26b935d257622bc0e48e950b26079c23984890b7e11b468d86c1070a4cec33092ec83cf0d7c25741c98afe167c28a85c0831f02140b287a71d1202140b287a700c22e746c48183183e213c3fd883f0ffa1ef4078838d01b6024c0c78e95114a37542f68309050a4e8c16d8311049e26f4244418f81e215fc28a82b082cb052406d80851a96060c2034149810a38e206dc965010b018404280db2582063c0ca837b031224ac0a48d33020e2a6a0a4c10702c9036e0c7808500c2036c1bc82c9042a4c3c0ca81071391036e03080db031e02140a48195079e27220a4c08503920184042818f09ae052422c82e30e7e18ec3af870f032a04445418a8f155a079c07b8acc83cf167c56d836d050a0e540788f2f162a4b940f3829d23b1063e030808508f2041c0c741c9832a27220c7c1890b3e135c0ca8449157e2bf4547809515f1059656d8a8f1fde0d32042c061010a063c0b2869b020e07241db8ae8839302140c781650d36084c452806116ee167c26b823d0f3e2e8c84581c913d624ac0c18299184a0254747423d810a063c0b2869b042622940308b770b3e135c8058b6d039227ac49581830532388404a8bf483931a6c1e6821282cb11e4042818f0392164c24f89eb02ca01843cf8ba30afe167c109886b0fda22c423f85c10a32394a0e9c49f13d61e7c3bd868911da3a3a0e4c16500c202143cf8ba30afe167c26b908b260a254a0b2c47f031e05942c9849f010a27ac0308b6d0b3e135c18b827108f2084a0d4c5511c8105960c7806109ae05942cb86a90ef61c6c8058e2916da121c0d44165831e021403084d7201638a42438b6d02ca27ac253871b035310fc6d3416580c202145b68e2909ae402c109850b0b3e369c9828164831f16f404288fc82eb02c405a8b6482a30a8c6d34085810a054403094f082a30214030815108b2036c5474151831e01840428151006606a40ba859308f2042c24f8107069a2ab455f87ed052d06a6030808502a211e406c84d7208e16f42a481a90b3e041c5478af916062b341f180b715fa2ab47c287c08353) (q (ReplayFast.packedGroup 6 0x3dc00280f101da065c68b8eaf13ba00144868005020a20446c14105800a3a0c23c847f1cca392c2d5935d087a0fe4049931081ef065c74f40f18f0a03b40cb88fc81db00140cb800681c7001407140e5a6c623f2071cc1b18390386492859c81b700146c140c5800a306204dc09b018a1e8c3cc8eb4818b38e43ca8e4081373acc75c879d1c7d02560028e34811b00146e740859a0e1a3c3468cf280ff4a641d94061862a35243628d44806705340714023897e151a00ac309002900762ca80c4802b0d8c77a4005803a00cc1458085000a09241a28191032a2b3408380150b6e3722002c0850066008c0ca800504d604144e7837b0322165c699826d0efe03841b6882701621c6c142830b1e450016019819500c201fc4098597000901fe019802300c206241bd8d3303220654076808d0136129406d406180660e940c88195010a025407285eb09da16dc23088270f1e1fac39f883b113a284a011c023106201fc03081bf006501fe4cc8023806600740ca802325820dac0028b0c804700cc0ca801d0046139c2544023803a03c401981891762169464681951536064400e80f700fe209c4af87eb25764d740118d3e81ef00cc1d2801d17122d8c5418b951652168465082de80c30a4c00e808500c20cb441880f1a6c6325a076c01d16190396135936301290386704879b1c09036e00e8dfa813700745ca4095803a0a42042c08500c2139a042c06108f20212046c01d18290216019801d02622c3203fcc99175a318c12e8a9480c30654019c5bd00fe143c23c80330f3e01fc00e8ea70b7a23f42878213000a14e45d1806103061f5c2c98537184a376424f81d313d61c6c040886b19561fac3f887ef257621ec41b92b101c23a3c9ae93651b1e0f4422f82fb0bca3822030c07f00661e7c00e8ea7000a02142de88fd042614e45d1850f00c23764113892b13d609c423f8462810b16942b4406180661e7c03f85bd003a3a9c29c8ba31d3a143c4ba8a02806701fc2de850f08f201fc00e80330b7a23f40308da7031a2db4113850f125627ac109818317ee22947148e410ed238841b8857b0102058c3f8887b0fea052c042406180fe084c2de88fd0a1e39040308b6d011a2fd404a8593093e27ac71083c311da352c34492ed0ef60d0c1a3872b0e4a061204ac07f1c82168c0308b6d0b7a143c714897511f5023600e8183006501fe00e85bd011a277404a87a71d42026c03f80f71ba901fe04a808d0f4e16f44ee809b0622346c1b2801d1d424d8c702838b0b6e0a4c142830901b62e740a5857f00fe0f1c195818f01da209c7bd83af0f7e08ac111878f068203c481b407f812a1e9c04680db173a0074750809b03060bdc3d393631c0a0c242de89dd0622346c2cb85b71d120e246c483af00fe1e3c74a80f1111d036e04680950f4e007475093631c0a0c2414285bd13ba026c1888d1b06ca05fc1c3866d031a0bdc1eb871b078e169440e935e8137023404a87a7003a3a842db85bd13ba12240bd818d173a026c6ea822712ba32d41d786db1d12346c3c7876313fe23b204dc0950f4e02342de89dd02f606345ce8367003a3a840c182f709124d8c702838b0b6e0a141848e8901b6362465a83af12e21b6c3c78d1b0ec623b426f828d0456155c74a40958b7a02344ee801d012a039404d8da701ef0a9c11340e5803a023404a936301ca03dc17b8109078e16946f08b6d0aba4d7a084c0e516da16f404689dd01360c446718e3901ee0bdc2d2801d012a388442a8d4b00fe38a44ba84731c1d03de07285bd011a277404d8293003a02549b1923303060f1c195810b01e201b406c901702ea46ac27d82ce81e31abc350876281cb026c2de808d13ba0c44149801d012a4d8c2db817f070e56ec0c682f707ae1abc35085a5015221d43b188430a1a0ebc289819c813702342de89dd02f6063400e809503060bdc2448e3916da38841e2839f1a9625c46714095882638ba046c01d01361e94072808d08f203c44af8333000a079419e8bdf1b6a36f447992b5012a370c28f847f1b5903c60ea8dc91cc62c341138459125622940c692b51a222e54138847f11d102360a8808d1d49039604d801d01ca11e4078895f0b6e4d8c002818d030623cc95a80f702122d446ba897508fe356a084c1091cee37c45c487db06123ce438d87ed094e214c0e38d0482130d8c9ae87f90fda042479c8e611bea0a1418480da82130d8c19c8b7d16c60a1406d40f7a56a2ca4607897503e903c60ea8e63161a060c60a8e7f055206345ca80f1073235f2078c5bf012a344423f849f0b2623a2072c09b003a1e94752836326c6381c142830908f2026c3d2801d1d4a4d8c703895f05aa16dc2af8005030611543f180db871a4d7421e846d01261fec95d82e1107e214439f83b9049e0b7204dc01d01b6026c07283331b4d03966d0822708b224ac34d88a5051e13a466f8e13201609c45b340db803a036c23c8e310b6e257c019818311e60a4c0c68bf516da03943f592bb128503960b0838502ed036e149801d1c62257c9b182d51bc20a141c980db01ca15f41b78233029603c408583511ef6209c0d787bf1766338c10883410ece38fa078c0e5046615f406d801d1c62257c16a818308aa007471885b7052627849ae87f90fda3ce40fc8e290152122c29b84730b2251f49dd80fb0eb1) (ReplayFast.packedGroup 6 0x4ac3ce8ea71cde30946ec858904c104ae70b8e3117ea39041298da6823f04ac461811f0246435a184c725129d070e1ce81c285fb46e408f929c852f066400341dd8f3a3a72092c1711d423a5460f81dd1c7104861a4836e823b0474092812121b50a162b5849300f109ce22b8e5684bb097437f83b084bb475c37991d284b70d440cd406b8062180421090a700d508be375800713ba001c16a822f074a06b412d83770a05096e1a881950322023406281c902ee087c19b85af04ba1fac14d92bb074e4d7406d40e787f204c2058c0b1072a039c40c92e4845f1bac1d441b7836e08bc8a8822b22cd08be114822f2425092e290854d0d7e036417880b7236d07560ea81f4846708cc184824a82f3062c003818902f109260778130844f0f4c0984015850a0e3c18783630029058e24592e8826304c47298163044e383a0b1c19902c504c6124816302621204726413182c60664707834b17f60e3c1da825b1c86058c2c7829719de064c24f84a30bf22dd472683af0b12356c139819715e2379c48781311b5a2294723429797f6096c7218163052e393441581931ab62dd42df8e44852f058c1e0825b1c860e7c722425b88ee058a124c18b02c5089e0b187850902096a075c0eb061a154a0f7d3150032006c1d141d583aa0c3c0f740b78492089c12580b7052d092617e824903a50f060c98b74877f539400343b9887a153a0dfc18b06a205ec3ab81be876f48043ba9204856b085415a810904c501ee03d874883e707cc83b43b3841a56b410243b18dee47aa1d3c199074d0ea61d0853502f50e9e0d68d33068e0f9a086c66502190e8600382d4873b163c003439b88f20b12083c1071d9d0e6611b868f1ba90e5e1cb83991872321a1ccc68f0d1a30b21cbce6b186a1a4c6524393874e567a1c5c3a711810dae3b5836a870f24441f28041257d0e061f690530d2d0dee32f89ba854b0c3418782a486e71534290926a849302cc12441738ed21d9c0b940ab863202aa1b7c09503262db21b6cc8b21fa2eba1b5c76d01350d263ce8ba284b70d24726406184b6018471e4331865e205c198436589ee109c2e940d386fa0714069425b80c2096c6a64361990a2ec46468ca3078a313a1afc35b09dd0bbe17795c282e305c45b542eb8b6a0d3c10a8219128248720b8c171000e0baa0b8c193173900560b8801486af01cc34342cf859e141402f94c712c50d4600386eb031227720ebc1d7265e44220ebc1d7083e106491c434d9f760d34921842324890d3620c841b249d06a642381a91c650d2e3d18e5086931e7472943458f3a363a1a0c5170681094e2c4839d258d0056073801507ea094a1a0c30f016a10c2042c0851a150cfe19f8cbf0d26358a19fc68f0d1a32da0aac5cb02570cfc0aa812d0256433a19fd0e523ba04a48cb4317966e1a3c5bf42e193de2eec3478c0484b3155460041db967a076c5bd420f8bb23c6a0e0c1990382087c185829a83830c1c68f8377033202320a6c21f019b04640d682e1060e0254187808d062e001c16a8767029a0df40dc80cd2a0e2ecc0e488fd01520b144e5833302964d8c0bb843d0fd609fc3f492bb250e0a3c07f80c4829b001c47e830702320b840d68095061e023418b81f9029a031491987910e76198c0e0820c829b025408c82e1060e06b4187808d062e544404a800705aa0da43b3814f06fe05fc062814d071e03c41d5904f041e0cfc06d826f065a4d8c0bb827f0126096439f872301a20a3a19fc6d92bd906fe91987910306062436c86d115121d8c0df832b065e198c0e0820684130b540e48465051d06fe36887630db22a241d885b902fa13ec20681bf0c26188410481ac837f1b64544847f0e0a03bc10581be8667331c199433d8cf21f9c595433b8fd64aec1964339880a180c4dc4333845a0b2a196c0db26ba05da18bc00713b90c560c2935d03390c463ac8404860b066471c4005800a2a6217ec005171502b600280ac800f001400342f7800a0e6a178c0050e3d0b9600284e485c700144fc42e1800a2a7216fc00510b90b760028d8485b7001452d42d5800a3ab2165c0051ccd0b160028e648563001429442af800a14aa155c0050a5d0aa60028526854f001429842a5800a3652151c0051bbd0a6e0028e00853300147014297800a2c02148c0051c4d0a3e0028e92851b001473d428b800a38b213fc0051d3d09d60028bf284e30014572426d800a3852135c00513c909960028ccc84bf00146d8424b800a2b22124c0051b7d08f60028da2846f00146e84235800a374a119c00515b1089e0028a8084470014588421f800a2c3a109c0051a3107e60028d1683eb001454b41ef800a31620f3c005186507960028c6483ab001463541d3800a2d620e4c005173106fe0028c7a835b001464e41ab800a3a120cec0051c39063e0028d78830b00146a3417b800a3aaa0bbc0051d0505d60028e3682e700147584165800a361a0b1c0051c950586291851d1d2105763538f8c82a3183ca6241498ede1dc42ce413186ce4b346784115875e4872086c9510ce1042e0dc837d259620a4a83410986865462083c87d045608bc8a74105800a03b471a40f7812609fa076c00501da065c0038b991d5a259c002890d000a03c40038ead1b9e0abc002838f02961a4c11b8235041e0ff46c140f1800a001c47e40ed800a))) (q (ReplayFast.packedGroup 6 0x49e96f82a481bf00348fe84db09ba049c903407b801a47f40fe807b23f210cc23e800d23fa097c26e91bd01be47fc132820d260647c411788cb060622a4099919c845f08bc9d94265801a47f412f84dd027246f212fc07b23f2013c08c8433001a47f48ff8629054e539c12c40df8232003406f91fc80f7046400691fd01be00341fb83d1087218ec03d847b0062013c08c91fd04be19944648069240a1f0c3e4870f26f24c5c2ce826504b20aa4317849724061eac33d858f01dd099600691fd09ae13743af91bd063e0be4102425f801a0fdc1e8843923fa5154902822389361f54430931704b5074e3e68068824f0bb48de40df85ca481a03dc00d07ee0f4421c80ab0cce06b2006c00d004711f423f80aa801b172c00691ff004647ec10190ee8047008c0a08fc701be47e403d845708b60acc2788603001a081c8f8802323fe467409d8145237a47dc42082d3240a07949fc83650601037e00691ff04a643ba03dc07b21dd02ee1478227058901ee03d91bd004600348ff820304a6012c8fd91f92ada09dc8ce9205005a02642ff80bb0816236c1f7853b09ee4534900800f240e531c313870d240645ec16d867706ad02ee011800d0a8214dc3018207035901ee00691ff21de080c9da91fa804700348ff90ef040647ec03d800d0176081c8ff90ef04a647e410191fb05663f1c06f845708b613c4093811b233a172c01141278b9607d206fc00d23fe43bc12991f905ee55b418440bb801a47fc877820327ca47ea03ec05705b2135203dd3b52379003687782ff23f610dc0ee91f9280246748a6800d024e046c8fb91bd268a45ec17391f101be480a006c5cb05fe47ec21b81dd23f20034a50800d0b960bfc8fd843703ba47e417b845d000e0edc111400d8b960bfc8fd843703ba47e4a00919d028a47dc006807b00fa4814163829d031a074a03ec437097a02ea03dc2ff23f610dc0ee91f9001a117411f92012802467409d91bd013205142e5802d229a013c03d807d0177001c81384790f5901f68fb919d240a0b1c14e8265000e11e41cc407ba3ee125c25e920517920a7413580bb04ca01ec3ef400d85fe47ec21b81dd23f250048ce813b237a02640a291f70b9600b48a6804f269209dc24b84b7095641fc902818d053a09ac0e9825f017601f400643098236467217fc5cb015610bc31e8705240645ec3a693e5240e0c448f882670f0e095c0b242fb83a204c48ff816123f10bae17582fb04a209348e442fba2e2093c8bc42eba382475c12b917285c3256498942cf887a1a4c2c382cf10420aaa019c0e90065010e1bc8042859f0dc4ae841f387560a240f942b9871205da158c18d02990aae040869308a500a62c680288553103c15842a7881e0aaa152c40f07b10a1620783da84c3103c154425b881e0a9a12cc40f07fd04c620f813084a71084098423b883a04c2119c3d5026101960328130842b14740984203883604c20fec419026107be20b813083bb105409841d7882204c20e8c4230261042e18f810a806716bc01940ed876a03b20e2c5930611070e21682ce82a31c040a841a98bde14920b8c10903f905260a4869482db052438a41618c26023a0aac01b03a104ae09881d726920d32092c2a50465048612d817a823f148c098411d88ee39aa077d2ed11ae1dea055c22f02f50296342857480ff15cc492406185c20962022d4130629008614b800708ee064cad38045014a062c0cb88a505ee008408885f902410086003819308fa008402281dd032e0294452847705ee02ac1c2839d0efe4bb435185c70e4a1ac42ea818b0b8a0a5c09895a70ed601843c184b501de0d7c339863f0c72099c180878b00fd02ae98a90e70036003c06a8060814b001c2e2839d070a1dfc1ce800708fa0e1423b838103ba011401081310326569c3b592ed0d121a8c358818b032e000c17b80a500c2036415f8f0507661262052c0a5088a00643da4061823e04740aa4045800e172c00385b3004211f423b95a7073a0e143b580450916132c1af80ab09920bec03089831f95018609885070ce603ba022c39d070a001c97686b10d4617543bf819708fa11dc1c085b3004204c40c995a70ed6011400c8f05088a15d49b784911292262420182fe808b001c23b839d0b661dac1c292ed0d6217540c5847d07020084ad380450aea124414281c502da0ecc1b04045808a260c989864d06c10116098945311ba03ba010c39d070a1dfc00385c5008a018439781dd000e11f423b8193073a0e143b5835f099213340e186890d46000c0cb8575088a004401080d481570e741c286b125d9018600385c5073a001c23e838508ee0e0402281dd02621dac1af85d50aea4bb435184450476004400c82b9119a080c0b880ee808b0e741c292ed0ade0a5c00395a7032e01142fc82eb06624b2c1954045800e11dc1ce81dd032e062c38888490d621a8c14b81932b4e0e143b58045114a122c09082f6808b11dc2b1819705ee062c388856f060e11f4098819311b61ce415d82b9008a08ec10a86e500c20a1420180ef0c7e02ac8158d4b1b1e1e746c440ab8a4604ac74a4061826207bc07786710ce618fc05581610dca40ac030834502490186372806103524a920eec5cb000d05c6af89312825707747144121824205c47358e391d6a307c7508dd50b120e4496341218242) (q (ReplayFast.packedGroup 6 0xac31e9313008e4f94aab802d00960134299849709ae08fc02781f9001a00bc1189221013a47540918067272e015a027d15322ba452402b812301462052026c02b005a012caab800d0a02013c309856d284a1de411f8475009a083c0fc404f8262125c26b923f239e048c157889b264606cc8ac404b8c7a4f94aab8edf1dc644340258501009a013c0348abd038605f47aa875b07760f940e288fc80d3430c7718edf0c7a4c4c00c93e500d250dc2c6859302ee031416282d501261a4c06d8483056a07e2034d0fb21864d34222910f04ce177c12b86730902036a027c48b264e395c9e986110e1e11041bd8672809b09cc2b6404ba1f6438c8618fc5222614cc16c8177018a0a6c049838b01b500b6015860f0c7a2632015c02b03fa075c8828613005a1c1c22e8c9f0cd2010601086b4805b00ac0fe800d221a08fc0fe81d7220a42d4118861305ce443c317802d0ce6346c33491130c7e136c87d81b300b6200c373937908020762015d107026248e4309802b11ba19cc11f81b7005b12040fc402b826248e4015813d08ba01048d3812905ee236c383924d01561acc0c382e70ce249241898327064a0c7c3c38e091c8230946ec85ed0ce900ae0989239047e06dc92682e703f2492418987871a450036877802d23ee013c8ff800d23fa074402691bd0096048c01580690f861f24373931728920a9c8f884d709ba4bd48fd404fa1de01348de804b001a47f4091804f240e535417291fb00d60a9c21488a123f21f34018806880d700348fe90ef009a46f4091804f240e0b948fd802d23ee0b5c09891f927ca0814180880f09020792027c00d23fa43bc02691bd0246013c03580a123f601ec17b846f03e90286027842d00d700348fe80a121dd013e01690ef001a47f4102806b233a013c05282fa809f00348fe90ef009a46f4091842d009e47ea035c02d040a43bc02691bd001a47f409180a9028e0bdc03580a5a1de00348fe82b31f8e07f409891fb23f2116c22b94370c0500b6877804d237a012c00691fd0246037c8ce802d013202940e8813123fe47e4309914d22f601cc07e94cf0402031c0d091f081fb43bc00691fd014a07448ff80df233a01348de920729aa03f4100833d05b247c207ec00d21de47f405281d123fe028609891f9014250a48fd40a5809a46f406f919d21de00b405091fb009600348fe812301fa10a48fc849d014a096a07ed0ef01be467405091fb009a46f400691fd024647fc16f842523f1037e05091fb21de01348de800d23fa048c06f91ff03a210948fc80310c02044ca6a82a711364bac07e82848227037c8ff800d23fa43bc02691bd024602848fd81d1084a47e436791f10446481402593bd277e135c12f87c881bf02848fd800d23fa43bc02691bd02460acc7e380df02620bec8fc861311aa010422b92052aba0fcc8f88497098a140490394d50e1a18d416c82af0dc21d2a06fc0a123f643bc02691bd001a47f4091842923f200c411192050c22037c24b822f01fb111c09f82f681bf0aec877804d237a012c00691fd02461ce438794d5054e02960e988a0814343bc02691bd001a47f409181fd009f01ec027406b88de087a026d0ef001a47f40358129025a467402691f680d743bc05091fb00f600348fe806b23f204c4027c47305ed0136026804f0149013687780a123f601ec03591f9009a47fc00691fd09ae136c903863b048a48143ea886111c2037c088875f0e164dd4149811303020bca027c0a123f601348ff934523e218dc877804f00f600348fe806b23f204c412c886910da4bac98b87d504c2481424b82bb1125029600691fd21de02848fd804d23fe4d148f88637009e01ac8fc803102624534052844d2402183c07e941d09ae096443887cd07f503f605091fb009a47fc9a291f10c6e43bc027800d23fa01ac8fc8131059a037c1768259240e21a443692eb262e228c3ea82610e96481424b870b284d029605280a123f601348ff934523e218dc877804f00d647e4018800d23fa04c416680df05da0964903886910da4bac45185d10509029600691fd21de01ac8fc8131014247ec03d8031283a135c09384970936481415d83bd052e1afa050c00d23fa43bc03591f90262013421691fe80d701348ff90ef001a47f4050806a81474c5c15740a1809a10cc8ff406b83fa555c8fd404d80d6232c015804c80d7028405190ef001a47f40e8806b186217f422e9200814743bc00691fd03a218a4135402b805643ba026c89f0606028403590ef001a47f40e8804d23e2028c153806909ae4bd402791fa81470f84877800d23fa0464094812d233a47dc051817f0f610136877800d23fa074402683fa814301ac22390ef001a47f40e891f904ca00c4300936b25b60a12035d0ef001a47f40e8864f02b647e421c803104ca4dac09b8895118a48148ce92eb0fb2125c05091f1009a01aa050d0ef001a47f432780a123ee0834096946305ee03f497a40a180be0acc7e382e90f620aec09a941d25e602842dc83ad0506036427f816702d20292132c64f001a43bc8fe81d10872189c206920682b743bc00691fd03a209940ad919d02520bdc03d826a84cb43bc00691fd03a248142ff826504d710948fd4265a1de00348fe81d1009e18a461888cb06060fec015c02b2299049e093826084bf4c5c153422f84b6) (ReplayFast.packedGroup 6 0x44c863405b807600ac309860f0c22198c33280ab0132172c307861129ca185430985dd08ee065c0c9921f26260bdc4c883e51e0a01fc02d920f0252467a03fd27b025246ba02dc01f0456021408f80b3235900ee33180ab007600ac309860f0c22198ca72809900b649dc03f927281335394890911f00ff1bf4a46405b8cca183c309803b03fa016c2e5927a80b719940fe86630c22183c3098615005600eca7285cb241e4c6c37e822b1322347201dc6630156172c332803b0262077401586152422183c03f8087100e234c115861101724a3a01dc02b0c2a183c30885fb00b643c48959127007a021c40588630076448c24d80988077185402d90f10056183c89380871016218c01e803b028602be2e586650bf6049202dc03b0056080430a860f0cca17ec0eb80af00b643fc8769101028600f4043880b10c6172c092c54d092e0262057c8030056185430786630bf602bc0439535217902be09090f280b7199433186110c1e185401580af00b61b9c41693e7048e2a3487b811b8056183c3318a8d2272043e1158087100e234c05cc0090dfa26b2057c05b017244ec01e8125015d00ee01582010c2a183c30886630cca046c01d810f017244ac881913b015e4e84092c8030dce20b49f38247151a44fa08dd0d921a6434486e805b007a02bc40186e7105a4f9c1238a8d21bd043e08784a10056185430790f1224e0a84115811a821f128401d802b0402185433185fb00120f7c42d88650dce1ee408790ed00b620b49f38247151a43da08dc0090345026600483de802f128408d80168057185400686130c22199407f802b24aa0264aab91d1024a24d401c80172351049607f86150cca184c04c86630c22177498980ab243e0f94007801b027e069a090c5cb0155044e90f84f50e9a0804133825527bd03fe2e58112813300ac01bc099248500260908665088e183c33185df0bba049409a80370012120c9898019088a049c09b80ff025d04f68658131231904de3ac81990135049e2d984fd033217241b58574806f19942238135024200dc11386130c221a343488126826b183c30883be824b183c30883bf006e111c09081250d221a3433282270c261844093c12707ca264468541278cc6199424141258c1e198c3328125015504863078611077e183c33281130242487c092c5cb00fd048601b89910d221a34690407f80fe449c0eb912e8227198c05540a1864a03b201bc66302f6199411386130c1e18442ee85e129ca3a541f280a1013600dc3af810b862603fe08a8a8c806f198c0bd86650c22184c07f860f29ca028404d85b5046618540ff8a8d048e00dc05c810b03ba4444433913a82174a5c433924a817348540ee90f8806f05eca728037291a43d40ee9212806f05eca72824702f6172ca4680b9221a00dc85e40ff8cc6199411386130c2217740bd840507ca3a5207ec04500324c4a07cc48b0b660e1c1f285dd008a006498985090a0e1d5c97f40f59dfa1cbca4840df81be03d40f78203225d03d689381d1251503862d9946305ea073a06fd135253607f494840dda52a07f489c40d381a644bc88f823b2269034e069927b03a24a02069c25302624a6a064ce6b1d161a4c68140bd8172449c89781d7223d02e603f927b03fa49ca03fc13103ba4a2a022c5df07d2111200fc1db167e1a4418b4005800a025405c800703060114064801f0306001c1d581c90156036c0629363055a03b4144831b06fa05dc9ae87f90fda0ccc0548d67017a01fc99a40c983920b1406d80c503f211c42df81aa818f036c13781f8817b0c6c1d580c70eaa07c407c80bc818f0eac55a955100ff194c3a88289075619540a486d100fd02f61be831b05121db40f981f70baa0bbc2f482170bea02f40698aa4803f0014085801f000902e623c80aa803f4d8c0824005803e0012022c0ab0db257b40d6401f82f2066a002c14d0742087c00f81c901720114002858b26c6023419b87eb25760314963828d26ba063a022c27104ea08f40228336803f0254055821f0392031c19b87ed01b6214c0e381ad03f21e440ae801e818f023405cc121017202540fc81c9018e036c0e484710735031e003821305ba09bc1c684df08f20b2a05cc3a12a221d9c00381c902964d8c10f80c502ee09fc0af80ff0b4e2ecc104828f050e0b12052c58910d654541554069824a01a413840a38d7e02dc06c91b6814306640bd4099a212077491d407b83fa075c88240758686512a035c64501c101a609282a3061608f200fc6d1003d019e1bc8d32809f1654064404d8f320a62025c44502d901260fe81d1231100be8a0914304764512016c79902c900ae015921f09ae00ac016863d001a067c9899557001e011c0179093009244147708edd221a430c871803d0c1a012c86a8039093a0264157889b11324bac3f086810fca0f7ca3a80b900e601d4a4280f508960a5414f87af072a1fca025c0490c7a4c4c0079093220a183401e93e521f6555c871910d0036067c025804f2226013488882bb01ba56ec35f404fa1f6430c3398705221e099c12b80db1aea11d41138d648097012431e9313001e424c88286112222126c025404d89360b6431a870d0eca239497588df0e3251fc1ef404ba21a264485a82311a11012631e9313001e424caab8131247e473c8c0812322b206cc4028048805f)))) (q (q (ReplayFast.packedGroup 6 0x1e400c805d03d2012c2db82e30a9602b48ee404ba6161e2c084869f009501e603c89050aca1e2a035c791090200ac021807d03360574035832501962622035c02b000e04142db8537110a55a43a9874f277604cc8c2806a80871204003847908fe0654021831d06420644125808705924d641e4818901b6158c2ac85b7022e0444171854b29220bac046c2010e11021e0218321063a11e4240819505ee062402b4043810e15840214087890211e40ca82f7056e019c0c4819100ad01f6240800708f211fc9f2807d2b5606f410583390ada1c1c32f8087008623f202bc0570741021e01587590e9a045c3a78e5f00d502160c28175033a09b413e827480670134296803280fb01f423f93e50902001c04289b503721c1c90f8409261a23f2042c07d0902001c0428087055a23f2043c47f01ca1012042c07d08fe4f94240832b010a021c2028311261a1d3c32287b70b321022043c02b0c7a1f743848207020a08e400e4085890203c203ec47f090211e40ca831d03120c8417b83a100fa064402b407dab9a221c1e440578392031404680b10535014e0c4805302fe0012029c007098d00d611b8033846a1e6411e402b805600d40198319035900ce019802b006a014c19081ac806700ac01a8323031a01f2015c05708fe151423c8035213600ac03f81ac8057027401a805708fe15141d0931d010a11e404a80870066426c382921f005604ac1d780c6813b00d423f847921364c7402b8545029a027405d9264810f00d423f84792136015c2a2803307421dcc3838543080a092203fc339049100ae23f8773243e1e3482580bd0eea00aa029c14d00ae014c1d080c509f200d404e82e303360dfc10f80950e8601fc05483d7058901f601a805320c606b201ac035031a0e8401a819100ae014c3b982f10d7e152404e821f00fa09d4148828b047a03a405a91e70ab646da03ec28f018a09fc1a0808c806b0e843b98057006a065403e40358392015c0298005033603b401a407d85e2152404e80a2806b0a8c13a829105163fcc11e403380a600cc02b808705c60e8404e80350322087c0e081c90f9601f405b403580ae014c019808705c6152404e8111029a4774195832f037246fc14983a123a20884375914b044a0bdc16280350362201c417807f05010276060821e810f06340ca83a100ae014c08281e3032a04140e480c5010e0cb2019c033032a02160c6800480670e843b980570a9200cc0028511043e0bc406080a28067027404283a100ae014c0c883830c660f5c13a8291051609c40ce8185058a121c019409d813a001428880d8813b02140ab819106dd02663828248810b0ed4002818d0742015c0298479058a0bdc03fc767018a05dc13f83dd051d016e91d89132485015e1d0805300ae01fc04281c912be026402d82b1018a036c15c81f880b70da44c5805b0d121a7c3568763058a161c04e87770e361d640d48808813b23d495d832d0189016e4c5837f00b5026603f8094810b16dc029828f018a0214aef833b08c9021603f805700a6031410f809502ae001414d8177010a07e40f180db26ba021e3fc87ed198e02a444581ac810b16dc042935d2bbe036a042c14b0ece16dc3ff95df01ee036a03fc05700fb06940d640578ee6015c0c8819508fe092a02bd36300ad016e048824080af015c10f818d0392023404a828f10b20a6a02bc77305e21afc066811926c60cac23f837280a748cc0c4817f030606fc0e48005043e0e841ba814d00a60a44151885f0515014e13f829b01d60a3a028d3250585013602682a2807b4a7c94a81d7250900c691f924703ae4942004c6630156172c332800927ca184c30786110cc600aca7280bd0eea3acc332861300124f9430886630bba178437e86ef00764b54546810b03be11dc3af83e50255002633185dd00120432015c031005500ee924924103ae494a018c0312242075c895403183fa04c493b402ba4fe4a3c0ee9132802f172c9504009810a01fc02d803b0056080430a860f0c221994aab8009007a005c1268050802f00ec33295570bba4c4c90f860f010a016c10086150c22198c2fd9101245a471c91891f50062005c8d2814300a60a4c0da880b10c602ba029c6130c22224c1f280aa80a31994308860f0c2a0804015803b00b601fc042921f2aae002401e84d7010e014495091ed24361d3404e86ed045245b2028c05b0bf61994308860f0c2a00ec04295570012487c26b8201005601fc01e8087006201441ef885b10ca1b9c3dc80530c6a02743a69219285a45aa028c6650c22183c30a8201005600ec02d807f010a555c004803d092e128402891e32336050c84b405180b6128424b86650c22183c30a803b010a555c004921f09ae0804015807f0bba4c4c01e80870062014403e92192342050ca358f0480a3200c373805100ae01cc04c407d8062135c2fd942d036a1c7403e8099813a1d348b5407d8c6a01f2043d0eb227644bc3a6809d0c6a1c3403e403d8bf604c487a910121d644ec01e824d09360f7c42d805100e642f2042c05b0056198c05586fd0012047203fc05b0056185430886630cca01fc098808501fe4644087917c810b183c090813c80ff016c01d802b0402185430786110cc619942ee85fb218242fc86590cd007a021c401880b0dce218c9898009008e0f7c9f3849b0236) (q (ReplayFast.packedGroup 6 0x19c01b8051005e4c94019805327ca4c4c1338047007e047c11380af24fa49e49139163169e0204038403f806a019c01b802f00ba008c992801500fa00cc2029313007e4f94133800100a235cca98902a807f025403d82bf02a900be000803500fa008c017803327ca00fa017c00100ce014402c8035002a01f4026805d004600bc024824700aa02b402d806500fe462c944929d22d2485c23380730452025c041827a80ff080c04c921080b742e48798359225901560248267048e008c000805d009a01f400a803500b200bc03380510096085400e805b00aa07bc8788359216d015601d91252176432402a862f08ce03ca02dc12d03fa04a409181d124d246c43d891de803b016c0fe801c80b7441c0f7910a8093008c000805d009a01f400a803500ae0164017806700a2012c01f807f011a085404f812b00b615ac4c280930092430a04fc09f03a207bc89482512189027e01d825100924322046c0ad011a027c101918b04a24a72049ce7d0126304a04fd0c704a244c2046d28d04a2461a03fc02300020174026807d006a012c0338051002a015c02c802f007e0f4401b8d6b1a922d3c5e98367189a0834183807f011a35ec07381ed24224a2404cc35922c902364c28485091602246b9407f823e08540588d731af607ec04c403f840e328a017d3e5080a4c4c13382070032003c1f883ef27f6177c022805b124631344c981530dbd005601a800100ba01042f385dd00fa0134011801527ca192402b805900fe00cc1f683f10022003c222808b01361dac261877a802b000403e80b3048e019c028805d0082179c2ee804d0046015c025803700b240ac08f8215011a00cc323807f002a00bc750809527c2027c06a88a5013500be019800f262a025401f8207005d005602e80011cd6005473a408d87da023c1f893250022003c103823f088a022c05a808d091605bc261876b0dbd02d613c8d0f1c5e09bc01c40b384ce00046c4407d8002008c02f863d0c7618fc01a806700a2099c03e902b1b1101f6a98821500fa3a82058c11f042a35cc03e8d7a80bf0004011802c802b005474c405b80d2016c80a90132216493c0fe805f2489016e03483d100b63b8c8848edf03de441c02fd3131226017c035943727c1016e03481d10406403c808805b248601aca1b82e0815f047c1139227049e49f2056d24f2212080c921405380a648f49278131221502ae03580aa800f01ac016800713a902562458094815701a40b140a7867e362a052c0df066a1bec378803ba52607f489b403180761bbc018402f847e0db46368c4d186a00bc1378d52805703e401540a3824e00aa050c0e100550276085802a802f005c0154099a65600aa014c02900550256a6e802a81231e5c015408d870e00aa043c3050055021608a802a80ff0c4c015407d8d6600aa03dc3e5005501e695f802a80d716cc01540698b1a00aa033c1970055018e2da802a80bb11dc01540598b9200aa02bc5c50055014e029923b04a64422029c1d104764412020c04100b10146015847705ed013e31c802c809b0664015404b831600aa021c26304d24b542f84037832600aa01ac5cb005500ce21c8248805b19c40048668804b00dc012807b247100ae00080aa804b00dc03d8131220d00760e89244802b1b341dc8c0e800f19c40048672800b00243384001803a1204003801511fa07e400080db000a072404a8177031a05fc0a68389018900162408005003a00540fc847904220254162817704de0b3a00ec01d000a120423c8025058a10f40bb40258322072405282c4803b120400a81f8800b12041d040018db20ebc240802b002a001c23c847f07fa099c10e93e500021af438386170c324c3498582490ac6156426981410a9500061fe83470db2099c1d795f9090200ac0bc801508fe00140f0801d0002013c0cd4001890211fc00a83fd0db2099c002801d03c20d1c1aa83af2bf200ac0c680bf012a000409d8537014e215c0764001890211e400a847f07fa1b641338005003a063404a81e100560ebcafc80bf27ca077c012835b068e0d540bc814712be03b408080510582000403f4025805605e4016818d028a04e404a8025014100b60cd80d1065500761fe83470db2099c0468d1e800b1b6400283a72b9a0f2410d8708800b1b640158179000a066c068816b03aa0ca40e6810703cd001636c83af031a0014384930d0f1a18fc3c44015890206b4240847f003a05743818bb7002a06540c680f1008600aa00ac47f08f20074381823f264a057424080330706090400a809100b9005600e870300660e0c1208219042e0d540bf88ef00ae11e417b823f037611fc9928109176e057439087050902001c7ce8085127617c432186410416026400a81710206152a00ac1730742038c01a804d002a00b2019c05708f20bdc00e8703047e06bc5db84810392066c02983a100d2272c01981790902014c02b801d0e0a012a02bc47905ee11fc00e8703047e4c945db815d09020de403381890322090410c805713520176a5a854b0131012e544872880871b4408285b70a6e122c3b180fa803b010c240800711fa010c03e8479090200ac03580d102fe16542c2815d003a1fdc0ff869f1575007601580c3070600740a6847f0656012c10587070212018c4a5404bab6200ac1c1801d05ee05742ca80cf029e) (ReplayFast.packedGroup 5 0x94c887401f8016000400992d5002a006c002805d0046003495388db008e0174000802327ca099c0258360801b17742fd86f724ba495c316878711b6186c30b923d001a496c0cf870d003e1b0c32e84d701ce1014922401f9cb6089c73c401b8dde1bf437c9258802b177402f40058002004c96a800b00ba008c00a800511b600d400f4005802a008c0008005008d00560118001000a004c96a85dd00161d349898505006e006c007806701ae014401c86f70dfe0bf412e40138bbe17740008063002602749858343002a0e742e140158002004c04e82d100c64c2c1a7834312fe009c01180050016017435d80350029009e2ef85dd00ba0004011888726264dfc051401fa6920056052812a802701640118001151a005402e8019269a02741d7876d00264f94a5a826306b650da00ac023298e004e01a8013000200ca009c0630eda017401183ef0022003c9a6808b298e004c02c85748027008c02e83ef002617840008495002a13cc04e4015804601749a488db001604ac37e80de801701740008023002a00bc01f800b07a24c9411f803500ae019c01b805900a2009c9a483ed07de24242ee92d50022003c989876d269a022c06f8575003e24cc242811f0111009e02c80570016005402e80010046009c30e84b107e20044007934d0116130cb02936f0eda0d4c1ae80430dc9009e01f83bf009600d402e802300164c9411f80150d8201340008e6b05ce00ac03c80911226123406f80c900c2026c21e854f004e196c0534027800200fc1df804d006a008c00a800b05ce017401580791226026c06f8091091e12348c29325047e177454683eb013a23643af802703d60116103839680570004011804d06d6016402b80350016005402e808f09664b5454683af013a00ac2ba824306b6098c1c981e1014226ba015c0150002008c02e800b011e2a3496a809d0bba0b9c01f83bf00ce012c01a9325047e03f4015804500ee037c4d783e7072d002e01a80150002002c019c023009e00ca005c03f005e0054360805d0002008c1fb94b50396531c035801900ce012c01b8059269a014400586e5057a2a3402780d300aa01242ea8109286e1e3a02ac06d01dd002e000801500ce014402e8023006e012ca5a93e507ee00fc01786c1009a01d400592cf0092013c06940499cd6007c0648061087a16bc23488830fda33c411689330152025201fc01500ba00040118041283e4c241d78085007e51b435d892f073a1b2c1a3803524c600ca01fc02300ba000400a8041283e4c241d7802102a2531430c803f008f00d4019403fa7ca4e02017c001010d005600a807d00ba00047358023006a))) (q (ReplayFast.packedGroup 4 0x19c0258057006a0014034800b00ba008c338815900120054013932502c25344008800f269a022c2ba84c3091609e437e912f2432005c8d9890723c5003600180010046013c0058023001a1bf437b80dc801b008c001805d00020082001c0350016008c001804700261bf437f86f701be003401d929c80270074056400d8c320052001c03700ce015c01a800500d20174000802327ca0034a5a81cb298e122c00c800f00524d340aa8575097203d400185d50089003602b8035000a01a4005805d0002008c00d800d000601049898405003202ac245867d0ed615d2006c01f00360032002c0230026000402780130046017400080050043010401640058046017400283ed0016008401a80310dfa1bdc01e40278dfa02f2010c0130046000431e802c802700d4009401f8042006c92b40138046017400283ed003e004c011805d000a0fb400580230dfa034a010c01b0dee4a9a009c02300ba00141f68013003f008c01a80528027001400a805d0026008c1f6800b006a1bdc89b929d02624a0a009c02300ba00141f6800b00261a24013801580ba0004a62802100dd004e0118013006a034a009c6f90015003637f86f324bd0016005800100264b5400a801b000a01740118027001a007c95388db0c3612b402340278dfe1bcc92f88db2482) (q (ReplayFast.packedGroup 1 0x1440258035000a01740118009004a0584a68803904f2001e24580068013000c000803500160174011800d0012008437e86f7253d002600680030002) (ReplayFast.packedGroup 0 0x8c0008005006a000c0048007243d0026001800100ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41085 : (runProg 6 (evenMask 217) (s41085,get4 s41085 0) p41085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h60 h64 h72 h80 h88 h103 h104 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z6444,(R u1 Z3 1)⟩,⟨Z1024,Z4506,(R Z7507 u88 88),Z1024⟩,⟨Z1791,Z5281,Z1791,Z1791⟩,⟨(R u49 Z2525 49),(R (R Z5699 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,Z3680,Z6640,Z267⟩,⟨(R (R Z1227 u8 8) u20 20),Z4916,Z7754,(R (R Z1227 u8 8) u20 20)⟩,⟨(R u104 (R u72 Z2076 72) 104),(R Z5380 u20 20),(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨(R u113 Z2719 113),(R Z5826 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z551,Z3884,(R Z6813 u68 68),Z551⟩,⟨Z1410,Z5037,Z1410,Z1410⟩,⟨Z2232,(R Z5483 u103 103),Z2232,Z2232⟩,⟨Z2867,(R Z6018 u68 68),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z806 80),Z4318,(R (R Z7108 u71 71) u88 88),(R u80 Z806 80)⟩,⟨(R u93 Z1533 93),Z5164,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z5577,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3208 u128 128),Z6200,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3533,(R Z6484 u88 88),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z4580 u60 60) u124 124),(R Z7573 u88 88),Z1095⟩,⟨Z1834,Z5308,Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3732,Z6680,(R u65 Z440 65)⟩,⟨Z1327,Z4955,Z7824,Z1327⟩,⟨Z2156,(R Z5411 u20 20),Z2156,Z2156⟩,⟨Z2768,(R (R Z5857 u60 60) u124 124),Z2768,Z2768⟩⟩,⟨⟨Z573,(R Z4092 u103 103),(R Z6845 u68 68),Z573⟩,⟨Z1450,Z5062,Z1450,Z1450⟩,⟨Z2255,(R (R Z5506 u60 60) u124 124),Z2255,Z2255⟩,⟨(R Z2967 u60 60),(R Z6060 u70 70),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4367,Z7210,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2384 45),Z5602,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3278 64),Z6251,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,Z6528,(R u65 Z70 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z7648 u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z1905 109),(R Z5330 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),(R (R Z5751 u60 60) u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z491,Z3774,(R (R Z6735 u68 68) u71 71),Z491⟩,⟨Z1354,Z4978,Z1354,Z1354⟩,⟨Z2178,(R (R Z5428 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2787,(R Z5907 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z604 80),(R (R Z4179 u60 60) u124 124),(R (R Z6891 u70 70) u71 71),(R u80 Z604 80)⟩,⟨(R u29 Z1483 29),Z5102,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2281,Z5531,Z2281,Z2281⟩,⟨Z3011,(R Z6102 u71 71),Z3011,Z3011⟩⟩,⟨⟨Z924,Z4395,(R Z7320 u88 88),Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5217,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5634,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3339,Z6286,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,Z6576,(R u65 Z130 65)⟩,⟨Z1192,(R (R Z4700 u60 60) u124 124),(R Z7680 u88 88),Z1192⟩,⟨(R Z1975 u70 70),(R Z5353 u20 20),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2664,(R (R Z5799 u60 60) u124 124),Z2664,Z2664⟩⟩,⟨⟨Z512,Z3847,(R Z6766 u68 68),Z512⟩,⟨Z1384,Z5005,Z1384,Z1384⟩,⟨Z2204,Z5460,Z2204,Z2204⟩,⟨Z2835,(R (R Z5983 u68 68) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R Z694 u16 16),(R Z4260 u20 20),(R Z6987 u70 70),(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),Z5133,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z5552,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3050 u124 124),(R Z6154 u71 71),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z968,Z4432,Z7377,Z968⟩,⟨Z1749,Z5247,Z1749,Z1749⟩,⟨(R u113 Z2508 113),(R (R Z5660 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3413,(R Z6404 u88 88),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R Z6456 u88 88),(R u1 Z9 1)⟩,⟨(R Z1039 u68 68),Z4531,Z7515,(R Z1039 u68 68)⟩,⟨(R Z1814 u103 103),(R Z5287 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z5706 u60 60) u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z314,Z3707,Z6648,Z314⟩,⟨(R u93 Z1281 93),Z4927,Z7776,(R u93 Z1281 93)⟩,⟨(R u45 Z2090 45),(R (R Z5392 u20 20) u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2734,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2734,Z2734⟩⟩,⟨⟨Z557,(R Z4057 u20 20),(R (R Z6822 u68 68) u88 88),Z557⟩,⟨Z1414,Z5042,Z1414,Z1414⟩,⟨Z2237,(R (R Z5491 u60 60) u124 124),Z2237,Z2237⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6030 u70 70) u71 71),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4332,(R Z7139 u71 71),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1553,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2338 45),(R (R Z5581 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3237,Z6210,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z35,Z3543,Z6496,Z35⟩,⟨Z1107,Z4607,Z7598,Z1107⟩,⟨Z1847,(R Z5314 u20 20),Z1847,Z1847⟩,⟨(R u49 Z2578 49),(R (R Z5735 u60 60) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z459,Z3738,Z6684,Z459⟩,⟨Z1333,Z4960,Z7835,Z1333⟩,⟨Z2161,(R (R (R Z5415 u20 20) u60 60) u124 124),Z2161,Z2161⟩,⟨Z2774,Z5862,Z2774,Z2774⟩⟩,⟨⟨Z580,(R (R Z4111 u60 60) u124 124),(R Z6852 u68 68),Z580⟩,⟨Z1460,(R (R Z5070 u60 60) u124 124),Z1460,Z1460⟩,⟨Z2264,Z5511,Z2264,Z2264⟩,⟨Z2982,(R Z6068 u70 70),Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4374,(R Z7231 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z5200 u20 20) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2394 45),Z5606,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3317,Z6258,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,Z6544,(R u1 Z89 1)⟩,⟨Z1149,(R (R Z4662 u60 60) u124 124),(R Z7656 u88 88),Z1149⟩,⟨Z1931,(R Z5334 u20 20),Z1931,Z1931⟩,⟨(R u113 Z2616 113),(R (R Z5776 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z500,Z3797,(R (R Z6742 u68 68) u71 71),Z500⟩,⟨Z1358,Z4986,Z1358,Z1358⟩,⟨Z2182,(R Z5435 u103 103),Z2182,Z2182⟩,⟨Z2797,(R (R Z5956 u68 68) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z618,Z4194,(R (R Z6920 u70 70) u88 88),Z618⟩,⟨(R u93 Z1487 93),(R Z5107 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2291 u124 124),Z5538,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3020 u60 60),(R Z6120 u71 71),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z929,Z4406,Z7328,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5224,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R (R Z5640 u60 60) u124 124),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3355,(R Z6356 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3644,Z6584,(R Z163 u8 8)⟩,⟨(R (R Z1198 u71 71) u88 88),Z4716,Z7699,(R (R Z1198 u71 71) u88 88)⟩,⟨(R Z1998 u40 40),(R Z5363 u20 20),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2675 u124 124),Z5810,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z519,Z3855,(R Z6772 u68 68),Z519⟩,⟨Z1394,(R (R Z5009 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2211,Z5466,Z2211,Z2211⟩,⟨(R Z2839 u103 103),(R Z5990 u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4276 u20 20),(R Z7016 u70 70),(R u80 Z710 80)⟩,⟨(R u29 Z1504 29),Z5143,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),(R Z5561 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6164 u71 71),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z972,(R (R Z4459 u60 60) u124 124),Z7381,Z972⟩,⟨Z1755,Z5253,Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z5675,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,Z6414,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z6468 u88 88),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R (R Z4542 u60 60) u124 124),Z7532,(R u29 Z1044 29)⟩,⟨Z1820,Z5298,Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z5718,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z319,Z3716,Z6660,Z319⟩,⟨Z1304,Z4936,Z7782,Z1304⟩,⟨(R u109 Z2121 109),(R (R (R Z5400 u20 20) u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2750,(R (R Z5840 u60 60) u124 124),Z2750,Z2750⟩⟩,⟨⟨Z561,Z4062,(R (R Z6826 u68 68) u88 88),Z561⟩,⟨(R Z1434 u20 20),Z5049,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2241,(R (R Z5496 u60 60) u124 124),Z2241,Z2241⟩,⟨(R u113 Z2927 113),(R Z6038 u70 70),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4338 u103 103),(R Z7155 u71 71),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1557 29),Z5177,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),Z5589,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3261 u128 128),Z6218,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,Z6510,(R u1 Z39 1)⟩,⟨Z1114,(R (R Z4612 u60 60) u124 124),Z7624,Z1114⟩,⟨(R u104 Z1855 104),(R Z5321 u20 20),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2588 49),(R (R Z5740 u60 60) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z471,Z3759,Z6696,Z471⟩,⟨Z1344,Z4967,Z1344,Z1344⟩,⟨Z2170,Z5419,Z2170,Z2170⟩,⟨Z2778,Z5868,Z2778,Z2778⟩⟩,⟨⟨(R Z588 u16 16),Z4130,(R Z6865 u68 68),(R Z588 u16 16)⟩,⟨(R Z1465 u124 124),(R (R Z5080 u20 20) u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2268 u60 60),Z5521,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2992,(R Z6080 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R Z904 u20 20),Z4380,Z7259,(R Z904 u20 20)⟩,⟨(R u93 Z1595 93),(R (R (R Z5205 u20 20) u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2398 45),Z5620,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3321,Z6268,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,Z6552,(R u1 Z99 1)⟩,⟨Z1158,Z4671,(R Z7668 u88 88),Z1158⟩,⟨(R Z1946 u40 40),(R Z5338 u20 20),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2649 u60 60),(R (R Z5786 u60 60) u124 124),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z504,Z3811,(R Z6750 u68 68),Z504⟩,⟨Z1363,Z4991,Z1363,Z1363⟩,⟨Z2186,(R (R Z5440 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2815,(R Z5964 u68 68),Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4224 u103 103),(R Z6950 u70 70),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2300 45),(R Z5543 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3038,(R Z6130 u71 71),Z3038,Z3038⟩⟩,⟨⟨Z933,(R (R Z4411 u60 60) u124 124),(R Z7336 u88 88),Z933⟩,⟨Z1712,Z5230,Z1712,Z1712⟩,⟨(R u49 Z2492 49),Z5645,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3373,Z6368,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3651,Z6592,(R (R Z167 u8 8) u20 20)⟩,⟨Z1205,(R (R Z4726 u60 60) u124 124),Z7735,Z1205⟩,⟨(R u104 Z2068 104),(R Z5371 u20 20),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z2679 u124 124),(R Z5817 u103 103),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z531,Z3866,(R Z6797 u68 68),Z531⟩,⟨Z1401,(R (R Z5018 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2217,(R Z5473 u103 103),Z2217,Z2217⟩,⟨Z2844,(R Z6002 u68 68),Z2844,Z2844⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4302 u20 20) u60 60) u124 124),(R Z7055 u71 71),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),Z5147,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z5567,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6182,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z982,Z4471,(R Z7489 u88 88),Z982⟩,⟨Z1761,Z5262,Z1761,Z1761⟩,⟨(R u113 Z2516 113),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3455,Z6428,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R Z6476 u88 88),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z4552,Z7547,(R u93 Z1077 93)⟩,⟨Z1827,(R (R Z5304 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2554 113),Z5723,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3725,Z6668,(R u1 Z408 1)⟩,⟨Z1321,(R Z4948 u20 20),Z7789,Z1321⟩,⟨Z2138,(R Z5406 u20 20),Z2138,Z2138⟩,⟨Z2758,Z5849,Z2758,Z2758⟩⟩,⟨⟨Z565,Z4079,(R Z6839 u68 68),Z565⟩,⟨Z1441,Z5056,Z1441,Z1441⟩,⟨Z2247,Z5501,Z2247,Z2247⟩,⟨Z2942,(R Z6052 u70 70),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4358 u60 60) u124 124),Z7181,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5184 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),(R (R Z5595 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3268 64),Z6238,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,Z6516,(R u1 Z43 1)⟩,⟨Z1139,(R Z4627 u103 103),(R Z7643 u88 88),Z1139⟩,⟨(R Z1868 u68 68),(R Z5325 u20 20),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2602 113),(R (R Z5747 u60 60) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z481,Z3764,(R (R Z6724 u68 68) u70 70),Z481⟩,⟨Z1348,Z4972,Z1348,Z1348⟩,⟨Z2174,(R Z5423 u103 103),Z2174,Z2174⟩,⟨Z2783,(R (R Z5872 u60 60) u124 124),Z2783,Z2783⟩⟩,⟨⟨(R u80 Z597 80),Z4152,(R Z6874 u68 68),(R u80 Z597 80)⟩,⟨(R u29 Z1472 29),Z5096,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2273,Z5526,Z2273,Z2273⟩,⟨(R Z2996 u124 124),(R Z6090 u70 70),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z920,Z4384,Z7279,Z920⟩,⟨(R Z1627 u16 16),Z5212,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2421 109),(R Z5625 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3328,Z6276,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,Z6560,(R u1 Z103 1)⟩,⟨Z1169,Z4686,(R Z7674 u88 88),Z1169⟩,⟨Z1956,(R Z5347 u20 20),Z1956,Z1956⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R (R Z5793 u60 60) u103 103) u124 124),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z508,Z3823,(R Z6755 u68 68),Z508⟩,⟨Z1380,Z4997,Z1380,Z1380⟩,⟨Z2191,(R (R Z5451 u60 60) u124 124),Z2191,Z2191⟩,⟨Z2822,(R Z5978 u68 68),Z2822,Z2822⟩⟩,⟨⟨Z688,(R (R Z4244 u60 60) u124 124),(R (R Z6972 u70 70) u88 88),Z688⟩,⟨(R u93 Z1495 93),Z5122,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z5547,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3046 u124 124),(R Z6142 u71 71),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4417,(R Z7340 u88 88),(R Z959 u20 20)⟩,⟨Z1734,(R Z5239 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2503 49),(R (R Z5651 u60 60) u124 124),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3385,Z6386,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3674,Z6632,(R (R Z244 u70 70) u71 71)⟩,⟨(R Z1223 u20 20),Z4732,Z7748,(R Z1223 u20 20)⟩,⟨(R u104 (R u72 Z2072 72) 104),(R Z5376 u20 20),(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨(R u49 Z2687 49),(R Z5822 u103 103),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z541,Z3879,(R Z6803 u68 68),Z541⟩,⟨Z1406,(R (R Z5026 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2224,(R (R Z5478 u60 60) u124 124),Z2224,Z2224⟩,⟨(R u64 Z2851 64),(R Z6010 u68 68),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z750,Z4313,(R Z7064 u71 71),Z750⟩,⟨(R u93 Z1528 93),Z5160,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z5572,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3202,Z6192,Z3202,Z3202⟩⟩,⟨⟨Z986,Z4497,(R Z7502 u88 88),Z986⟩,⟨Z1770,Z5271,Z1770,Z1770⟩,⟨(R u113 Z2521 113),Z5694,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,Z6436,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z6450 u88 88),(R u1 Z5 1)⟩,⟨Z1030,Z4510,(R Z7508 u88 88),Z1030⟩,⟨Z1811,(R (R Z5282 u60 60) u124 124),Z1811,Z1811⟩,⟨(R u49 Z2526 49),Z5701,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3682,Z6642,(R Z268 u8 8)⟩,⟨Z1254,(R (R Z4918 u60 60) u124 124),Z7755,Z1254⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z5381 u20 20),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u113 Z2720 113),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z554,Z3885,(R Z6815 u68 68),Z554⟩,⟨Z1411,(R (R Z5039 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2234,(R Z5484 u103 103),Z2234,Z2234⟩,⟨(R u104 Z2869 104),(R Z6020 u68 68),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4319,(R (R Z7111 u71 71) u88 88),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u93 Z1534 93),(R Z5166 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),(R (R Z5578 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,Z6206,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,(R Z6486 u88 88),(R u65 Z31 65)⟩,⟨Z1096,Z4584,Z7581,Z1096⟩,⟨Z1838,(R (R Z5310 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2575,(R Z5731 u103 103),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z446 65),Z3733,Z6681,(R u65 Z446 65)⟩,⟨Z1328,Z4956,Z7825,Z1328⟩,⟨Z2157,(R (R (R Z5412 u20 20) u60 60) u124 124),Z2157,Z2157⟩,⟨Z2769,Z5858,Z2769,Z2769⟩⟩,⟨⟨Z574,Z4094,(R Z6849 u68 68),Z574⟩,⟨Z1451,(R Z5065 u103 103),Z1451,Z1451⟩,⟨Z2257,(R (R Z5507 u60 60) u124 124),Z2257,Z2257⟩,⟨(R Z2970 u60 60),(R Z6062 u70 70),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4368,Z7216,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2385 45),Z5603,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3279 64),Z6252,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3585,Z6534,(R u65 Z71 65)⟩,⟨(R Z1146 u70 70),(R Z4642 u103 103),(R Z7653 u88 88),(R Z1146 u70 70)⟩,⟨(R u109 Z1906 109),(R Z5331 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),(R (R Z5758 u60 60) u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z492,Z3793,(R (R (R Z6736 u68 68) u71 71) u88 88),Z492⟩,⟨Z1355,Z4982,Z1355,Z1355⟩,⟨Z2179,Z5431,Z2179,Z2179⟩,⟨Z2790,Z5926,Z2790,Z2790⟩⟩,⟨⟨Z607,(R (R Z4180 u60 60) u124 124),(R (R Z6894 u70 70) u71 71),Z607⟩,⟨(R u93 Z1484 93),Z5103,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2283,Z5532,Z2283,Z2283⟩,⟨Z3012,(R Z6106 u71 71),Z3012,Z3012⟩⟩,⟨⟨Z925,Z4401,Z7323,Z925⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5218,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2468 80),(R (R Z5635 u60 60) u124 124),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3351,Z6288,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3639,Z6578,(R (R Z139 u68 68) u71 71)⟩,⟨(R (R Z1195 u71 71) u88 88),(R (R Z4710 u60 60) u124 124),Z7688,(R (R Z1195 u71 71) u88 88)⟩,⟨Z1990,(R Z5357 u20 20),Z1990,Z1990⟩,⟨Z2667,(R (R Z5804 u60 60) u124 124),Z2667,Z2667⟩⟩,⟨⟨Z513,Z3850,(R (R Z6767 u68 68) u88 88),Z513⟩,⟨Z1385,Z5006,Z1385,Z1385⟩,⟨Z2205,(R (R Z5461 u60 60) u124 124),Z2205,Z2205⟩,⟨(R Z2836 u103 103),(R (R Z5984 u68 68) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4265 u20 20),(R Z6994 u70 70),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z5555,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,(R Z6156 u71 71),Z3051,Z3051⟩⟩,⟨⟨Z969,Z4436,Z7378,Z969⟩,⟨Z1752,Z5248,Z1752,Z1752⟩,⟨(R u113 Z2509 113),Z5661,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3417,Z6408,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R Z6458 u88 88),(R u1 Z11 1)⟩,⟨(R (R Z1040 u68 68) u88 88),Z4534,Z7517,(R (R Z1040 u68 68) u88 88)⟩,⟨Z1815,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z5707,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z315,Z3708,Z6654,Z315⟩,⟨(R u93 Z1287 93),(R Z4929 u103 103),Z7777,(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),(R (R Z5393 u20 20) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2742,(R Z5833 u103 103),Z2742,Z2742⟩⟩,⟨⟨Z558,(R Z4058 u20 20),(R (R Z6823 u68 68) u88 88),Z558⟩,⟨Z1416,Z5043,Z1416,Z1416⟩,⟨Z2238,Z5492,Z2238,Z2238⟩,⟨Z2893,(R (R Z6032 u70 70) u71 71),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4333,(R Z7152 u71 71),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1554 29),Z5173,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),Z5582,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3258 u128 128),Z6212,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,Z6498,(R u1 Z36 1)⟩,⟨Z1108,Z4608,Z7599,Z1108⟩,⟨(R u104 Z1849 104),(R Z5317 u20 20),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2579 49),Z5736,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z460,Z3741,Z6690,Z460⟩,⟨Z1335,Z4962,Z7844,Z1335⟩,⟨Z2164,(R (R (R Z5416 u20 20) u60 60) u124 124),Z2164,Z2164⟩,⟨Z2775,(R (R Z5863 u60 60) u124 124),Z2775,Z2775⟩⟩,⟨⟨Z581,(R (R Z4112 u60 60) u124 124),(R Z6853 u68 68),Z581⟩,⟨(R Z1462 u124 124),(R Z5073 u20 20),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2265 u60 60),Z5512,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z2989,(R Z6074 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4377,Z7241,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5201 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2395 45),Z5607,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3318,Z6260,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,Z6546,(R u1 Z90 1)⟩,⟨Z1151,(R (R Z4663 u60 60) u124 124),(R Z7657 u88 88),Z1151⟩,⟨Z1941,(R Z5335 u20 20),Z1941,Z1941⟩,⟨(R u113 Z2617 113),(R (R Z5780 u60 60) u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z501,Z3799,(R (R Z6743 u68 68) u71 71),Z501⟩,⟨Z1359,Z4987,Z1359,Z1359⟩,⟨Z2183,Z5436,Z2183,Z2183⟩,⟨Z2805,(R (R Z5958 u68 68) u71 71),Z2805,Z2805⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4196,(R Z6925 u70 70),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),Z5109,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2293 u124 124),(R (R Z5539 u60 60) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3023 u60 60),(R (R Z6122 u71 71) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z930,Z4407,Z7330,Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5225,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5642,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3357,Z6358,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3645,Z6586,(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1199 u71 71) u88 88),(R (R Z4722 u60 60) u124 124),Z7715,(R (R Z1199 u71 71) u88 88)⟩,⟨(R Z1999 u40 40),(R Z5368 u20 20),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2676 u124 124),(R (R Z5811 u60 60) u124 124),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z522,Z3856,(R Z6774 u68 68),Z522⟩,⟨Z1395,Z5010,Z1395,Z1395⟩,⟨Z2212,Z5467,Z2212,Z2212⟩,⟨Z2840,(R Z5992 u68 68),Z2840,Z2840⟩⟩,⟨⟨(R Z722 u70 70),(R Z4278 u20 20),(R Z7017 u70 70),(R Z722 u70 70)⟩,⟨(R u29 Z1505 29),Z5144,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),(R Z5562 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6170,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z979,(R (R Z4460 u60 60) u124 124),Z7384,Z979⟩,⟨Z1758,(R (R Z5255 u60 60) u124 124),Z1758,Z1758⟩,⟨(R u113 Z2513 113),(R (R Z5677 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3451,Z6416,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z6470 u88 88),(R u65 Z21 65)⟩,⟨Z1065,(R (R Z4543 u60 60) u124 124),Z7534,Z1065⟩,⟨Z1821,Z5299,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z5719,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z320,Z3718,Z6662,Z320⟩,⟨Z1307,(R Z4940 u20 20),Z7783,Z1307⟩,⟨(R u109 Z2122 109),(R Z5401 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2754,(R (R Z5844 u60 60) u124 124),Z2754,Z2754⟩⟩,⟨⟨Z562,Z4064,(R (R Z6827 u68 68) u88 88),Z562⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5051 u60 60) u124 124),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2242,Z5497,Z2242,Z2242⟩,⟨(R u113 Z2928 113),(R Z6040 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4340 u103 103),(R Z7165 u71 71),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1564 29),Z5179,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),(R Z5590 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3263,Z6220,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,Z6512,(R u1 Z40 1)⟩,⟨Z1117,Z4616,Z7625,Z1117⟩,⟨(R u104 Z1856 104),(R Z5322 u20 20),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2589 49),Z5742,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z472,Z3760,Z6704,Z472⟩,⟨Z1345,Z4968,Z1345,Z1345⟩,⟨Z2171,Z5420,Z2171,Z2171⟩,⟨Z2780,(R (R Z5869 u60 60) u124 124),Z2780,Z2780⟩⟩,⟨⟨(R u80 Z592 80),Z4133,(R Z6866 u68 68),(R u80 Z592 80)⟩,⟨(R u29 Z1468 29),(R (R (R Z5085 u20 20) u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2269,Z5522,Z2269,Z2269⟩,⟨(R Z2993 u124 124),(R Z6082 u70 70),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4381,Z7273,(R Z906 u20 20)⟩,⟨Z1604,Z5208,Z1604,Z1604⟩,⟨(R u109 Z2409 109),Z5621,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3323,Z6270,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,Z6554,(R u1 Z100 1)⟩,⟨Z1160,(R (R Z4682 u60 60) u124 124),(R Z7669 u88 88),Z1160⟩,⟨(R Z1948 u40 40),(R Z5339 u20 20),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z5787 u60 60) u124 124),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z505,Z3813,(R Z6751 u68 68),Z505⟩,⟨Z1368,Z4993,Z1368,Z1368⟩,⟨Z2187,Z5441,Z2187,Z2187⟩,⟨Z2817,(R Z5966 u68 68),Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4228,(R (R Z6959 u70 70) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),Z5114,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2304 45),Z5544,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3042,(R Z6132 u71 71),Z3042,Z3042⟩⟩,⟨⟨Z934,(R (R Z4412 u60 60) u124 124),(R Z7337 u88 88),Z934⟩,⟨Z1723,Z5231,Z1723,Z1723⟩,⟨(R u49 Z2494 49),Z5646,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3375,Z6374,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3661,Z6594,(R u1 Z195 1)⟩,⟨Z1210,(R (R Z4727 u60 60) u124 124),Z7736,Z1210⟩,⟨(R u104 (R u72 Z2069 72) 104),(R Z5372 u20 20),(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨(R Z2680 u124 124),(R Z5818 u103 103),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z533,Z3868,(R Z6799 u68 68),Z533⟩,⟨Z1402,Z5019,Z1402,Z1402⟩,⟨Z2218,Z5474,Z2218,Z2218⟩,⟨(R u64 Z2845 64),(R Z6004 u68 68),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4304 u20 20) u60 60) u124 124),(R (R Z7056 u71 71) u88 88),(R Z746 u16 16)⟩,⟨(R u29 Z1509 29),Z5150,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z5568,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z6184,Z3158,Z3158⟩⟩,⟨⟨Z983,Z4476,Z7490,Z983⟩,⟨Z1762,Z5263,Z1762,Z1762⟩,⟨(R u113 Z2517 113),(R Z5686 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3456,Z6430,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R Z6478 u88 88),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z4568,Z7558,(R u93 Z1082 93)⟩,⟨Z1828,Z5305,Z1828,Z1828⟩,⟨(R u113 Z2555 113),(R Z5726 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3726,Z6674,(R u1 Z415 1)⟩,⟨Z1322,(R (R (R Z4949 u20 20) u60 60) u124 124),Z7818,Z1322⟩,⟨Z2150,(R Z5408 u20 20),Z2150,Z2150⟩,⟨Z2760,(R (R Z5850 u60 60) u124 124),Z2760,Z2760⟩⟩,⟨⟨Z567,Z4084,(R Z6841 u68 68),Z567⟩,⟨Z1442,(R Z5057 u20 20),Z1442,Z1442⟩,⟨Z2249,(R (R Z5503 u60 60) u124 124),Z2249,Z2249⟩,⟨Z2946,(R (R Z6054 u70 70) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z826 80),(R (R Z4359 u60 60) u124 124),Z7183,(R u80 Z826 80)⟩,⟨(R u29 Z1568 29),Z5186,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2365 109),Z5597,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3272 64),Z6244,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z6518,(R u1 Z44 1)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z4628 u103 103),(R Z7645 u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1871,(R Z5327 u20 20),Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z5748,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z483,Z3765,(R (R Z6725 u68 68) u70 70),Z483⟩,⟨Z1349,Z4973,Z1349,Z1349⟩,⟨Z2175,Z5424,Z2175,Z2175⟩,⟨Z2784,(R Z5875 u68 68),Z2784,Z2784⟩⟩,⟨⟨(R u80 Z598 80),Z4156,(R Z6875 u68 68),(R u80 Z598 80)⟩,⟨(R u29 Z1473 29),Z5097,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2275,Z5527,Z2275,Z2275⟩,⟨Z2997,(R Z6092 u70 70),Z2997,Z2997⟩⟩,⟨⟨Z921,Z4385,Z7285,Z921⟩,⟨(R u80 Z1638 80),Z5213,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2424 109),(R Z5627 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3333,Z6278,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,Z6562,(R u1 Z104 1)⟩,⟨Z1170,(R (R Z4697 u60 60) u124 124),(R Z7675 u88 88),Z1170⟩,⟨(R u104 Z1961 104),(R Z5348 u20 20),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z5795 u103 103),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z509,Z3830,(R Z6757 u68 68),Z509⟩,⟨Z1381,(R (R Z4999 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2197,(R Z5456 u103 103),Z2197,Z2197⟩,⟨Z2828,(R Z5980 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z689,Z4246,(R (R Z6973 u70 70) u88 88),Z689⟩,⟨(R u93 Z1496 93),Z5123,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),(R (R Z5548 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),(R Z6146 u71 71),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4418,(R Z7341 u88 88),(R Z960 u20 20)⟩,⟨Z1735,Z5242,Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z5652,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3388,Z6390,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z255,Z3675,Z6634,Z255⟩,⟨(R (R Z1224 u8 8) u20 20),Z4910,Z7749,(R (R Z1224 u8 8) u20 20)⟩,⟨(R u104 Z2073 104),(R Z5377 u20 20),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2708 113),(R Z5823 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z547,Z3880,(R (R Z6806 u68 68) u88 88),Z547⟩,⟨Z1407,(R Z5030 u103 103),Z1407,Z1407⟩,⟨Z2225,Z5479,Z2225,Z2225⟩,⟨Z2853,(R Z6012 u68 68),Z2853,Z2853⟩⟩,⟨⟨(R u80 Z757 80),Z4314,(R (R Z7083 u71 71) u88 88),(R u80 Z757 80)⟩,⟨(R u93 Z1530 93),Z5161,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z5573,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3205 u128 128),Z6194,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z988,(R (R Z4502 u60 60) u124 124),(R Z7503 u88 88),Z988⟩,⟨Z1787,(R (R Z5274 u60 60) u124 124),Z1787,Z1787⟩,⟨Z2522,(R (R Z5695 u60 60) u124 124),Z2522,Z2522⟩,⟨Z3463,Z6438,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R Z6452 u88 88),(R u1 Z6 1)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4520,(R Z7509 u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R Z1812 u103 103),Z5283,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),(R (R Z5702 u60 60) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3684,Z6644,(R Z269 u8 8)⟩,⟨(R u29 Z1255 29),Z4920,Z7759,(R u29 Z1255 29)⟩,⟨Z2083,(R (R (R Z5387 u20 20) u60 60) u124 124),Z2083,Z2083⟩,⟨(R u113 Z2726 113),(R Z5830 u103 103),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z555,Z3886,(R (R Z6819 u68 68) u88 88),Z555⟩,⟨Z1412,Z5040,Z1412,Z1412⟩,⟨Z2235,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2235,Z2235⟩,⟨(R u104 Z2872 104),(R Z6022 u68 68),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u80 Z809 80),Z4320,(R (R Z7113 u71 71) u88 88),(R u80 Z809 80)⟩,⟨(R u93 Z1535 93),(R Z5167 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),Z5579,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3211,Z6207,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R Z6488 u88 88),(R u65 Z32 65)⟩,⟨Z1098,Z4588,Z7588,Z1098⟩,⟨(R u104 Z1845 104),(R (R Z5311 u60 60) u124 124),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2576 49),Z5732,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3735,Z6682,(R u65 Z447 65)⟩,⟨Z1329,Z4957,Z7828,Z1329⟩,⟨Z2158,(R Z5413 u20 20),Z2158,Z2158⟩,⟨Z2771,(R (R Z5860 u60 60) u124 124),Z2771,Z2771⟩⟩,⟨⟨Z575,Z4096,(R Z6850 u68 68),Z575⟩,⟨Z1453,Z5068,Z1453,Z1453⟩,⟨Z2260,Z5509,Z2260,Z2260⟩,⟨Z2978,(R Z6064 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4370,Z7222,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5193 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),Z5604,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3280 64),Z6254,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3589,Z6536,(R (R Z87 u68 68) u70 70)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4648 u103 103),(R Z7654 u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z5332 u20 20) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z498,Z3794,(R (R Z6739 u68 68) u71 71),Z498⟩,⟨Z1356,(R Z4983 u103 103),Z1356,Z1356⟩,⟨Z2180,Z5432,Z2180,Z2180⟩,⟨Z2795,Z5942,Z2795,Z2795⟩⟩,⟨⟨(R u80 Z610 80),Z4184,(R (R Z6895 u70 70) u71 71),(R u80 Z610 80)⟩,⟨(R u93 Z1485 93),Z5104,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2289 u124 124),(R Z5534 u103 103),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3017,(R Z6114 u71 71),Z3017,Z3017⟩⟩,⟨⟨Z926,Z4404,Z7325,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5219 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5637,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3352,Z6350,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z150,Z3641,Z6580,Z150⟩,⟨(R Z1196 u88 88),(R (R Z4711 u60 60) u124 124),Z7690,(R Z1196 u88 88)⟩,⟨Z1995,(R Z5358 u20 20),Z1995,Z1995⟩,⟨Z2670,(R (R Z5808 u60 60) u124 124),Z2670,Z2670⟩⟩,⟨⟨Z515,Z3852,(R Z6768 u68 68),Z515⟩,⟨Z1388,Z5007,Z1388,Z1388⟩,⟨Z2209,Z5463,Z2209,Z2209⟩,⟨(R Z2837 u103 103),(R Z5986 u68 68),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z696,(R Z4273 u20 20),(R Z7002 u70 70),Z696⟩,⟨(R u29 Z1502 29),Z5141,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),(R (R Z5556 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,(R Z6158 u71 71),Z3105,Z3105⟩⟩,⟨⟨Z970,Z4449,Z7379,Z970⟩,⟨Z1753,Z5249,Z1753,Z1753⟩,⟨(R u113 Z2510 113),Z5666,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3422,Z6410,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z6460 u88 88),(R u1 Z18 1)⟩,⟨(R (R Z1041 u68 68) u88 88),Z4540,Z7522,(R (R Z1041 u68 68) u88 88)⟩,⟨(R Z1817 u103 103),Z5294,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),Z5713,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z316,Z3710,Z6656,Z316⟩,⟨(R u93 Z1292 93),Z4932,Z7778,(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R (R (R (R Z5394 u20 20) u60 60) u103 103) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2748,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2748,Z2748⟩⟩,⟨⟨Z559,(R Z4059 u20 20),(R (R Z6824 u68 68) u88 88),Z559⟩,⟨Z1419,(R (R Z5044 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2239,Z5493,Z2239,Z2239⟩,⟨(R u49 Z2895 49),(R Z6034 u70 70),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4334,(R Z7153 u71 71),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u29 Z1555 29),Z5174,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),(R (R Z5584 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3259 u128 128),Z6214,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,Z6500,(R u1 Z37 1)⟩,⟨Z1109,(R (R Z4610 u60 60) u124 124),Z7613,Z1109⟩,⟨(R u104 Z1850 104),(R Z5318 u20 20),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2586 49),Z5738,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z465,Z3756,Z6692,Z465⟩,⟨Z1342,(R (R Z4963 u60 60) u124 124),Z7846,Z1342⟩,⟨Z2165,(R Z5417 u20 20),Z2165,Z2165⟩,⟨Z2776,(R (R Z5866 u60 60) u124 124),Z2776,Z2776⟩⟩,⟨⟨Z585,Z4118,(R Z6863 u68 68),Z585⟩,⟨(R Z1463 u124 124),(R Z5074 u20 20),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2266 u60 60),(R Z5513 u103 103),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2990,(R Z6076 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4378,Z7250,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5202 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2396 45),(R (R Z5614 u60 60) u124 124),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3319,Z6265,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,Z6548,(R u1 Z91 1)⟩,⟨Z1154,(R (R Z4664 u60 60) u124 124),(R Z7658 u88 88),Z1154⟩,⟨Z1943,(R Z5336 u20 20),Z1943,Z1943⟩,⟨Z2626,(R (R Z5783 u60 60) u124 124),Z2626,Z2626⟩⟩,⟨⟨Z502,Z3800,(R (R Z6745 u68 68) u71 71),Z502⟩,⟨Z1360,(R (R Z4988 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2184,Z5438,Z2184,Z2184⟩,⟨Z2807,(R (R Z5960 u68 68) u71 71),Z2807,Z2807⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4197,(R (R Z6947 u70 70) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),Z5110,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2294 u124 124),Z5541,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3025,(R (R Z6124 u71 71) u88 88),Z3025,Z3025⟩⟩,⟨⟨Z931,Z4408,(R Z7332 u88 88),Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5227 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),Z5643,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,Z6362,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3647,Z6588,(R Z165 u20 20)⟩,⟨(R Z1200 u71 71),(R (R Z4723 u60 60) u124 124),Z7725,(R Z1200 u71 71)⟩,⟨(R Z2001 u40 40),(R Z5369 u20 20),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2677,(R (R Z5814 u60 60) u124 124),Z2677,Z2677⟩⟩,⟨⟨Z524,Z3857,(R Z6793 u68 68),Z524⟩,⟨Z1396,Z5011,Z1396,Z1396⟩,⟨Z2214,Z5469,Z2214,Z2214⟩,⟨Z2841,(R Z5994 u68 68),Z2841,Z2841⟩⟩,⟨⟨Z724,(R Z4297 u20 20),(R Z7028 u70 70),Z724⟩,⟨(R u29 Z1506 29),(R (R Z5145 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6171,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z980,Z4462,Z7389,Z980⟩,⟨Z1759,Z5258,Z1759,Z1759⟩,⟨(R u113 Z2514 113),(R Z5681 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3452,Z6424,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R Z6472 u88 88),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R (R Z4544 u60 60) u124 124),Z7536,(R u93 Z1070 93)⟩,⟨Z1822,(R (R Z5300 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z5720,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3719,Z6664,(R Z321 u8 8)⟩,⟨Z1315,(R Z4946 u20 20),Z7787,Z1315⟩,⟨Z2133,(R Z5402 u20 20),Z2133,Z2133⟩,⟨Z2756,(R (R Z5847 u60 60) u124 124),Z2756,Z2756⟩⟩,⟨⟨Z563,Z4066,(R Z6830 u68 68),Z563⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5054 u60 60) u124 124),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2243,Z5499,Z2243,Z2243⟩,⟨(R u113 Z2933 113),(R Z6046 u70 70),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4355,(R Z7176 u88 88),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z5593,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3266 64),Z6222,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,Z6514,(R u1 Z41 1)⟩,⟨Z1119,Z4619,(R Z7636 u88 88),Z1119⟩,⟨Z1858,(R Z5323 u20 20),Z1858,Z1858⟩,⟨(R u49 Z2590 49),(R (R Z5744 u60 60) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z475,Z3761,(R (R (R Z6719 u68 68) u70 70) u88 88),Z475⟩,⟨Z1346,Z4969,Z1346,Z1346⟩,⟨Z2172,Z5421,Z2172,Z2172⟩,⟨Z2781,(R (R Z5870 u60 60) u124 124),Z2781,Z2781⟩⟩,⟨⟨Z594,Z4136,(R Z6869 u68 68),Z594⟩,⟨(R u29 Z1469 29),Z5089,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2270,(R Z5524 u103 103),Z2270,Z2270⟩,⟨(R Z2994 u124 124),(R Z6086 u70 70),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4382,Z7274,(R Z907 u20 20)⟩,⟨Z1606,Z5209,Z1606,Z1606⟩,⟨(R u109 Z2411 109),(R (R Z5622 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3324,Z6272,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,Z6556,(R u1 Z101 1)⟩,⟨Z1165,(R (R Z4683 u60 60) u124 124),(R Z7670 u88 88),Z1165⟩,⟨Z1949,(R Z5340 u20 20),Z1949,Z1949⟩,⟨(R Z2651 u20 20),(R Z5791 u103 103),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z506,Z3816,(R (R Z6752 u68 68) u88 88),Z506⟩,⟨Z1369,(R Z4994 u103 103),Z1369,Z1369⟩,⟨Z2188,Z5442,Z2188,Z2188⟩,⟨Z2818,(R Z5968 u68 68),Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4242 u60 60) u124 124),(R Z6960 u70 70),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z5116,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z5545,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3043,(R Z6134 u71 71),Z3043,Z3043⟩⟩,⟨⟨Z936,Z4414,(R Z7338 u88 88),Z936⟩,⟨Z1725,(R (R Z5232 u60 60) u124 124),Z1725,Z1725⟩,⟨(R u49 Z2497 49),(R (R Z5647 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3382,Z6378,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3671,Z6596,(R u1 Z206 1)⟩,⟨Z1216,(R (R Z4728 u60 60) u124 124),Z7737,Z1216⟩,⟨(R u104 Z2070 104),(R Z5373 u20 20),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2681,(R Z5819 u103 103),Z2681,Z2681⟩⟩,⟨⟨Z534,Z3873,(R Z6801 u68 68),Z534⟩,⟨Z1403,Z5022,Z1403,Z1403⟩,⟨Z2220,Z5476,Z2220,Z2220⟩,⟨Z2847,(R Z6006 u68 68),Z2847,Z2847⟩⟩,⟨⟨(R Z747 u16 16),(R Z4310 u20 20),(R Z7057 u71 71),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),(R (R Z5569 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3169 64),(R Z6186 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z984,(R Z4484 u103 103),Z7496,Z984⟩,⟨Z1763,(R (R Z5265 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2518 113),(R (R Z5690 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3458,Z6432,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,(R Z6480 u88 88),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R (R Z4578 u60 60) u124 124),Z7559,(R u93 Z1083 93)⟩,⟨Z1832,Z5306,Z1832,Z1832⟩,⟨(R u113 Z2556 113),(R Z5727 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z429,Z3729,Z6676,Z429⟩,⟨Z1323,Z4952,Z7819,Z1323⟩,⟨Z2151,(R (R (R Z5409 u20 20) u60 60) u124 124),Z2151,Z2151⟩,⟨Z2762,(R (R Z5851 u60 60) u124 124),Z2762,Z2762⟩⟩,⟨⟨Z568,Z4088,(R Z6842 u68 68),Z568⟩,⟨Z1444,Z5059,Z1444,Z1444⟩,⟨Z2251,Z5504,Z2251,Z2251⟩,⟨Z2956,(R (R Z6056 u70 70) u88 88),Z2956,Z2956⟩⟩,⟨⟨Z830,(R (R Z4360 u60 60) u124 124),(R Z7203 u88 88),Z830⟩,⟨(R u29 Z1569 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2381,Z5599,Z2381,Z2381⟩,⟨(R u64 Z3273 64),(R Z6246 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,Z6520,(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),(R Z4635 u103 103),(R Z7646 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5328 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2604 113),Z5749,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z488,Z3767,(R (R Z6726 u68 68) u70 70),Z488⟩,⟨Z1350,Z4974,Z1350,Z1350⟩,⟨Z2176,Z5426,Z2176,Z2176⟩,⟨Z2785,(R Z5879 u70 70),Z2785,Z2785⟩⟩,⟨⟨Z601,Z4164,(R Z6876 u68 68),Z601⟩,⟨(R u29 Z1476 29),Z5098,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2277,Z5528,Z2277,Z2277⟩,⟨(R Z2998 u124 124),(R Z6094 u70 70),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z922,Z4387,(R Z7308 u88 88),Z922⟩,⟨(R u80 Z1644 80),Z5215,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2435,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2435,Z2435⟩,⟨Z3335,Z6280,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z6564,(R u65 Z128 65)⟩,⟨Z1172,(R (R Z4698 u60 60) u124 124),(R Z7676 u88 88),Z1172⟩,⟨(R u104 Z1962 104),(R (R (R Z5349 u20 20) u60 60) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2660,Z5797,Z2660,Z2660⟩⟩,⟨⟨Z510,Z3842,(R Z6759 u68 68),Z510⟩,⟨Z1382,Z5003,Z1382,Z1382⟩,⟨Z2198,Z5457,Z2198,Z2198⟩,⟨Z2831,(R (R Z5981 u68 68) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R Z692 u16 16),(R Z4254 u20 20),(R (R Z6980 u70 70) u88 88),(R Z692 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z5549,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3048 u124 124),(R Z6148 u71 71),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z962,Z4419,Z7346,Z962⟩,⟨Z1736,Z5243,Z1736,Z1736⟩,⟨(R u113 Z2506 113),(R Z5655 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3405,Z6394,Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z256,Z3677,Z6636,Z256⟩,⟨(R Z1225 u8 8),Z4912,Z7750,(R Z1225 u8 8)⟩,⟨(R u104 (R u72 Z2074 72) 104),(R Z5378 u20 20),(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨(R u113 Z2713 113),(R Z5824 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z548,Z3881,(R Z6809 u68 68),Z548⟩,⟨Z1408,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1408,Z1408⟩,⟨Z2229,Z5480,Z2229,Z2229⟩,⟨(R u64 Z2855 64),(R Z6014 u68 68),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z776 u71 71),Z4315,(R Z7088 u71 71),(R Z776 u71 71)⟩,⟨(R u93 Z1531 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),(R (R Z5574 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3206 u128 128),Z6196,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1017,(R (R Z4503 u60 60) u124 124),(R Z7505 u88 88),Z1017⟩,⟨Z1788,(R Z5277 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2523 49),Z5697,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3464,Z6440,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R Z6454 u88 88),(R u1 Z8 1)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z4523 u103 103),(R Z7510 u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R Z1813 u103 103),(R Z5286 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z5705 u60 60) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3688,Z6646,(R Z270 u8 8)⟩,⟨(R u29 Z1266 29),Z4926,Z7761,(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),(R Z5388 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2731,(R Z5831 u103 103),Z2731,Z2731⟩⟩,⟨⟨Z556,(R Z3911 u20 20),(R (R Z6820 u68 68) u88 88),Z556⟩,⟨Z1413,Z5041,Z1413,Z1413⟩,⟨Z2236,Z5490,Z2236,Z2236⟩,⟨(R u104 Z2878 104),(R Z6024 u68 68),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u80 Z810 80),Z4328,(R Z7138 u71 71),(R u80 Z810 80)⟩,⟨(R u93 Z1536 93),(R Z5168 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),Z5580,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3216 64),Z6208,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,Z6494,(R u65 Z34 65)⟩,⟨Z1101,Z4596,Z7590,Z1101⟩,⟨Z1846,(R Z5313 u20 20),Z1846,Z1846⟩,⟨(R u49 Z2577 49),Z5733,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z455,Z3737,Z6683,Z455⟩,⟨Z1330,Z4959,Z7833,Z1330⟩,⟨Z2159,(R Z5414 u20 20),Z2159,Z2159⟩,⟨Z2773,(R (R Z5861 u60 60) u124 124),Z2773,Z2773⟩⟩,⟨⟨Z579,(R (R Z4110 u60 60) u124 124),(R Z6851 u68 68),Z579⟩,⟨Z1456,Z5069,Z1456,Z1456⟩,⟨(R Z2263 u60 60),Z5510,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2979,(R Z6066 u70 70),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4372,(R Z7229 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5194 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2393 45),(R (R Z5605 u60 60) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3284 64),Z6256,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z6542,Z88⟩,⟨Z1148,Z4656,(R Z7655 u88 88),Z1148⟩,⟨Z1924,(R Z5333 u20 20),Z1924,Z1924⟩,⟨(R u113 Z2615 113),(R (R Z5771 u60 60) u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z499,Z3795,(R (R Z6741 u68 68) u71 71),Z499⟩,⟨Z1357,Z4984,Z1357,Z1357⟩,⟨Z2181,Z5434,Z2181,Z2181⟩,⟨Z2796,(R (R Z5954 u68 68) u70 70),Z2796,Z2796⟩⟩,⟨⟨(R Z615 u68 68),Z4188,(R Z6901 u70 70),(R Z615 u68 68)⟩,⟨(R u93 Z1486 93),Z5105,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2290,Z5537,Z2290,Z2290⟩,⟨Z3018,(R Z6118 u71 71),Z3018,Z3018⟩⟩,⟨⟨Z927,Z4405,Z7327,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5220,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2474 80),Z5638,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3353,(R Z6354 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3642,Z6582,(R (R Z162 u8 8) u20 20)⟩,⟨(R (R Z1197 u71 71) u88 88),(R (R Z4712 u60 60) u124 124),Z7698,(R (R Z1197 u71 71) u88 88)⟩,⟨Z1996,(R (R (R Z5360 u20 20) u60 60) u124 124),Z1996,Z1996⟩,⟨Z2673,Z5809,Z2673,Z2673⟩⟩,⟨⟨Z518,Z3854,(R Z6770 u68 68),Z518⟩,⟨Z1391,Z5008,Z1391,Z1391⟩,⟨Z2210,Z5464,Z2210,Z2210⟩,⟨(R Z2838 u103 103),(R Z5988 u68 68),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4274 u20 20),(R Z7004 u70 70),(R u80 Z709 80)⟩,⟨(R u29 Z1503 29),Z5142,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),(R Z5560 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6162 u71 71),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z971,(R (R Z4458 u60 60) u124 124),Z7380,Z971⟩,⟨Z1754,Z5251,Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R (R Z5669 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3427,Z6412,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z6466 u88 88),(R u65 Z19 65)⟩,⟨Z1042,(R (R Z4541 u60 60) u124 124),Z7524,Z1042⟩,⟨Z1818,(R (R Z5295 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R (R Z5714 u60 60) u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z317,Z3715,Z6658,Z317⟩,⟨(R u93 Z1293 93),(R (R Z4934 u60 60) u124 124),Z7779,(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),(R Z5398 u20 20),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2749,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2749,Z2749⟩⟩,⟨⟨Z560,(R Z4060 u20 20),(R (R Z6825 u68 68) u88 88),Z560⟩,⟨Z1425,(R (R Z5048 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2240,Z5495,Z2240,Z2240⟩,⟨(R u113 Z2921 113),(R Z6036 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z815 80),Z4336,(R Z7154 u71 71),(R u80 Z815 80)⟩,⟨(R u29 Z1556 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),(R (R Z5585 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3260 u128 128),Z6216,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,Z6508,(R u1 Z38 1)⟩,⟨Z1111,(R (R Z4611 u60 60) u124 124),Z7614,Z1111⟩,⟨Z1852,(R (R Z5319 u20 20) u103 103),Z1852,Z1852⟩,⟨(R u49 Z2587 49),Z5739,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z466,Z3758,Z6694,Z466⟩,⟨Z1343,Z4965,Z1343,Z1343⟩,⟨Z2166,Z5418,Z2166,Z2166⟩,⟨Z2777,(R (R Z5867 u60 60) u124 124),Z2777,Z2777⟩⟩,⟨⟨(R Z587 u16 16),(R Z4126 u20 20),(R Z6864 u68 68),(R Z587 u16 16)⟩,⟨(R Z1464 u124 124),(R Z5078 u20 20),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2267 u60 60),(R (R Z5518 u60 60) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2991,(R Z6078 u70 70),Z2991,Z2991⟩⟩,⟨⟨Z883,Z4379,Z7252,Z883⟩,⟨(R u93 Z1594 93),(R Z5204 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2397 45),Z5618,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3320,Z6267,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z6550,(R u1 Z92 1)⟩,⟨Z1155,Z4668,(R Z7667 u88 88),Z1155⟩,⟨(R Z1945 u40 40),(R (R (R Z5337 u20 20) u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2628,Z5785,Z2628,Z2628⟩⟩,⟨⟨Z503,Z3810,(R Z6748 u68 68),Z503⟩,⟨Z1362,Z4989,Z1362,Z1362⟩,⟨Z2185,Z5439,Z2185,Z2185⟩,⟨Z2810,(R Z5962 u68 68),Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4213,(R Z6948 u70 70),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z5111,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z5542,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3037,(R Z6126 u71 71),Z3037,Z3037⟩⟩,⟨⟨Z932,(R (R Z4410 u60 60) u124 124),(R Z7333 u88 88),Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5229,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z5644 u60 60) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3372,Z6366,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3649,Z6590,(R (R Z166 u8 8) u20 20)⟩,⟨Z1203,(R (R Z4724 u60 60) u124 124),Z7734,Z1203⟩,⟨(R u104 Z2067 104),(R (R (R Z5370 u20 20) u60 60) u124 124),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2678 u124 124),(R (R Z5815 u60 60) u124 124),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z525,Z3861,(R (R Z6794 u68 68) u88 88),Z525⟩,⟨Z1400,Z5012,Z1400,Z1400⟩,⟨Z2215,(R (R Z5470 u60 60) u124 124),Z2215,Z2215⟩,⟨(R u64 Z2842 64),(R Z5996 u68 68),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z741,(R Z4300 u20 20),(R Z7029 u70 70),Z741⟩,⟨(R u29 Z1507 29),Z5146,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z5566,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6178,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z981,Z4466,Z7390,Z981⟩,⟨Z1760,(R Z5260 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2515 113),(R Z5682 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3454,Z6426,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z6474 u88 88),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),Z4551,Z7546,(R u93 Z1076 93)⟩,⟨Z1826,Z5302,Z1826,Z1826⟩,⟨(R u113 Z2553 113),(R (R Z5722 u60 60) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3724,Z6666,(R Z323 u8 8)⟩,⟨Z1316,(R Z4947 u20 20),Z7788,Z1316⟩,⟨Z2136,(R (R (R Z5405 u20 20) u60 60) u124 124),Z2136,Z2136⟩,⟨Z2757,Z5848,Z2757,Z2757⟩⟩,⟨⟨Z564,Z4068,(R Z6832 u68 68),Z564⟩,⟨Z1440,(R (R Z5055 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2246,(R (R Z5500 u60 60) u124 124),Z2246,Z2246⟩,⟨(R u113 Z2934 113),(R Z6050 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4356,Z7177,(R u80 (R u72 Z821 72) 80)⟩,⟨(R u29 Z1566 29),Z5182,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2363 109),Z5594,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3267 64),Z6228,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z6515,(R u1 Z42 1)⟩,⟨Z1120,Z4620,(R Z7638 u88 88),Z1120⟩,⟨(R u104 Z1861 104),(R (R (R Z5324 u20 20) u60 60) u124 124),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2591 49),Z5746,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z478,Z3763,(R (R Z6722 u68 68) u70 70),Z478⟩,⟨Z1347,(R Z4971 u103 103),Z1347,Z1347⟩,⟨Z2173,Z5422,Z2173,Z2173⟩,⟨Z2782,Z5871,Z2782,Z2782⟩⟩,⟨⟨Z595,Z4140,(R Z6870 u68 68),Z595⟩,⟨(R u29 Z1470 29),Z5093,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2272,Z5525,Z2272,Z2272⟩,⟨(R Z2995 u124 124),(R Z6088 u70 70),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z908,Z4383,Z7275,Z908⟩,⟨(R u64 Z1624 64),Z5211,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2420 109),Z5623,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3325,Z6274,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,Z6558,(R u1 Z102 1)⟩,⟨Z1167,(R (R Z4684 u60 60) u124 124),(R Z7673 u88 88),Z1167⟩,⟨(R u104 Z1951 104),(R Z5342 u20 20),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5792 u103 103),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z507,Z3821,(R Z6753 u68 68),Z507⟩,⟨Z1370,Z4995,Z1370,Z1370⟩,⟨Z2189,Z5443,Z2189,Z2189⟩,⟨Z2820,(R Z5974 u68 68),Z2820,Z2820⟩⟩,⟨⟨Z671,(R (R Z4243 u60 60) u124 124),(R (R Z6971 u70 70) u88 88),Z671⟩,⟨(R u93 Z1494 93),(R Z5119 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),Z5546,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3044,(R Z6136 u71 71),Z3044,Z3044⟩⟩,⟨⟨(R Z957 u20 20),Z4416,(R Z7339 u88 88),(R Z957 u20 20)⟩,⟨Z1733,Z5236,Z1733,Z1733⟩,⟨(R u49 Z2498 49),(R (R Z5650 u60 60) u124 124),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3384,Z6382,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3672,Z6630,(R u65 Z239 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4730,Z7738,(R (R Z1222 u8 8) u20 20)⟩,⟨(R u104 (R u72 Z2071 72) 104),(R Z5375 u20 20),(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨(R u49 Z2682 49),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z536,Z3875,(R Z6802 u68 68),Z536⟩,⟨Z1404,Z5023,Z1404,Z1404⟩,⟨Z2223,Z5477,Z2223,Z2223⟩,⟨(R u64 Z2849 64),(R Z6008 u68 68),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4312 u20 20),(R Z7061 u71 71),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),Z5158,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z5571,Z2329,Z2329⟩,⟨Z3183,Z6191,Z3183,Z3183⟩⟩,⟨⟨Z985,Z4492,(R Z7501 u88 88),Z985⟩,⟨Z1765,Z5267,Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z5693,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3460,Z6434,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R Z6482 u88 88),(R u65 Z27 65)⟩,⟨Z1091,(R (R Z4579 u60 60) u124 124),(R Z7571 u88 88),Z1091⟩,⟨Z1833,(R (R Z5307 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z5728 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3730,Z6678,(R u65 Z434 65)⟩,⟨Z1324,Z4953,Z7823,Z1324⟩,⟨Z2152,(R Z5410 u20 20),Z2152,Z2152⟩,⟨Z2764,(R (R Z5854 u60 60) u124 124),Z2764,Z2764⟩⟩,⟨⟨Z569,(R Z4091 u103 103),(R Z6843 u68 68),Z569⟩,⟨Z1447,Z5061,Z1447,Z1447⟩,⟨Z2253,Z5505,Z2253,Z2253⟩,⟨Z2965,(R Z6058 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4364,Z7205,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5188,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),(R Z5600 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3274 64),(R Z6248 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,Z6524,(R u65 Z69 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z7647 u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1894,(R Z5329 u20 20),Z1894,Z1894⟩,⟨(R u113 Z2605 113),(R (R Z5750 u60 60) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z489,Z3773,(R (R Z6734 u68 68) u71 71),Z489⟩,⟨Z1353,(R (R Z4976 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2177,Z5427,Z2177,Z2177⟩,⟨Z2786,Z5886,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z4178 u60 60) u124 124),(R Z6878 u68 68),(R u80 Z603 80)⟩,⟨(R u29 Z1477 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2279,(R (R Z5529 u60 60) u124 124),Z2279,Z2279⟩,⟨Z2999,(R Z6096 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z923,Z4388,Z7313,Z923⟩,⟨(R (R Z1654 u88 88) u128 128),Z5216,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u64 Z2441 64),Z5633,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3337,Z6282,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,Z6574,(R u65 Z129 65)⟩,⟨Z1187,(R (R Z4699 u60 60) u124 124),(R Z7678 u88 88),Z1187⟩,⟨Z1967,(R Z5352 u20 20),Z1967,Z1967⟩,⟨Z2661,Z5798,Z2661,Z2661⟩⟩,⟨⟨Z511,Z3843,(R Z6760 u68 68),Z511⟩,⟨Z1383,(R Z5004 u103 103),Z1383,Z1383⟩,⟨Z2199,Z5458,Z2199,Z2199⟩,⟨(R Z2834 u103 103),(R (R Z5982 u68 68) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4255 u20 20),(R Z6985 u70 70),(R Z693 u16 16)⟩,⟨(R u93 Z1498 93),Z5126,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z5550,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3049 u124 124),(R Z6150 u71 71),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z967,Z4420,Z7364,Z967⟩,⟨Z1737,(R (R Z5244 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2507 113),Z5658,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3412,(R Z6402 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z265,Z3679,Z6638,Z265⟩,⟨(R (R Z1226 u8 8) u20 20),Z4915,Z7751,(R (R Z1226 u8 8) u20 20)⟩,⟨(R u104 (R u72 Z2075 72) 104),(R (R (R Z5379 u20 20) u60 60) u124 124),(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨(R u113 Z2714 113),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z550,Z3882,(R Z6811 u68 68),Z550⟩,⟨Z1409,(R Z5035 u103 103),Z1409,Z1409⟩,⟨Z2230,(R Z5482 u103 103),Z2230,Z2230⟩,⟨(R u64 Z2858 64),(R Z6016 u68 68),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4316,(R Z7100 u71 71),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1532 93),Z5163,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z5576,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3207 u128 128),Z6198,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1019,(R (R Z4504 u60 60) u124 124),(R Z7506 u88 88),Z1019⟩,⟨Z1789,Z5280,Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z5698,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z6442,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41085 ok41085)
