import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s39671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 132507192074449) (lf 9445705857616602398800) (lf 57349)) (node (lf 6510092305) (lf 3514795) (lf 6510092305) (lf 6510092305)) (node (lf 12953526453) (lf 16107503728) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348761) (lf 891802896575283236) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7453250302387237781643) (lf 140204310192311) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90068884478223274941366282) (lf 11678277678) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 96718788228421268288241712) (lf 783718704742776862) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8523603999) (lf 1071975468972752984) (lf 8523603999) (lf 8523603999))) (node (node (lf 5436219409) (lf 17249067233) (lf 5436219409) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 94567664025616) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 9371756731943835041836) (lf 1679437) (lf 1679437)) (node (lf 16443580645) (lf 1153051255569743880) (lf 16443580645) (lf 16443580645))) (node (node (lf 118209782210711) (lf 3359023) (lf 118209782210711) (lf 118209782210711)) (node (lf 64324987297813) (lf 123155503644696) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 140747891277832) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906726093) (lf 9076861016248450646038) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 1335431) (lf 1990771) (lf 9445831974898843418734) (lf 1335431)) (node (lf 95119098552453) (lf 3260783) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564861) (lf 109962840309806) (lf 1564861) (lf 1564861)) (node (lf 123709622493385) (lf 1071947981182058534) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 112711552835717) (lf 16443580601) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421184014633310388236) (lf 15033172035) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15369674957) (lf 7896071241543333707806) (lf 15369674957) (lf 15369674957)) (node (lf 8657838173) (lf 1153055655428358260) (lf 8657838173) (lf 8657838173))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446929) (lf 7379409277394614468624) (lf 62126769446929) (lf 62126769446929)) (node (lf 14832738445) (lf 8855301942174068244526) (lf 14832738445) (lf 14832738445)) (node (lf 7449927719) (lf 9445525676248111906828) (lf 7449927719) (lf 7449927719))) (node (node (lf 48929945346057) (lf 3277113) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 1080956279747117080) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429731860) (lf 1044920335097200652) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13503521126143666995246) (lf 9445804912619148918820) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1220741) (lf 16443662517) (lf 1220741) (lf 1220741)) (node (lf 10847144907794593103878) (lf 3449251) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581245) (lf 109963377180726) (lf 1581245) (lf 1581245)) (node (lf 680011) (lf 891813891691561016) (lf 680011) (lf 680011))) (node (node (lf 9731956875) (lf 17248985309) (lf 9731956875) (lf 9731956875)) (node (lf 8707709976289488486540) (lf 109962438402120) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 118210990497927) (lf 1008900885806055468) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 1153002877057400840) (lf 843877) (lf 843877))) (node (node (lf 810731505810817156) (lf 3244301) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318390276241) (lf 8855211853688846254096) (lf 97318390276241) (lf 97318390276241)) (node (lf 16040845455) (lf 8265105220901695832128) (lf 16040845455) (lf 16040845455)) (node (lf 1621357445551800420) (lf 9445669792535699652622) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 101165338640532) (lf 3227975) (lf 101165338640532) (lf 101165338640532)) (node (lf 135802102669463) (lf 8264961083723387158552) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 972862741193359374) (lf 65426915254295) (lf 65426915254295)) (node (lf 16040911023) (lf 7969885249331675054128) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11208417415) (lf 13798732086116386258998) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 774698305241579536) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575599) (lf 116561923440716) (lf 12953575599) (lf 12953575599)) (node (lf 1810525) (lf 1107994370387132486) (lf 1810525) (lf 1810525))) (node (node (lf 26939175854093) (lf 141304358953199) (lf 26939175854093) (lf 26939175854093)) (node (lf 91277957943850287122169870) (lf 1080976068271767619) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564270279) (lf 900825489865244736) (lf 14564270279) (lf 14564270279)) (node (lf 1876131) (lf 972878680487821320) (lf 1876131) (lf 1876131))) (node (node (lf 84023517546408279848181778) (lf 3195173) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 3691421747) (lf 7896107262643771342864) (lf 3691421747) (lf 3691421747)) (node (lf 62127843385361) (lf 90170355646472) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449976939) (lf 7969930269934786052116) (lf 7449976939) (lf 7449976939))) (node (node (lf 122606218043535) (lf 3408215) (lf 122606218043535) (lf 122606218043535)) (node (lf 35737953558553) (lf 105563719991326) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164759) (lf 1062934734143586324) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926084186161) (lf 9445669815625443835960) (lf 70926084186161) (lf 70926084186161))))) (node (node (node (node (lf 90119) (lf 141303419347177) (lf 9445831958406169002064) (lf 90119)) (node (lf 352291) (lf 3309923) (lf 352291) (lf 352291)) (node (lf 106115288604825) (lf 100067101294636) (lf 106115288604825) (lf 106115288604825)) (node (lf 12691792317210438565912) (lf 1062939682415673380) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 42334217707533) (lf 16577896665) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452171) (lf 12215148598) (lf 11745452171) (lf 11745452171)) (node (lf 869299194305118384) (lf 7084324430306089467934) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321375) (lf 1071984265065775208) (lf 15101321375) (lf 15101321375))) (node (node (lf 114910844559501) (lf 2105585) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781505959783715618958) (lf 105562780467216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124497688531386380) (lf 8855301941074556616748) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941733) (lf 9445372553860781031436) (lf 1941733) (lf 1941733))) (node (node (lf 7896026202252887867526) (lf 3178801) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 6641539518842936737816) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353681) (lf 698140415009931276) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177933) (lf 9445561718239270469668) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 729663413244969092) (lf 16577880275) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 125905424130181) (lf 3375473) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564851) (lf 123156980039726) (lf 1564851) (lf 1564851)) (node (lf 15101272265) (lf 828759098861748272) (lf 15101272265) (lf 15101272265))) (node (node (lf 918828891648401546) (lf 17248755897) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304007577771) (lf 17046683715) (lf 130304007577771) (lf 130304007577771)) (node (lf 125358017413252) (lf 8265060166213724373022) (lf 125358017413252) (lf 125358017413252)) (node (lf 8657838161) (lf 972854491231649800) (lf 8657838161) (lf 8657838161))) (node (node (lf 46732801122323) (lf 3449251) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124835161333661712) (lf 810740301567524880) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14027415695) (lf 9371954891426951331886) (lf 14027415695) (lf 14027415695)) (node (lf 16040927463) (lf 9445624755439914237964) (lf 16040927463) (lf 16040927463))) (node (node (lf 5972893717) (lf 3440955) (lf 5972893717) (lf 5972893717)) (node (lf 65424633258023) (lf 7527046284777389129752) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916693) (lf 1098963530625744908) (lf 14295916693) (lf 14295916693)) (node (lf 132507192090799) (lf 9445561719338782097446) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 1543577607) (lf 2007253) (lf 1543577607) (lf 1543577607)) (node (lf 96218610196615) (lf 3359103) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564735) (lf 131953610063926) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 1062950677531951160) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 96217938927759) (lf 140753864851676) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060971) (lf 139649252352126) (lf 61026184060971) (lf 61026184060971)) (node (lf 1646665) (lf 900815594260594734) (lf 1646665) (lf 1646665)) (node (lf 827427) (lf 1153011673150554120) (lf 827427) (lf 827427))) (node (node (lf 954862087049461892) (lf 3195157) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030833297) (lf 7379481334988652527632) (lf 132503030833297) (lf 132503030833297)) (node (lf 1071978771065159822) (lf 8855355999663247949896) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1621357445551784008) (lf 7674584206371291693076) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 118759605084310) (lf 3375437) (lf 118759605084310) (lf 118759605084310)) (node (lf 105015642742935) (lf 8855301930079440338968) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 1098963530759962638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946281) (lf 9445669811227397324848) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 40133852274697) (lf 16577880279) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716705222821) (lf 900799095143686160) (lf 101716705222821) (lf 101716705222821)) (node (lf 12819292319) (lf 139651667968076) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 1044949469739221019) (lf 15101305045) (lf 15101305045))) (node (node (lf 44531361898505) (lf 1153061708313116862) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524510351) (lf 1144046257687216240) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906183) (lf 1008918477992099916) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990891) (lf 1153030364848504840) (lf 1990891) (lf 1990891))) (node (node (lf 100615582834835) (lf 3326245) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 8855401004873196158992) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078722576) (lf 108856348991496) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040943819) (lf 9076861015148939018260) (lf 16040943819) (lf 16040943819))) (node (node (lf 999903581552459926) (lf 3178841) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1405158271937314840) (lf 117658348077086) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 135804116066455) (lf 747682760361295894) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129454063665) (lf 9445804923614265196600) (lf 62129454063665) (lf 62129454063665))))) (node (node (node (node (lf 548875) (lf 141303419314353) (lf 8781713147352444665944) (lf 548875)) (node (lf 1466531) (lf 3260777) (lf 1466531) (lf 1466531)) (node (lf 7084382990303170461848) (lf 116559775957036) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 123709622509781) (lf 1153011674963247140) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 81000834017446539126980612) (lf 17249001657) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 12885450816) (lf 24741897609229) (lf 24741897609229)) (node (lf 1153027620231119024) (lf 8264925058224903012382) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2089183) (lf 1071986464089030764) (lf 2089183) (lf 2089183))) (node (node (lf 936845489248256140) (lf 17248952513) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 26941189365777) (lf 117657408552976) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027432139) (lf 8855446056262632734764) (lf 14027432139) (lf 14027432139)) (node (lf 1876133) (lf 9445471633052583362572) (lf 1876133) (lf 1876133))) (node (node (lf 1677910037) (lf 3375413) (lf 1677910037) (lf 1677910037)) (node (lf 103915996881045) (lf 774711505085366296) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 828739301008433164) (lf 16309199059) (lf 16309199059)) (node (lf 15906676909) (lf 8560226089090658467876) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 2483101701) (lf 2007157) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 3195253) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1466523) (lf 105565196386356) (lf 1466523) (lf 1466523)) (node (lf 8265118743802991411352) (lf 1044931880975925296) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 25840603766799) (lf 1153056760913395896) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577765) (lf 1008895937332641822) (lf 130304007577765) (lf 130304007577765)) (node (lf 47833655336967) (lf 9371909846634584522782) (lf 47833655336967) (lf 47833655336967)) (node (lf 123709890961617) (lf 1062927584632881160) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 83418980840614172431630340) (lf 3211529) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132503030849709) (lf 1080956279210246160) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966988943) (lf 8265060179407863906358) (lf 14966988943) (lf 14966988943)) (node (lf 16577847527) (lf 9076861010750892507148) (lf 16577847527) (lf 16577847527))) (node (node (lf 3825410057) (lf 3375425) (lf 3825410057) (lf 3825410057)) (node (lf 93696104730989123407855638) (lf 8264925054926368129048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 698139315632504846) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114734831) (lf 9445669805729839185958) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 2617368583) (lf 16443416757) (lf 2617368583) (lf 2617368583)) (node (lf 100617059360903) (lf 3473791) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523358271) (lf 116561118134336) (lf 8523358271) (lf 8523358271)) (node (lf 1810587) (lf 936857584546742342) (lf 1810587) (lf 1810587))) (node (node (lf 11745222795) (lf 134156258083004) (lf 11745222795) (lf 11745222795)) (node (lf 61026184060943) (lf 918828892922937388) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745223) (lf 864790095776448564) (lf 57730333745223) (lf 57730333745223)) (node (lf 843811) (lf 936845484885409800) (lf 843811) (lf 843811))) (node (node (lf 47830433718291) (lf 3293463) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607889) (lf 7527082309176361648144) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750395977) (lf 9372026971011221946454) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175145189) (lf 9445525680646158417940) (lf 16175145189) (lf 16175145189))) (node (node (lf 221203) (lf 3178833) (lf 221203) (lf 221203)) (node (lf 9076653869361651925158) (lf 8855337958876459368472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 747682760227078164) (lf 135804250415315) (lf 135804250415315)) (node (lf 62129856913489) (lf 9076770958549554233392) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 9740205143286557491204) (lf 17114783927) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099802173604) (lf 10201096216) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 17114325151) (lf 139652204838996) (lf 17114325151) (lf 17114325151)) (node (lf 1810645) (lf 1098992668690514000) (lf 1810645) (lf 1810645))) (node (node (lf 26939175837705) (lf 70927023743041) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015240155279) (lf 6346364587667236257808) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107668971721) (lf 1144031964371599446) (lf 128107668971721) (lf 128107668971721)) (node (lf 1876069) (lf 1153035862406725640) (lf 1876069) (lf 1876069))) (node (node (lf 118208171548823) (lf 3260711) (lf 118208171548823) (lf 118208171548823)) (node (lf 8929043885775664726162) (lf 95667712540696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432081) (lf 118753161601032) (lf 14027432081) (lf 14027432081)) (node (lf 62129722712109) (lf 6789194535126662774806) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 4362330137) (lf 3391835) (lf 4362330137) (lf 4362330137)) (node (lf 106115288719529) (lf 11544100908) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076770979996205891734) (lf 1044920335768289302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 111225898279995991998988336) (lf 9445669823322025230406) (lf 111225898279995991998988336) (lf 111225898279995991998988336))))) (node (node (node (node (lf 1204357) (lf 8892402629997261095088) (lf 9076861061328427384936) (lf 1204357)) (node (lf 10773132750418740527108) (lf 3244397) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516123) (lf 139649520484396) (lf 516123) (lf 516123)) (node (lf 123709622509721) (lf 936839992360697894) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 112709673787531) (lf 17248985321) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538124849165) (lf 14362632278) (lf 33538124849165) (lf 33538124849165)) (node (lf 680003) (lf 9371756724247253647390) (lf 680003) (lf 680003)) (node (lf 6510338137) (lf 1108015258960576620) (lf 6510338137) (lf 6510338137))) (node (node (lf 1543675923) (lf 17248821441) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688721) (lf 756691608480759824) (lf 62125695688721) (lf 62125695688721)) (node (lf 15906513101) (lf 8264961095818015064110) (lf 15906513101) (lf 15906513101)) (node (lf 7047274567) (lf 7305703363693911605260) (lf 7047274567) (lf 7047274567))) (node (node (lf 1677910025) (lf 3506487) (lf 1677910025) (lf 1677910025)) (node (lf 9002857885867424759956) (lf 864783497632940056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1089988771796639890) (lf 936833944040112140) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69826572574823) (lf 9076734923155465437220) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 10000375941) (lf 13724904574675183108148) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 3252619) (lf 1368103) (lf 1368103)) (node (lf 4362575917) (lf 123157382692916) (lf 4362575917) (lf 4362575917)) (node (lf 761883) (lf 1107982275759226928) (lf 761883) (lf 761883))) (node (node (lf 9961448974183116652550) (lf 1040507) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130303739076749) (lf 98967322124340) (lf 130303739076749) (lf 130303739076749)) (node (lf 12027736550504384708614) (lf 810742502201393196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1153045214564942040) (lf 891794094777597960) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 99516071190661) (lf 3326217) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783057) (lf 7084324422609508073488) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040681615) (lf 8265042170506912530496) (lf 16040681615) (lf 16040681615)) (node (lf 16577781927) (lf 9076590795872761413646) (lf 16577781927) (lf 16577781927))) (node (node (lf 101715094462613) (lf 3522881) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 7822230218754297856024) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 792718756098211854) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773485231) (lf 7674674293757002055728) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 4765048839) (lf 2023543) (lf 4765048839) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 9664225296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228243487) (lf 139650862661696) (lf 4228243487) (lf 4228243487)) (node (lf 1728715) (lf 1044943975603830854) (lf 1728715) (lf 1728715))) (node (node (lf 6420178585566483398790) (lf 115457138711704186634747966) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026049777679) (lf 1008911880586788928) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933703852041) (lf 1144013272673927220) (lf 48933703852041) (lf 48933703852041)) (node (lf 106994141370981130044981282) (lf 1107982273275625480) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 47830836371475) (lf 3490079) (lf 47830836371475) (lf 47830836371475)) (node (lf 8855301943827497320592) (lf 8265006115321614434320) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750395921) (lf 85221546491912) (lf 53331750395921) (lf 53331750395921)) (node (lf 132506789159081) (lf 8707691946493453205524) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1302559) (lf 3375445) (lf 1302559) (lf 1302559)) (node (lf 9076653868811560468630) (lf 94568603549726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 891797948303196180) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129856716849) (lf 8560181064089500958776) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1006739467) (lf 140204310421719) (lf 1006739467) (lf 1006739467)) (node (lf 1044936280432255142) (lf 10603749406) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 4362543153) (lf 131956428636256) (lf 4362543153) (lf 4362543153)) (node (lf 8523620447) (lf 1044953867785797659) (lf 8523620447) (lf 8523620447))) (node (node (lf 44533509398541) (lf 17249067249) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015105872015) (lf 7379382255796850196496) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 8264925065921484406828) (lf 15772262603) (lf 15772262603)) (node (lf 7852630117) (lf 1062977062656868360) (lf 7852630117) (lf 7852630117))) (node (node (lf 100615985488019) (lf 3375405) (lf 100615985488019) (lf 100615985488019)) (node (lf 64324987412517) (lf 109961363914776) (lf 64324987412517) (lf 64324987412517)) (node (lf 16175079633) (lf 130852286480392) (lf 16175079633) (lf 16175079633)) (node (lf 13429734148749317144620) (lf 7969930271034297679894) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 6510092319) (lf 3408225) (lf 6510092319) (lf 6510092319)) (node (lf 12416639145) (lf 12886278208) (lf 12416639145) (lf 12416639145)) (node (lf 53332287348821) (lf 1153006726825377814) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419363565) (lf 9445831952908610863174) (lf 141303419363565) (lf 141303419363565)))))) (node (node (node (node (node (lf 90117) (lf 132507192074417) (lf 9445777915210640457808) (lf 90117)) (node (lf 10625756967207314849808) (lf 3539297) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 101716973658265) (lf 17047027838) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332287332425) (lf 936838892849070116) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1155085) (lf 9372058511608756486326) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 11677491246) (lf 11745468587) (lf 11745468587)) (node (lf 106115557171377) (lf 810740302507048990) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321431) (lf 1153040260453302299) (lf 15101321431) (lf 15101321431))) (node (node (lf 97316511015053) (lf 17249067201) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715651750) (lf 95667175669776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 7084369473998944649260) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908965) (lf 1153052355081388040) (lf 1908965) (lf 1908965))) (node (node (lf 6715326495144419672198) (lf 3408175) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93089501971846011145191444) (lf 131951596797976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556881) (lf 140746079297544) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906726061) (lf 7674593222366639472676) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1204363) (lf 7986913395) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 3285391) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548467) (lf 112161863598126) (lf 1548467) (lf 1548467)) (node (lf 15101272277) (lf 1098969578946330662) (lf 15101272277) (lf 15101272277))) (node (node (lf 774698310208405636) (lf 16443449529) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238059478307651596) (lf 16107462768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295867525) (lf 8265006123018195828766) (lf 14295867525) (lf 14295867525)) (node (lf 70925010280529) (lf 792710503452475400) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 7895918111459421437968) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15906480269) (lf 7896107279136445759534) (lf 15906480269) (lf 15906480269)) (node (lf 7986798663) (lf 7674674273965792755724) (lf 7986798663) (lf 7986798663))) (node (node (lf 48932092846103) (lf 3309881) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772698647) (lf 1144006674530418712) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 1062926485121359884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503584177088541573166) (lf 6789194543922755797030) (lf 13503584177088541573166) (lf 13503584177088541573166)))) (node (node (node (lf 1351813) (lf 16443662549) (lf 1351813) (lf 1351813)) (node (lf 10847144912192639614982) (lf 3187075) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12685058221) (lf 112162400469046) (lf 12685058221) (lf 12685058221)) (node (lf 679963) (lf 936849887965347896) (lf 679963) (lf 679963))) (node (node (lf 87420906365063) (lf 17248985277) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709974640019669132) (lf 117659019796566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503909063) (lf 1080958479844114476) (lf 15503909063) (lf 15503909063)) (node (lf 876645) (lf 828744798566531080) (lf 876645) (lf 876645))) (node (node (lf 954846693886673028) (lf 3162383) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 132503030833321) (lf 9371720687753653223440) (lf 132503030833321) (lf 132503030833321)) (node (lf 1071978771065159878) (lf 8855401031261475225664) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13282160193960349040712) (lf 9445705821332718682126) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118757524684948) (lf 3260743) (lf 118757524684948) (lf 118757524684948)) (node (lf 100617327796375) (lf 7822284261949826400280) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 1044920335231418382) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114718383) (lf 8560181059691454447664) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 13355901063) (lf 13798700558169410289718) (lf 13355901063) (lf 13355901063)) (node (lf 101716705222823) (lf 783715955024183312) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953575583) (lf 117661435084876) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 1153030364848504859) (lf 6510321749) (lf 6510321749))) (node (node (lf 44531361898509) (lf 1153061708850118878) (lf 44531361898509) (lf 44531361898509)) (node (lf 91277957943850287122137102) (lf 1080987066810892384) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638012103) (lf 954873083440300104) (lf 15638012103) (lf 15638012103)) (node (lf 1925351) (lf 1044936275599491080) (lf 1925351) (lf 1925351))) (node (node (lf 84023517546404981246148614) (lf 3227941) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7717953587) (lf 8855337954478412857360) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192721) (lf 91269867290632) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040960235) (lf 8560226080294565445652) (lf 16040960235) (lf 16040960235))) (node (node (lf 122608365592727) (lf 3424599) (lf 122608365592727) (lf 122608365592727)) (node (lf 35737953542169) (lf 109961766567966) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804653068487) (lf 1071941933398343700) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129722499121) (lf 9445705844422462865464) (lf 62129722499121) (lf 62129722499121))))) (node (node (node (node (lf 155655) (lf 132507057856721) (lf 8707908156658962727000) (lf 155655)) (node (lf 1351843) (lf 3178857) (lf 1351843) (lf 1351843)) (node (lf 12953526441) (lf 105564659515436) (lf 12953526441) (lf 12953526441)) (node (lf 12691760790363645214744) (lf 1071946881670430756) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 42334217674757) (lf 16577896633) (lf 42334217674757) (lf 42334217674757)) (node (lf 15772016811) (lf 12214362166) (lf 15772016811) (lf 15772016811)) (node (lf 9445602264933595545776) (lf 8264916051025648255006) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1827031) (lf 1099005862830047336) (lf 1827031) (lf 1827031))) (node (node (lf 96766755192972) (lf 2105569) (lf 96766755192972) (lf 96766755192972)) (node (lf 8781505959233624260750) (lf 109960827043856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 8855337969871575646252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676901) (lf 9445399575458545303564) (lf 15906676901) (lf 15906676901))) (node (node (lf 7896026205551489900678) (lf 3211569) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973625493) (lf 7895918115857467949080) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609772716176) (lf 738675560435449868) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177901) (lf 7674737337554715590692) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1089541) (lf 16577880243) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 3408241) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564843) (lf 131953073193006) (lf 1564843) (lf 1564843)) (node (lf 123709622395033) (lf 891809493645049904) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 918828891447050372) (lf 15638143161) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95119232770189) (lf 774708756708950046) (lf 95119232770189) (lf 95119232770189)) (node (lf 125358554284164) (lf 8855355976573503766558) (lf 125358554284164) (lf 125358554284164)) (node (lf 106390194929471084095537232) (lf 1044912086343319560) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526761) (lf 864783497096069136) (lf 97318524526761) (lf 97318524526761)) (node (lf 14966988999) (lf 8855337974269622157364) (lf 14966988999) (lf 14966988999)) (node (lf 16577798375) (lf 8781587004781436207116) (lf 16577798375) (lf 16577798375))) (node (node (lf 31337759285257) (lf 3473723) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424633159703) (lf 7895981166252251250712) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832836821) (lf 1107970729880502284) (lf 14832836821) (lf 14832836821)) (node (lf 140203907735783) (lf 7674737338654227218470) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 2617319431) (lf 2007221) (lf 2617319431) (lf 2617319431)) (node (lf 100616656707719) (lf 3383707) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592311) (lf 139650191573046) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 1071957876786708536) (lf 1827037) (lf 1827037))) (node (node (lf 10671497359) (lf 140753864851644) (lf 10671497359) (lf 10671497359)) (node (lf 26941189316623) (lf 139649252048963) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933703852103) (lf 963865989043896366) (lf 48933703852103) (lf 48933703852103)) (node (lf 876647) (lf 1153012772662198280) (lf 876647) (lf 876647))) (node (node (lf 954862087250813060) (lf 3277077) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106114751733905) (lf 8264925050528321617936) (lf 106114751733905) (lf 106114751733905)) (node (lf 1071978771065127054) (lf 8265105225299742343240) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175145191) (lf 7674593213570546450452) (lf 16175145191) (lf 16175145191))) (node (node (lf 118759605084308) (lf 3391821) (lf 118759605084308) (lf 118759605084308)) (node (lf 135802505322663) (lf 9371810764144247308312) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215052822) (lf 1107970730014720014) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856946257) (lf 8560262124484747264048) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 9739988966106397196292) (lf 16577880247) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104984289445) (lf 1008895936393117712) (lf 128104984289445) (lf 128104984289445)) (node (lf 17114325175) (lf 117661971955796) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 1044949473161969744) (lf 15101305037) (lf 15101305037))) (node (node (lf 3288473615) (lf 1148553160883421374) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155303) (lf 83572547584016) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564335817) (lf 963886879764824148) (lf 14564335817) (lf 14564335817)) (node (lf 1925283) (lf 972891874627551240) (lf 1925283) (lf 1925283))) (node (node (lf 118207768879251) (lf 3162407) (lf 118207768879251) (lf 118207768879251)) (node (lf 16308936883) (lf 86871619387416) (lf 16308936883) (lf 16308936883)) (node (lf 14027432137) (lf 108862053597192) (lf 14027432137) (lf 14027432137)) (node (lf 16040943787) (lf 9445831925420820168724) (lf 16040943787) (lf 16040943787))) (node (node (lf 999903581552459918) (lf 3277145) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288719541) (lf 123155906297886) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571270) (lf 792718756635082774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926083956785) (lf 9445831945212029468728) (lf 70926083956785) (lf 70926083956785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 132506789224625) (lf 9076861052532334362712) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 3309929) (lf 1351717) (lf 1351717)) (node (lf 499763) (lf 117659287601196) (lf 499763) (lf 499763)) (node (lf 14564384981) (lf 792724804284579878) (lf 14564384981) (lf 14564384981))) (node (node (lf 9887797121270128132100) (lf 16577798361) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941055082509) (lf 13422362691) (lf 26941055082509) (lf 26941055082509)) (node (lf 1153027620096901296) (lf 7896017198347805163550) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1826975) (lf 1099008061853302892) (lf 1826975) (lf 1826975))) (node (node (lf 114361021636750) (lf 17248821441) (lf 114361021636750) (lf 114361021636750)) (node (lf 62125695688749) (lf 123154966773776) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906480331) (lf 7084360467899201519662) (lf 15906480331) (lf 15906480331)) (node (lf 1892455) (lf 6494001588452941152268) (lf 1892455) (lf 1892455))) (node (node (lf 13745439023113) (lf 3359031) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702322458773) (lf 783718704340123672) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 828747552983023628) (lf 14295916691) (lf 14295916691)) (node (lf 15906480301) (lf 8707800041680603316260) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1409392645) (lf 1675403390463279188) (lf 1409392645) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 3277173) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1400987) (lf 112162266251316) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 1062946279485440048) (lf 778333) (lf 778333))) (node (node (lf 25840603750411) (lf 1108019664322756792) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915728511117) (lf 1080953531370700830) (lf 103915728511117) (lf 103915728511117)) (node (lf 12027664485213765386246) (lf 9371954882630858309662) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 141302345441489) (lf 1152999578522468360) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10182981059645284720644) (lf 3227913) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 106114751783081) (lf 6420241635954756255760) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040730767) (lf 8855401025763917086774) (lf 16040730767) (lf 16040730767)) (node (lf 16040911047) (lf 9445831921022773657612) (lf 16040911047) (lf 16040911047))) (node (node (lf 5972893705) (lf 3408193) (lf 5972893705) (lf 5972893705)) (node (lf 93696104730988573316399126) (lf 8855220865286147522584) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443482325) (lf 698140415144149006) (lf 16443482325) (lf 16443482325)) (node (lf 140203907735727) (lf 9445705834526858215462) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 4764852231) (lf 16443547861) (lf 4764852231) (lf 4764852231)) (node (lf 127005875364007) (lf 3506559) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309039) (lf 117660629778496) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 972886377069330459) (lf 1827027) (lf 1827027))) (node (node (lf 10671480967) (lf 2089087) (lf 10671480967) (lf 10671480967)) (node (lf 25841409253391) (lf 954857689941966892) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166964745) (lf 900818892795478068) (lf 48933166964745) (lf 48933166964745)) (node (lf 942187) (lf 972874282441244680) (lf 942187) (lf 942187))) (node (node (lf 30238650343447) (lf 3326231) (lf 30238650343447) (lf 30238650343447)) (node (lf 7084346957107568115856) (lf 8855256889685120040976) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 62127843418185) (lf 96767426125872) (lf 62127843418185) (lf 62127843418185)) (node (lf 15638241449) (lf 7674674278363839266836) (lf 15638241449) (lf 15638241449))) (node (node (lf 1302683) (lf 3244369) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925142) (lf 9371954879332323426328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 792714901499109396) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856913457) (lf 9445705840024416354352) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 9740205143287027277830) (lf 16577781975) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8560118009301034123428) (lf 92369916723224) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9371810785588483047582) (lf 123159664394326) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810637) (lf 1153035862406725659) (lf 1810637) (lf 1810637))) (node (node (lf 44531361882121) (lf 70927023611969) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403519221903) (lf 6420151563962208682000) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044953874766045382) (lf 6641611587432091074604) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7315726437) (lf 1044953867785797640) (lf 7315726437) (lf 7315726437))) (node (node (lf 100615582834823) (lf 3309863) (lf 100615582834823) (lf 100615582834823)) (node (lf 1482805) (lf 98966247473176) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 118757658394632) (lf 15101206729) (lf 15101206729)) (node (lf 62129722662957) (lf 7969786155846221561878) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 6509813785) (lf 3490139) (lf 6509813785) (lf 6509813785)) (node (lf 106115288719513) (lf 11678318638) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061472918) (lf 1062934734277804054) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 111225898279995991730552880) (lf 9445705852119044259910) (lf 111225898279995991730552880) (lf 111225898279995991730552880))))) (node (node (node (node (lf 1335429) (lf 9445818464107209818288) (lf 9076870070726705397868) (lf 1335429)) (node (lf 10773348923200854310916) (lf 3260781) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 417835) (lf 98967723868206) (lf 417835) (lf 417835)) (node (lf 14564384969) (lf 972868789379727398) (lf 14564384969) (lf 14564384969))) (node (node (lf 95117487743109) (lf 17248985305) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 14362001475) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295867593) (lf 7084369466302363254814) (lf 14295867593) (lf 14295867593)) (node (lf 6510338129) (lf 1099009161364930670) (lf 6510338129) (lf 6510338129))) (node (node (lf 82814444134824463330082835) (lf 3162371) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416605713) (lf 6346391609265000529936) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027432077) (lf 8855256906177794457646) (lf 14027432077) (lf 14027432077)) (node (lf 7047274535) (lf 7674638245168773726220) (lf 7047274535) (lf 7047274535))) (node (node (lf 3825410071) (lf 3522871) (lf 3825410071) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 900812294651969560) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 936825696562053132) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 9445669804630327558180) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 11074117765) (lf 1675403389523623988) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199943) (lf 3277175) (lf 30239724199943) (lf 30239724199943)) (node (lf 4094074925) (lf 131953475846196) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 1153018272033013808) (lf 778315) (lf 778315))) (node (node (lf 9961448981879765196806) (lf 1007731) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 6936768500368374268044) (lf 100066832859171) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430052551) (lf 864785697729937452) (lf 14430052551) (lf 14430052551)) (node (lf 1153045214564942032) (lf 936830091722391560) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 117108257235077) (lf 3522827) (lf 117108257235077) (lf 117108257235077)) (node (lf 132504104607919) (lf 7379472327789397770256) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040845511) (lf 8265060184905422045248) (lf 16040845511) (lf 16040845511)) (node (lf 15503777959) (lf 9445525677347623534606) (lf 15503777959) (lf 15503777959))) (node (node (lf 119307280507029) (lf 3547567) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091735) (lf 7896017195049270280216) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 828747553117241358) (lf 1761367) (lf 1761367)) (node (lf 16040943791) (lf 8560118009296671146032) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 10134610055) (lf 69826975031351) (lf 10134610055) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 734173610343907344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341871) (lf 123158724870216) (lf 8523341871) (lf 8523341871)) (node (lf 1728667) (lf 1062958370958917659) (lf 1728667) (lf 1728667))) (node (node (lf 1187857) (lf 115457138711704186634616894) (lf 1187857) (lf 1187857)) (node (lf 91276186993368266130636814) (lf 1080969474624847936) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729796874249) (lf 864791195288076342) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892581) (lf 1153018270220419080) (lf 1892581) (lf 1892581))) (node (node (lf 47832447049751) (lf 3522847) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497287824) (lf 8855301925681393827856) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 62127843418129) (lf 85221680726024) (lf 62127843418129) (lf 62127843418129)) (node (lf 15638012073) (lf 9445561709443177447444) (lf 15638012073) (lf 15638012073))) (node (node (lf 2080563215) (lf 3391829) (lf 2080563215) (lf 2080563215)) (node (lf 1515577) (lf 95668115193886) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 936833944576983060) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926084186217) (lf 9445624779629170049080) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 80396297311661228071944203) (lf 140204310421687) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1044936280432255140) (lf 1376419) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 70922862534705) (lf 139653010145376) (lf 70922862534705) (lf 70922862534705)) (node (lf 6510338079) (lf 1044953871208480856) (lf 6510338079) (lf 6510338079))) (node (node (lf 3288473609) (lf 17249067233) (lf 3288473609) (lf 3288473609)) (node (lf 131404458746023) (lf 8855121781696298680336) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 8855220876281263800364) (lf 13758980235) (lf 13758980235)) (node (lf 7315693605) (lf 1153049056546455560) (lf 7315693605) (lf 7315693605))) (node (node (lf 118208171532435) (lf 3391789) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638464533) (lf 112160387203096) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206673) (lf 134150821412872) (lf 15101206673) (lf 15101206673)) (node (lf 110016382146554406048989228) (lf 8707800033984021921814) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 4362280977) (lf 3440993) (lf 4362280977) (lf 4362280977)) (node (lf 12416639129) (lf 13423149128) (lf 12416639129) (lf 12416639129)) (node (lf 48934106603593) (lf 747687708499165220) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507192107217) (lf 8560262142076933308496) (lf 132507192107217) (lf 132507192107217)))))) (node (node (node (node (node (lf 155653) (lf 141303419363505) (lf 9076861048134287851600) (lf 155653)) (node (lf 303139) (lf 3162467) (lf 303139) (lf 303139)) (node (lf 12416622761) (lf 95669054717996) (lf 12416622761) (lf 12416622761)) (node (lf 53332287332377) (lf 972867689868099620) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 24740152582155) (lf 17249001717) (lf 24740152582155) (lf 24740152582155)) (node (lf 11611234443) (lf 12080930868) (lf 11611234443) (lf 11611234443)) (node (lf 141300197728433) (lf 1080956280149770270) (lf 141300197728433) (lf 141300197728433)) (node (lf 1843423) (lf 1153040262265569368) (lf 1843423) (lf 1843423))) (node (node (lf 114908697059469) (lf 141304358904001) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781442908838841073806) (lf 98965710602256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124504285802504266) (lf 8855256905078282829868) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15638241445) (lf 1153055653616320520) (lf 15638241445) (lf 15638241445))) (node (node (lf 7895918115861830975622) (lf 3457327) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337380) (lf 139648178307096) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579089) (lf 698136016963354636) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177957) (lf 7674638258362913259556) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1335435) (lf 16577896691) (lf 1335435) (lf 1335435)) (node (lf 99517145063557) (lf 3309935) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548459) (lf 116559910174766) (lf 1548459) (lf 1548459)) (node (lf 14564368585) (lf 1107976778201088038) (lf 14564368585) (lf 14564368585))) (node (node (lf 918813498284261508) (lf 17248887001) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90673421238059478307602444) (lf 16107044931) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 125358554317000) (lf 8855301933377975222302) (lf 125358554317000) (lf 125358554317000)) (node (lf 6510288977) (lf 828739301008310280) (lf 6510288977) (lf 6510288977))) (node (node (lf 7748434236364146507923) (lf 3293443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 774711504548495376) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854109071898132620) (lf 8265060175009817395246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798631) (lf 9076626823570268815372) (lf 7986798631) (lf 7986798631))) (node (node (lf 1677893641) (lf 3359035) (lf 1677893641) (lf 1677893641)) (node (lf 65424767508519) (lf 6641602569237720039448) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368595) (lf 1062934733606715404) (lf 14564368595) (lf 14564368595)) (node (lf 13503584177088541540398) (lf 9076590809066900946982) (lf 13503584177088541540398) (lf 13503584177088541540398)))) (node (node (node (lf 1105927) (lf 16443662517) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 3219847) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548469) (lf 116560447045686) (lf 1548469) (lf 1548469)) (node (lf 1007691) (lf 972878684984377400) (lf 1007691) (lf 1007691))) (node (node (lf 96216999387271) (lf 17248919741) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709976289488437388) (lf 123156577935456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430036103) (lf 810743601713020974) (lf 14430036103) (lf 14430036103)) (node (lf 942181) (lf 1153003976569045000) (lf 942181) (lf 942181))) (node (node (lf 954862087250813074) (lf 3244303) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106114751766673) (lf 6641611572038928285712) (lf 106114751766673) (lf 106114751766673)) (node (lf 999913480043151502) (lf 9371909865326282195008) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1621353597059760200) (lf 9076861011850404134926) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 972878684850667668) (lf 3293511) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135801968418983) (lf 7896071238244798824472) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 1062934733740933134) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372026984762366017710) (lf 8781541988576371720240) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 13356032135) (lf 13798732086115580952630) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289447) (lf 864780748316999696) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114341567) (lf 123158993305676) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 972891879123910736) (lf 6510321741) (lf 6510321741))) (node (node (lf 1140973577) (lf 1153061708850118846) (lf 1140973577) (lf 1140973577)) (node (lf 91277957943849737030778894) (lf 1144037461594194016) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311039013063) (lf 963880282695057480) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990887) (lf 1062950674377408520) (lf 1990887) (lf 1990887))) (node (node (lf 84023517546408279848181766) (lf 3260709) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405331) (lf 8855355968876922372112) (lf 3691405331) (lf 3691405331)) (node (lf 12396644407632368042000) (lf 96767425511432) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906726091) (lf 9445669795834234535956) (lf 15906726091) (lf 15906726091))) (node (node (lf 855771350710796430) (lf 3490135) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1405154423445291032) (lf 112160789856286) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 122609976533143) (lf 1153006726691160084) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926084153425) (lf 9076861034940148318264) (lf 70926084153425) (lf 70926084153425))))) (node (node (node (node (lf 548871) (lf 132507057856689) (lf 8781695132953935151192) (lf 548871)) (node (lf 1368227) (lf 3211625) (lf 1368227) (lf 1368227)) (node (lf 12953526425) (lf 109962706092076) (lf 12953526425) (lf 12953526425)) (node (lf 12691792317210438467608) (lf 1098968479434702884) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 9887652990688889487364) (lf 17249001705) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 12885426211) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1153027620231151800) (lf 8855211861385427648542) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114587351) (lf 1108013062084804712) (lf 17114587351) (lf 17114587351))) (node (node (lf 114358941237388) (lf 2105537) (lf 114358941237388) (lf 114358941237388)) (node (lf 1450033) (lf 112159850332176) (lf 1450033) (lf 1450033)) (node (lf 12249124504285601153036) (lf 9371846803936382615596) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2007269) (lf 9445408582657800060940) (lf 2007269) (lf 2007269))) (node (node (lf 7896026205551422750854) (lf 3244337) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702591025317) (lf 8855148807692109463576) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 747682759690207244) (lf 5839167571) (lf 5839167571)) (node (lf 132507057627309) (lf 9445624768634053771300) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 872488965) (lf 16309182643) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 3457393) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564827) (lf 139649654702126) (lf 1564827) (lf 1564827)) (node (lf 15101272217) (lf 936845489918836784) (lf 15101272217) (lf 15101272217))) (node (node (lf 918828891648401540) (lf 1153056760913527000) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915728511141) (lf 864780749256523806) (lf 103915728511141) (lf 103915728511141)) (node (lf 125358554316932) (lf 8265105202209998159902) (lf 125358554316932) (lf 125358554316932)) (node (lf 123710025179345) (lf 1062926485121237000) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10182981044251920580612) (lf 3547567) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106114751783085) (lf 900812294115098640) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730823) (lf 8265060178308352278580) (lf 16040730823) (lf 16040730823)) (node (lf 15638257863) (lf 9445669791436188024844) (lf 15638257863) (lf 15638257863))) (node (node (lf 48929945329673) (lf 3522875) (lf 48929945329673) (lf 48929945329673)) (node (lf 93694038668630720082395158) (lf 6641611576436974796824) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443449557) (lf 1152998479010947084) (lf 16443449557) (lf 16443449557)) (node (lf 16175194343) (lf 9445624769733565399078) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 4764803079) (lf 16443547861) (lf 4764803079) (lf 4764803079)) (node (lf 127005875314855) (lf 3408255) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592303) (lf 109964048269376) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 1153022670079524920) (lf 1810643) (lf 1810643))) (node (node (lf 11745239183) (lf 140753864720572) (lf 11745239183) (lf 11745239183)) (node (lf 61026184060967) (lf 783720904101576748) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874311) (lf 1008901985317683246) (lf 57729796874311) (lf 57729796874311)) (node (lf 942183) (lf 828759092217905160) (lf 942183) (lf 942183))) (node (node (lf 1237015) (lf 3162391) (lf 1237015) (lf 1237015)) (node (lf 132504104607913) (lf 8855220860888101011472) (lf 132504104607913) (lf 132504104607913)) (node (lf 1071978770662473870) (lf 8855446073854818779212) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15638257865) (lf 6789194534027151147028) (lf 15638257865) (lf 15638257865))) (node (node (lf 1269787) (lf 3457357) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 7822320290746845429784) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 1153006726288506894) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856946225) (lf 8707836077074692112432) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 79791760533807327459983364) (lf 17114783975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 1143993478645571600) (lf 128105521160357) (lf 128105521160357)) (node (lf 12819226783) (lf 123159530176596) (lf 12819226783) (lf 12819226783)) (node (lf 1843421) (lf 1062963871671484496) (lf 1843421) (lf 1843421))) (node (node (lf 44533509398543) (lf 2105473) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318524477583) (lf 5829855753602429288464) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638077641) (lf 1008923975550238806) (lf 15638077641) (lf 15638077641)) (node (lf 1990819) (lf 1044949469739221000) (lf 1990819) (lf 1990819))) (node (node (lf 87421443301511) (lf 3211559) (lf 87421443301511) (lf 87421443301511)) (node (lf 12282388627) (lf 11275534360) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 114354578219016) (lf 15101206733) (lf 15101206733)) (node (lf 1071986469458493610) (lf 7674584207470803320854) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 8191210140077751713934) (lf 3342681) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 101717107974297) (lf 131951999451166) (lf 101717107974297) (lf 101717107974297)) (node (lf 8191327264458147414166) (lf 891797948437413910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111225898279995991999184944) (lf 7969930297422576746566) (lf 111225898279995991999184944) (lf 111225898279995991999184944))))) (node (node (node (node (lf 1106053) (lf 9445818464107210014928) (lf 9445804941206451241048) (lf 1106053)) (node (lf 29140078338053) (lf 3342697) (lf 29140078338053) (lf 29140078338053)) (node (lf 499755) (lf 123156845821996) (lf 499755) (lf 499755)) (node (lf 119311441764505) (lf 828753599156125734) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9887797121270329483268) (lf 16577798329) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 59926672416805) (lf 13690830915) (lf 59926672416805) (lf 59926672416805)) (node (lf 581699) (lf 8264952079822667284510) (lf 581699) (lf 581699)) (node (lf 17114587295) (lf 1108015258624950299) (lf 17114587295) (lf 17114587295))) (node (node (lf 114361021636748) (lf 17248952545) (lf 114361021636748) (lf 114361021636748)) (node (lf 35737416622097) (lf 131951059927056) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758980237) (lf 7379517380278345973806) (lf 13758980237) (lf 13758980237)) (node (lf 7449944167) (lf 9445480640251838119948) (lf 7449944167) (lf 7449944167))) (node (node (lf 31337759301653) (lf 3408183) (lf 31337759301653) (lf 31337759301653)) (node (lf 6936804533563976614036) (lf 810740302104395800) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 891789696731144204) (lf 16309215443) (lf 16309215443)) (node (lf 8855504637150434525356) (lf 8781587017975575740452) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 2483134469) (lf 1675403390463279156) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 3162487) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 855787295240175770) (lf 116560312827956) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761931) (lf 1071953478740197424) (lf 761931) (lf 761931))) (node (node (lf 81604190059559036492267526) (lf 1153056760108089528) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304007577741) (lf 94569275613228) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027736542807803314182) (lf 9372026940224896368670) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9445746397716005191888) (lf 675621309442588680) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 99516071190675) (lf 3260681) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524493969) (lf 6641602564839673528336) (lf 97318524493969) (lf 97318524493969)) (node (lf 16040681671) (lf 9371954895824997842998) (lf 16040681671) (lf 16040681671)) (node (lf 16040911015) (lf 7674512145478718750734) (lf 16040911015) (lf 16040911015))) (node (node (lf 5973155865) (lf 3473729) (lf 5973155865) (lf 5973155865)) (node (lf 101717107957927) (lf 6715425574329711493144) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803989) (lf 738675560569667598) (lf 14832803989) (lf 14832803989)) (node (lf 16175194287) (lf 9076861025044543668262) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 2617434119) (lf 16443547829) (lf 2617434119) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 3539327) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4228309023) (lf 123158187999296) (lf 4228309023) (lf 4228309023)) (node (lf 1827019) (lf 972886381565771846) (lf 1827019) (lf 1827019))) (node (node (lf 11745222791) (lf 70927023792239) (lf 11745222791) (lf 11745222791)) (node (lf 61026049810471) (lf 1080958479508570156) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259986953) (lf 1008905283852566580) (lf 57729259986953) (lf 57729259986953)) (node (lf 876611) (lf 1044931877552914440) (lf 876611) (lf 876611))) (node (node (lf 47832447000599) (lf 3359007) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855301943827497320616) (lf 7379562399781945344016) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 44535388905489) (lf 129752774959212) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175145161) (lf 7969822183543728963604) (lf 16175145161) (lf 16175145161))) (node (node (lf 1269907) (lf 3293521) (lf 1269907) (lf 1269907)) (node (lf 9076626847213796245654) (lf 9372026936926361485336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 792718756500865044) (lf 122610110881991) (lf 122610110881991)) (node (lf 70926084202577) (lf 9076861030542101807152) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 9740205143287027277828) (lf 16577781943) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1044931881915957412) (lf 900809545872900120) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1581121) (lf 131955757547606) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1153035864219058256) (lf 1826911) (lf 1826911))) (node (node (lf 3288473613) (lf 70926084087873) (lf 3288473613) (lf 3288473613)) (node (lf 131403384971431) (lf 6641512492847125954576) (lf 131403384971431) (lf 131403384971431)) (node (lf 5167996939) (lf 6715398563727063498796) (lf 5167996939) (lf 5167996939)) (node (lf 7852597349) (lf 1071975465952673800) (lf 7852597349) (lf 7852597349))) (node (node (lf 118207768879239) (lf 3326247) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339638579237) (lf 100065759117336) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948553) (lf 127553751547912) (lf 16174948553) (lf 16174948553)) (node (lf 62129722466349) (lf 9076590800270807924758) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 4362330129) (lf 3318163) (lf 4362330129) (lf 4362330129)) (node (lf 12953526455) (lf 12080971828) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 1071941933532561430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111225898279994892218925104) (lf 9076861042636729712710) (lf 111225898279994892218925104) (lf 111225898279994892218925104))))) (node (node (node (node (lf 1138823) (lf 9445818464106941382832) (lf 9076897092324469669996) (lf 1138823)) (node (lf 10773348927598900822020) (lf 3342701) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 417819) (lf 100067235512366) (lf 417819) (lf 417819)) (node (lf 119311441666201) (lf 1044926383417786406) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 112709673787525) (lf 17248985273) (lf 112709673787525) (lf 112709673787525)) (node (lf 90671650296583557193433100) (lf 15033172003) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758963845) (lf 8264961087021922041886) (lf 13758963845) (lf 13758963845)) (node (lf 6510321753) (lf 1108016360619688046) (lf 6510321753) (lf 6510321753))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 6420178585559972954128) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323533) (lf 7527136368864564609070) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986864231) (lf 8560081960708442816524) (lf 7986864231) (lf 7986864231))) (node (node (lf 5972893719) (lf 3178809) (lf 5972893719) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 963862689435271192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 972854491231772684) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438291503) (lf 9445705833427346587684) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1155205) (lf 2007283) (lf 1155205) (lf 1155205)) (node (lf 56628540203047) (lf 3309943) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559221) (lf 139650057355316) (lf 12953559221) (lf 12953559221)) (node (lf 1007711) (lf 1153018270221033520) (lf 1007711) (lf 1007711))) (node (node (lf 87420906365067) (lf 1007723) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488486564) (lf 100066833752118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15503794375) (lf 900814494748966956) (lf 15503794375) (lf 15503794375)) (node (lf 1153045214564909264) (lf 972858889278226440) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 117110136316053) (lf 3178765) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849681) (lf 7527046280379342618640) (lf 132503030849681) (lf 132503030849681)) (node (lf 14966907023) (lf 7896161332227578953792) (lf 14966907023) (lf 14966907023)) (node (lf 1908841) (lf 9445561706144642564110) (lf 1908841) (lf 1908841))) (node (node (lf 119309428007063) (lf 3162439) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107859607) (lf 8264952076524132401176) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 891797947900542990) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114718439) (lf 9076626843361478115376) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 11208351879) (lf 13798732086116386390102) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824421) (lf 92369916657680) (lf 97318121824421) (lf 97318121824421)) (node (lf 8523341855) (lf 131954818023496) (lf 8523341855) (lf 8523341855)) (node (lf 1663131) (lf 1062958374113345606) (lf 1663131) (lf 1663131))) (node (node (lf 9346855575561) (lf 115457138711704186097745982) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943850287122169894) (lf 1144019869408149568) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57730333745161) (lf 900819992307105846) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925349) (lf 891813885987192840) (lf 1925349) (lf 1925349))) (node (node (lf 84022336846697872777953286) (lf 3244321) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827363070096) (lf 9371810759746200797200) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 62128917192777) (lf 85222083428360) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855486620552901755048) (lf 7674737328758622568468) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 86441664369572064459407374) (lf 3473749) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35737953558581) (lf 98966650126366) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164807) (lf 972862741596012564) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129722695761) (lf 7969930289725995352120) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 9597722763) (lf 140204310323415) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 11544059948) (lf 1400875) (lf 1400875)) (node (lf 8657575993) (lf 139654083887216) (lf 8657575993) (lf 8657575993)) (node (lf 8523604055) (lf 1062968266563715099) (lf 8523604055) (lf 8523604055))) (node (node (lf 5435957257) (lf 17249067201) (lf 5435957257) (lf 5435957257)) (node (lf 131403384938639) (lf 86871082516496) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 8264952087519248678956) (lf 1925323) (lf 1925323)) (node (lf 7852564517) (lf 1071986461069115400) (lf 7852564517) (lf 7852564517))) (node (node (lf 100615985488007) (lf 3457325) (lf 100615985488007) (lf 100615985488007)) (node (lf 64325255864357) (lf 116558433779736) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948497) (lf 135250333057032) (lf 16174948497) (lf 16174948497)) (node (lf 16175177963) (lf 9445669796933746163734) (lf 16175177963) (lf 16175177963))) (node (node (lf 6509764625) (lf 3473761) (lf 6509764625) (lf 6509764625)) (node (lf 106115288703145) (lf 14362673238) (lf 106115288703145) (lf 106115288703145)) (node (lf 48934106603545) (lf 792723704772952100) (lf 48934106603545) (lf 48934106603545)) (node (lf 132507192107185) (lf 8707836094666878156880) (lf 132507192107185) (lf 132507192107185)))))) (node (node (node (node (node (lf 548869) (lf 132507191877809) (lf 9445804936808404729936) (lf 548869)) (node (lf 319523) (lf 3195235) (lf 319523) (lf 319523)) (node (lf 12416622745) (lf 98967589650476) (lf 12416622745) (lf 12416622745)) (node (lf 53332287234073) (lf 1044925283906158628) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 42334217674763) (lf 16577896681) (lf 42334217674763) (lf 42334217674763)) (node (lf 15772000427) (lf 12080144436) (lf 15772000427) (lf 15772000427)) (node (lf 141300197695665) (lf 1144006674933071902) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114603743) (lf 1062977065811017832) (lf 17114603743) (lf 17114603743))) (node (node (lf 114910844559503) (lf 141304358772929) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715651726) (lf 100065222246416) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249052440094493458444) (lf 8265006130714777223212) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16443613413) (lf 8707502790911056789516) (lf 16443613413) (lf 16443613413))) (node (node (lf 7896026205551489900690) (lf 3506479) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101716973740197) (lf 756691609017630744) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178546321) (lf 698139315498287116) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057823917) (lf 7674674287159932289060) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 1335443) (lf 16443662547) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 3342703) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548443) (lf 117659421818926) (lf 1548443) (lf 1548443)) (node (lf 14564368537) (lf 1153012774474874918) (lf 14564368537) (lf 14564368537))) (node (node (lf 7527046280383705464964) (lf 17248886969) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 17046986878) (lf 97318390292621) (lf 97318390292621)) (node (lf 116561924391044) (lf 9371810767442782191646) (lf 116561924391044) (lf 116561924391044)) (node (lf 8657838169) (lf 936825693675814920) (lf 8657838169) (lf 8657838169))) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678096) (lf 783718703803252752) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027415751) (lf 8855446057362144362542) (lf 14027415751) (lf 14027415751)) (node (lf 6912794663) (lf 9445561705045130936332) (lf 6912794663) (lf 6912794663))) (node (node (lf 3825410069) (lf 3391803) (lf 3825410069) (lf 3825410069)) (node (lf 65424767508503) (lf 7379472332187444281368) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416787) (lf 1071941932861472780) (lf 16443416787) (lf 16443416787)) (node (lf 16175194347) (lf 7305739406784581795878) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1006706695) (lf 2007269) (lf 1006706695) (lf 1006706695)) (node (lf 100617059377319) (lf 3416479) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548461) (lf 123157516910646) (lf 1548461) (lf 1548461)) (node (lf 614427) (lf 1044936279022436408) (lf 614427) (lf 614427))) (node (node (lf 9731956871) (lf 16443613405) (lf 9731956871) (lf 9731956871)) (node (lf 1433647) (lf 131952670957680) (lf 1433647) (lf 1433647)) (node (lf 1035945575462789254) (lf 864786797241565230) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 827459) (lf 936838887815544840) (lf 827459) (lf 827459))) (node (node (lf 7822230218758660702340) (lf 3391763) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607917) (lf 7084333429808762830864) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071971074081079438) (lf 9372026958916594040896) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1621357445551800392) (lf 6789077440436839301140) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 972878684850667668) (lf 3342663) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135801968418967) (lf 8265006119719660945432) (lf 135801968418967) (lf 135801968418967)) (node (lf 103366625961301253300994070) (lf 1071941932995690510) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1974385) (lf 9445624775231123537968) (lf 1974385) (lf 1974385)))) (node (node (node (lf 891803995751956615) (lf 17114783987) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 128105521160359) (lf 900809545336029200) (lf 128105521160359) (lf 128105521160359)) (node (lf 12819292335) (lf 131955086458956) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 972891876976427088) (lf 6241820749) (lf 6241820749))) (node (node (lf 26939175854089) (lf 1153061708849987774) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318524510375) (lf 1144037459110920259) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035271) (lf 1008916278968844360) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892515) (lf 1153022668266995720) (lf 1892515) (lf 1892515))) (node (node (lf 87421443301523) (lf 3309861) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282405043) (lf 8855391997673941401616) (lf 12282405043) (lf 12282405043)) (node (lf 12396716465226405969936) (lf 101165472088072) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906726059) (lf 9445705824631253565460) (lf 15906726059) (lf 15906726059))) (node (node (lf 999886538786652302) (lf 3539287) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1405158271937331224) (lf 116558836432926) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 135804653068439) (lf 738675561106538518) (lf 135804653068439) (lf 135804653068439)) (node (lf 70926084153393) (lf 9445795916415010439224) (lf 70926084153393) (lf 70926084153393))))) (node (node (node (node (lf 155659) (lf 141303419347153) (lf 9445777919608686968920) (lf 155659)) (node (lf 1400995) (lf 3228009) (lf 1400995) (lf 1400995)) (node (lf 12416524441) (lf 112161729380396) (lf 12416524441) (lf 12416524441)) (node (lf 12691792317210304249880) (lf 1107975678689460260) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 9887797105876965343236) (lf 17249001689) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1417261) (lf 12886237248) (lf 1417261) (lf 1417261)) (node (lf 1153027620231151792) (lf 6641611579735509680158) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 14967038111) (lf 1153049058358591592) (lf 14967038111) (lf 14967038111))) (node (node (lf 936845489248256140) (lf 17248952545) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737416622125) (lf 116557896908816) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285802504204) (lf 8265060173910305767468) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16443547813) (lf 7674584201973245181964) (lf 16443547813) (lf 16443547813))) (node (node (lf 1253401) (lf 3309873) (lf 1253401) (lf 1253401)) (node (lf 134702591025301) (lf 9371657641756916432920) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 792718755963994124) (lf 14430150867) (lf 14430150867)) (node (lf 15906676941) (lf 7969930278730879074340) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1409359877) (lf 1108019665060905138) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 3482023) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1466539) (lf 100067638165556) (lf 1466539) (lf 1466539)) (node (lf 14564270233) (lf 972874286937866288) (lf 14564270233) (lf 14564270233))) (node (node (lf 1171471) (lf 1153056760913526968) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 918821190502998046) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630279) (lf 8855401012569777553438) (lf 1630279) (lf 1630279)) (node (lf 141302345490649) (lf 1152998479010824200) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10182981059645284720658) (lf 3178761) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 97318524526737) (lf 1008898685172187152) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027382927) (lf 8265006136212335362102) (lf 14027382927) (lf 14027382927)) (node (lf 15638257831) (lf 9445705820233207054348) (lf 15638257831) (lf 15638257831))) (node (node (lf 48932092846101) (lf 3350935) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104730989123407855654) (lf 7084333434206809341976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368533) (lf 1153006726154289164) (lf 14564368533) (lf 14564368533)) (node (lf 132507192058031) (lf 7969930279830390702118) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1543626759) (lf 16443547829) (lf 1543626759) (lf 1543626759)) (node (lf 127004935774343) (lf 3441023) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592287) (lf 112163071557696) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 1153022668267544632) (lf 1810635) (lf 1810635))) (node (node (lf 10671480971) (lf 140753327849660) (lf 10671480971) (lf 10671480971)) (node (lf 61027123601455) (lf 810742495423397932) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535120453641) (lf 819754099502661684) (lf 44535120453641) (lf 44535120453641)) (node (lf 843843) (lf 891809487940616200) (lf 843843) (lf 843843))) (node (node (lf 17044108140563) (lf 3277079) (lf 17044108140563) (lf 17044108140563)) (node (lf 132503030800529) (lf 7379508356586416799760) (lf 132503030800529) (lf 132503030800529)) (node (lf 1712209) (lf 9371954907919625748556) (lf 1712209) (lf 1712209)) (node (lf 15638257833) (lf 7674638249566820237332) (lf 15638257833) (lf 15638257833))) (node (node (lf 253979) (lf 3490125) (lf 253979) (lf 253979)) (node (lf 7010591510958326464662) (lf 7896107267041817853976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 738675560972320788) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926084202601) (lf 8781623053369664536624) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 9740205138888510980100) (lf 17114783959) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128105521225897) (lf 10939990040) (lf 128105521225897) (lf 128105521225897)) (node (lf 17114325167) (lf 131955623329876) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 1071971070926241872) (lf 14832804045) (lf 14832804045))) (node (node (lf 1140957193) (lf 70927023743073) (lf 1140957193) (lf 1140957193)) (node (lf 131403519221927) (lf 756688309945827344) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638143177) (lf 1080981569588297814) (lf 15638143177) (lf 15638143177)) (node (lf 1089999768121016482) (lf 1062963868517138440) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 100615985504407) (lf 3227943) (lf 100615985504407) (lf 100615985504407)) (node (lf 16308953267) (lf 94568200896536) (lf 16308953267) (lf 16308953267)) (node (lf 16174948557) (lf 114359611817992) (lf 16174948557) (lf 16174948557)) (node (lf 1941613) (lf 6494001593950499291158) (lf 1941613) (lf 1941613))) (node (node (lf 2080579601) (lf 3359067) (lf 2080579601) (lf 2080579601)) (node (lf 12416639157) (lf 139648580960286) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 936833944711200790) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 111225344864161882050265136) (lf 8707800060372300988486) (lf 111225344864161882050265136) (lf 111225344864161882050265136))))) (node (node (node (node (lf 1138821) (lf 9445818464107210014896) (lf 9445831962804215513176) (lf 1138821)) (node (lf 55528894341157) (lf 3195245) (lf 55528894341157) (lf 55528894341157)) (node (lf 516139) (lf 131952938975276) (lf 516139) (lf 516139)) (node (lf 15101272279) (lf 891803996086911014) (lf 15101272279) (lf 15101272279))) (node (node (lf 95117487743115) (lf 16577667257) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926672416781) (lf 14227767363) (lf 59926672416781) (lf 59926672416781)) (node (lf 614467) (lf 8855247890182446678046) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1108015261108060268) (lf 1843297) (lf 1843297))) (node (node (lf 1204243) (lf 17248952513) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 139647641436176) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832771277) (lf 7896026214343152943150) (lf 14832771277) (lf 14832771277)) (node (lf 7986815079) (lf 6789194529629104635916) (lf 7986815079) (lf 7986815079))) (node (node (lf 48929945346069) (lf 3424567) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424759972) (lf 819747501359153176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 891797947766325260) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 9002947946860493013028) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483200005) (lf 1675403390463148084) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 3211639) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575925) (lf 117659824472116) (lf 4362575925) (lf 4362575925)) (node (lf 1007709) (lf 1098975076504469552) (lf 1007709) (lf 1007709))) (node (node (lf 9961376916589078724614) (lf 1153055660596461752) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915460010125) (lf 95668787241006) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821732469624815622) (lf 783720904437121068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764496) (lf 828743699054886920) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117108257235091) (lf 3293449) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849705) (lf 6715389541134645952528) (lf 132503030849705) (lf 132503030849705)) (node (lf 13624729743) (lf 7896107289032050409536) (lf 13624729743) (lf 13624729743)) (node (lf 16577781959) (lf 7674584203072756809742) (lf 16577781959) (lf 16577781959))) (node (node (lf 48932092846089) (lf 3506497) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107957911) (lf 7379508360984463310872) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443416725) (lf 747682759824424974) (lf 16443416725) (lf 16443416725)) (node (lf 17114718443) (lf 7305739412282139934768) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 4764917767) (lf 16443416757) (lf 4764917767) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 10939924496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341879) (lf 131954281152576) (lf 8523341879) (lf 8523341879)) (node (lf 1826971) (lf 1044943972181000219) (lf 1826971) (lf 1826971))) (node (node (lf 11745353871) (lf 115457138711704186634747998) (lf 11745353871) (lf 11745353871)) (node (lf 34637770711055) (lf 819754099167117364) (lf 34637770711055) (lf 34637770711055)) (node (lf 57730333810761) (lf 1080962877890625588) (lf 57730333810761) (lf 57730333810761)) (node (lf 942147) (lf 1071953475719790600) (lf 942147) (lf 942147))) (node (node (lf 30238650327059) (lf 3408159) (lf 30238650327059) (lf 30238650327059)) (node (lf 8855234388183685070992) (lf 7527136352371890192400) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62128917192781) (lf 130852286586990) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175145129) (lf 8560117993903508357140) (lf 16175145129) (lf 16175145129))) (node (node (lf 1269899) (lf 3342673) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651826838) (lf 11275583518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653084887) (lf 792714906532446228) (lf 135804653084887) (lf 135804653084887)) (node (lf 70926084202545) (lf 7674737348549831868472) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 1138699) (lf 16577650871) (lf 1138699) (lf 1138699)) (node (lf 1044936279962468516) (lf 10940039198) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 35738222010417) (lf 139652339056726) (lf 35738222010417) (lf 35738222010417)) (node (lf 6510338135) (lf 1153035862407077968) (lf 6510338135) (lf 6510338135))) (node (node (lf 5435957261) (lf 2105599) (lf 5435957261) (lf 5435957261)) (node (lf 131403384971407) (lf 7084234350616960499728) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679563) (lf 7084333445201925619756) (lf 1679563) (lf 1679563)) (node (lf 7047258149) (lf 1153040260453302280) (lf 7047258149) (lf 7047258149))) (node (node (lf 118209782161559) (lf 3162411) (lf 118209782161559) (lf 118209782161559)) (node (lf 29140480991253) (lf 105563317338136) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 129752774836232) (lf 14027399313) (lf 14027399313)) (node (lf 13429734148749317144652) (lf 9445561710542689075222) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 6509813777) (lf 3375457) (lf 6509813777) (lf 6509813777)) (node (lf 101717107875993) (lf 12215189558) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777753) (lf 1153003976569085974) (lf 1777753) (lf 1777753)) (node (lf 132507192107241) (lf 9445804931310846591046) (lf 132507192107241) (lf 132507192107241))))) (node (node (node (node (lf 1204359) (lf 9445818463007429755056) (lf 9445840980998586548332) (lf 1204359)) (node (lf 99517413531813) (lf 3162479) (lf 99517413531813) (lf 99517413531813)) (node (lf 94905178124558540946620442) (lf 105564793733166) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564384921) (lf 1062940781927301158) (lf 14564384921) (lf 14564384921))) (node (node (lf 112711552868493) (lf 16443580633) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307651620) (lf 15033720928) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295834757) (lf 7822284265248361283614) (lf 14295834757) (lf 14295834757)) (node (lf 6510321745) (lf 1153052356893474926) (lf 6510321745) (lf 6510321745))) (node (node (lf 14161191059) (lf 3195139) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672337) (lf 6641539514444890226704) (lf 62125695672337) (lf 62125695672337)) (node (lf 15906611405) (lf 8265006131814288850990) (lf 15906611405) (lf 15906611405)) (node (lf 7449927751) (lf 9076590794773249785868) (lf 7449927751) (lf 7449927751))) (node (node (lf 31337759301641) (lf 3211577) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002857885867424645268) (lf 1008898685709058072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262711230546) (lf 972862741059141644) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13503584177088541573222) (lf 9076861023945032040484) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 11074183301) (lf 16443662549) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 3342711) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953559213) (lf 105565330604086) (lf 12953559213) (lf 12953559213)) (node (lf 778267) (lf 891813885987192859) (lf 778267) (lf 778267))) (node (node (lf 96216999387275) (lf 17248985325) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707655931444491223180) (lf 105564391891008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512007) (lf 918828893258481708) (lf 13490512007) (lf 13490512007)) (node (lf 1153045214430691536) (lf 1044916484389896200) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 117110136283269) (lf 3195149) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751766697) (lf 8264916043329066860560) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040648847) (lf 8265096213702441074752) (lf 16040648847) (lf 16040648847)) (node (lf 13282160193960349040712) (lf 9445624756539425865742) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 119309428007061) (lf 3211591) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669479) (lf 8855247886883911794712) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 936833944174329870) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773452463) (lf 9445561724836340236336) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 13355835527) (lf 13798732086116386390070) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335525) (lf 774708755769425936) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953575607) (lf 139651399532616) (lf 12953575607) (lf 12953575607)) (node (lf 999920077649821850) (lf 1071965573368102982) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1140973581) (lf 115457101795695841518534718) (lf 1140973581) (lf 1140973581)) (node (lf 91277957880799342247591950) (lf 1144019866924638272) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027399367) (lf 1080963977402253366) (lf 14027399367) (lf 14027399367)) (node (lf 1990885) (lf 936849882931986440) (lf 1990885) (lf 1990885))) (node (node (lf 84023517438318590189256710) (lf 3178789) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 7527172381168909221904) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 85222217662472) (lf 53331750363153) (lf 53331750363153)) (node (lf 1925227) (lf 9445624759837960749076) (lf 1925227) (lf 1925227))) (node (node (lf 105014031999119) (lf 3359063) (lf 105014031999119) (lf 105014031999119)) (node (lf 31339772813337) (lf 100066161770526) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 1044920335634071572) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129722695729) (lf 8560226100085774745656) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 11476787339) (lf 140204310323383) (lf 11476787339) (lf 11476787339)) (node (lf 3154485291) (lf 11543273516) (lf 3154485291) (lf 3154485291)) (node (lf 8657575985) (lf 774711505488019486) (lf 8657575985) (lf 8657575985)) (node (lf 6376054815) (lf 1062968269717995608) (lf 6376054815) (lf 6376054815))) (node (node (lf 44533509398537) (lf 17249067249) (lf 44533509398537) (lf 44533509398537)) (node (lf 131404458745999) (lf 11275468816) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663115) (lf 8855247897879028072492) (lf 1663115) (lf 1663115)) (node (lf 15906709733) (lf 1108015258624950280) (lf 15906709733) (lf 15906709733))) (node (node (lf 118208171532423) (lf 3506477) (lf 118208171532423) (lf 118208171532423)) (node (lf 64325255864341) (lf 117657945423896) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724066449) (lf 140746078511112) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507057873069) (lf 9445705825730765193238) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6510092313) (lf 3490145) (lf 6510092313) (lf 6510092313)) (node (lf 106115288703129) (lf 15033761888) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348809) (lf 828752501791981604) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419363561) (lf 9002983999846767853648) (lf 141303419363561) (lf 141303419363561)))))))
set_option maxRecDepth 524288 in
private def p39671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf427b80491e923c3c32f819301e2147c0358f9312721f7c37989af142a1d028dfc6f10e1a1c247cb8f930fbe1d044118a0d148a28c441a51bd806200b478751bb892a12dc0af919d13852f3e0d085bf179d46e639185c3096d46de8c4804d142601c41ebc9f5126d0f561ea842907ad46d602781db02bd43ce10290f2a347081c8d151b3840e0e9412191190e8d46c64b791af947225128d6c6e52357176c26351a9803200540c151a7802a06128d2c2070482448c03851a38e36015412151a1840e04640ca83a30486058c8cfc971233b288c4a7439f8af643d21cdc39f08460e6a8cdc68b097617aa835c06520d546660b8868f0bdd465e2bc91958d0a1aea51bc6d910ba281c5228a36a3271a443d888e2a0e711bc839418b8c9611ac47341878316007c0c350c190e243028c8c4f70a89463e08e8140a31b19a431086b6a317243c35d497d945e25f28c4c7190e89461e4428f9aa30b09fc17051838e2208da8c0c5a90cbd45fe39a917d8ec61f128bdc07d0145033e0678028a2f311a4236825aa2ef119c1e751758dda00a28b9c6db0dba1f125c7c8ef171d40de17088b9206d45c60448c64a2c726bc50a497ba2c625ea8b7c745123a282a7d5c7190e363eaa10dc205006a0a6c10d516d88c645628b5c405072d45a603e80d8a2cf1a2c32f516580fa00a28b1ca471499414e0e990530cbd4586106915f8e72096a8aec40b092107a634981e8a2b3437c8ac46bf884a10ac19f848e8d7b1afc32586bc935b295420f89bb1359456e1d88a41949e265e5208996a2b32e040f78bea83d711b40f551578b3a2ee28aac40b0911437686e820103fa2dda8a9d15303f607d45b5515396ee07bc5f0515180fa02928a7c1d7014945362c8882ea29729145185149841e0a14014514791c21f128a2d137222201ca8a1c04d222945061d28242a27f1184244513d809a00c488a513b925e247648e89bd226d44e63939137892a12d289ac0410b7144ce32b8544a2632594519ca23146544be1b38434a25b109c21982baa25701040a15129841a1cd43775127840e06641d5806b224b090c891d039125d174e09185d30b3144862a0865ea23f01bc4b0c961148a24c24c6ca39131944763a1911b8482446681c8a0a93ab27d44ea5117948626224e8d10513a1445624a84b5222701bc888c9bd221f290c497510d8dde20a432f510b865e0cac57f5109808212aa883c44d0901441652189bca20700240485101840a086a87fcc4d17c607c45bc50fd81de03f407d8f1a9e8f06940cc81b11e8d43ee0ed8b18a1f3017487bc0650a8943d634286b6904f209c32f50f386f61bdc01b821ca1e30f94877c96b14862672876c857119943ae08e8142815b1a5423888e8815302a400b80aca07f11a481f50e988ca219c48188e6a1cf214c42186ee8c6b074c0f4450f919e1d8c0a545098a1218d428750e58cc6180c35550e38ce2212446850e188ca23a286fc1fd03ee2daa86ecb8103f6315286dc673119d124e27e86910f6e23a4215876c8297233446788250e0e1bba0a2c1450032052a248c4930842124286cc041094d24860098921123d435e43388e70ca620ba86ad02b13ed41861969060a1a711bc47550d18e061292867c70504c21d72866c20d077a099c12c50cb80ea182c4f58934a1931f4c863c7150e8d431637b821aa187083413183bd04b1430623588e4a17f176426350bd8b4e16cc32f50bb841a1cbc1328256a1731c543e78746924726744d0891d124628d450890b790c61b143a250b586de10d2859c66f0a4942c627390af8e5a131a856c041028d42ae02090a98b6e051a853d089133d42961bf8f96a147290c50550998016000484c83e4a1430a3c1ac509f823a062284eca231341426e105804300514266098908f133d425e2cd860aa12b1c2428f84a4a1271c2428f84aca12319bc32f508f948a252250fca43143d42366e3865ea1171c4402184a8a07b204c81e5089948a2582843c5bb0c1542161ee8b9492d3176c27284c6924f249c4b4408183ae0202173c2eb05ce10d24f5ca2313d5420e297852d060d41e6011818c92ab41e44aa508184b61cd439c88eaa0ff1ce412c507d841a096a83dc11d030541e652589f6a0ef04dc09d8028a0eb088415d41eb8d26074c06b81eaa0e71a443e188e8a0e3083439d825a928328e44a0506f8882123a836c62f0395252e511894a943328e450c506b8e7609624efca4b13bd2796523897a93c728044f249299252278a834c9e514022662833c3330915419621f9058a0c7102c3ad88b494931fc4516ca49149628a2495c92b1459418621f8488a0bf1024244505d87fe40a282dc20f042210d282cc2830581412e8258b630636342a82bc42506054116223879311a125de2259044850324744bb8280a0ab087c22182baa0a7048c0f44a6794ce00a2828c58d0b91413e1b3904d8506110c21a504b863a0c8459d50498b32197a823cb7903f62c2a822c3610761410e1fb81c8a08304f40e5503f83a605bc0f4503d84de0d6a81dc70d095540e6521896a93732954240892d925a26e2502c91d140a1b6281bc8dd206b29444c2ca2f130926065258980a0670474014503183a607aa817c58f0b7140b6525895492b328044ac502b949629221fec3fd205310f4244502788860af2812c76d0866197a811c4fd0a85) (ReplayFast.packedGroup 6 0x1cb410690cd04ce3db412c81a10b820fec5ce84bb173548be41a8f8f0dfe06dc0398939126e26bc4fa89ed12e648bc7c18207009649047cb8887246a3e62920c72d247f138c843c4c7245a421a917c8351f1e06dc0398939135e27b439686ff041a48bc12c875b098e16ec305860d245a3e5c44c86a71f3548b62cd922ca47348e41f3522f906a3e3c0db8073126e27d44d1872d0dfe0e841f3922f247248f6271875ca47711f47cd523984ca11e47c2522b841a06dc039893713ea263c39686ff111a48ac8af8f9b04b20b1c132875b1f0a131c23d8869064e1bbc3eb87631f2948de7ca853f1e6d48d63929140a42f1d8c3ca407380e6000403a5213877e0962902cf911f1601349028f83242e3e3c8f088952425488e2dd85bf1eda48460dc909ea40b3e2c2f98f91041a1cbc9028f871156433413388951f1e3db412c8f990be206842e19208a40b1cbc1068f8b009a1bfc9118f8f036e01cc49c8937135e27d44e3898f24023e6444688871f36481412c825b04ca1d5c3ad82c71f0a11ec1918327051e1f5c7ca87630f2a19cc46684412421488e7c5921b1126488a902d2011f321254902523388f20f9a917c809101a3e6c23d8f84a2131c9c8a14865a4363e3a2f9cf910be620d47c788651f06012c9178f87246224c45228a31112a22847cc8f97104620cc2cd859d22123d22918c72d1c0601cc03781a1035a00ac8de8f6d1e92138c38184ab0952131c2c785b50a2a179432f522f809620d47c7872d036e01cc4988937148a27d45188973134648bc90ec3a3074a3db47cc85e9243948be103824307ca1b343928f99110e3e5c1bf88331e92166c884c4e30e064422865c5e91ed9219641a8f8f0e5a08344328f87219a099c7b68259009206841d083bf00e63e6449c85c1135e27b451f860d10c2229c1fd83f51f3623cc5cc4865841a3e4c41a8f8f0e5a06dc432906b20e209941638f850ea61d6c26385bb219600040158073127212ac4d7859b13da182a865c1b700ea432c49b859b13ea263c90f8f9b11323e5c916c59d22123d225e8c4fd0ed9219641a8f8f036e1cb44328f6d09c6131c0bb8b9b15f209943ab8f8517a21f347ca853f022521961d088351f1e06dc0248073127224dc49789af13ea290c4f689a3129a0f9c9158f990b8218340fc816490c321943668860a4571cb443b921d89c6131a41ac72d09d2131c2ed85d91eda3e64024921d127224dc49789af13ea290c51f8973129a20d47c182070e4a0eac12148358e5a13a426385d91f32176c7b6820d106a0e841d3906b04ce3e1a41ac83511563e1a41ac72d09d2131c2ed8f6d009217647cc85bb033e059441a88630e3a3e5429f922983b63cda41ac823113e3e5a2f9cf931f223e2c41a85f2a44f486c8a1522580824862911cf990e46450a910c2070e4e090a901c72f219920d6026921b00de24dc4fa898f127226bc51f89c7126229145188495242e3e0c39788931f321c8c8dc8f6d219a3e1c91083a1114a227c7cd8f971046217c419883511aa166c1b9837f1f2a3d248ff811d03763e140a3847b0fc200e49018328a443485c7c1872f009a486c0378939135e271c24a88931f3246e47b690cd1f0e083412c825b04ca0b1c7c2804d243601bc49b89f5131e487c4528f9aa43f1f8423d8326a42f013490b921b805600bc90d521d80e601bc0c9802b24373d242d78703243313bc2555125840e067c1d1912500e5485e906806ea41f0b2c1205205879a48147b645f39f263e2c7c785f31f0601340d9920ea3c33e2c7c7804d1f3248044de8a43125e478290ac9c523de0902909cf87036e483a908cf9b1f1e1af4353847d1a71483e039920d9272482e4d789c7227117ce7c78f8b041a1cbc2f98267219a09647b683bf0b7e06842f8920987f62e722f9c72f041a3e3c7c5804d1f0e06dc0398939126e26bc4fa89c7131e48047cc92091eda0f3412c825b04ca0b1c7c284790be60c9c08987cd05fa3e52904cf8b1f1e481e24a92058b7e12ca901c2971e1d480624a87230b7a12da2f9c72f041a0f3412c85f3111a1d5c7cd87e116c547fe17790baa2df0bbc12b4fab9f5645bc76351fd86e60f928b7c0e509aa3cdc02f8f8a9f573b1c02280e51e6e017402f8fab22de3e2a8fdc4710d2a18d28fcca130e8947de1d1837f21e2468a8e5c015239547d62d684aaa3e71c6c1d191a32232479a8f8c5af028516c62d8838f028d467e103819b074605748cf8242a3df27d44b951e3938a478c39f51ed8dd21f128f4c015003a1bcc8f451eba3ce47a67c980a7856a148c05351e78de61d128f2c0611f06018c7c587271d8e134c02d8f37008a06cc0729144a3c727d450951e1836601ca8efc0db005e3d2408e91bd0056380c07d80e51f0a3cdc03e80290422083c8ee843503be0bc48b451dd856645ea8edc2cd04814766103871b0db117ce3ad84f28be317c432985f2a3af18548eac58f0bdd474e41291cd8e1a1bba36bca35239a3e5c36b84c909ba3e3c8e5c5ad20751b5e0248a35239a3e5c4de894d0e2e472c43186c50dae1d148dc8a131f1627d449b870d239e06840c98f8f1e92474627085af0955473e0248163000a01c28e6c7171046218c8e5c5bb0b8617047c58f8f239301948e3c73b238b138426351c3833201c28e0c3ab234546fe70191bf09561294763802b0082)) (q (ReplayFast.packedGroup 6 0x167430551b5840e483a391c0fb00e50ba67c38f8b008a3b1c3918f8f05d23e0c41a8f6d23ca3e3a41ac5bf24710ba67c38ec71f161c8c022806100ba3db479b80e51f163e3c2df8ec7036e20d47cc888d1f360ba400291b50d4e254c924860c85d316fc0db806d127226bc4f682e88e473e1c022872300c23e0c90d81b122f91c8e7c38495008a3db4449889f1f323e5c39185c3074e46e4411920ca4f71bfc93cc7630fee1e5293bc939135e271c259c495096548e624a923896333db479b81db1c063e14089847916322cac23181e4906b0e9c41a5275874648822f9c5f31d8d482e02c920b244149ce106906aa4e346c405c524d8e4a48d44118863249a25d2937c87707a9496e7a48f871f2e0e6c1bf8af4a417482c4ba52398e4e0e8c91c5249935e27b291cd239096d490e7a48f871f2e0e6c1bf8bb6928b014c24a85bf03b612dc8dd89c1001e28e44a280b4a46302e48d789c0a43b196432a85eaa22f45a479b4a3d84820c9c432d11712d51d7e521894c8be73e4470185f30ebe1bc451e872d10ca49a47c388ab11423e3c7cb81ad243a3d24787804109c612ac06e84c70b6a16a479b868b0a6e197a90ec6f924563e4a432ca3d0e5a1d7c378921d11423e5c37c8f9309c648ac78780f11f0a09bc432521d9f0e28f4930872d0ebe1b2436080e501f63cdc7c2923124b23e0c038893713ea25cc90e8242a4831b2436091418746090a51eca3d22823e1c4559242a28306c451ecf8b009a496c7c79141114e22547cd8a3d1f3145067c591411e1e46f492451419f0e496c7c78f8b009a1d7c9208f6d01f6477c8a052418de21b1c36085bf248212dc7cc89bd110e290c7cb89e90df2182c7c9859b007a49b629184aca4b73e2c3af86f12436227c7cb86f91f2613bc9138f0f249303c48a0d1411f09489e01e9226a4831b1c36286c10b8646e41d3920d938a49244315141809a01c490689391f0626bc4e39140a41b01348bed20d00e128f690085bd137a290c4f482e8937f13dc2a44865901a1d723afc865246245f47c388ab114e22544508f8f1f363e647cb88230ebe3e2c0d9926100e224e44d789ed24811d7e24a92010b7a1c8c4df89c5148a27d45038973147a217446988d51f2a1ca48ff88031f06081c12086d9058e1d7c3e252318096011c92d8f82a2fb45f47c5926124d201c449b89f512e649b47cc923524623e0a91ac207246949b649c89af13da224c4438f8f1f2e49063819240a2fb49bc432804d24da3e649188f83074a48844ba896b135e290c4e3892f079645f47c7526d91263e3c0db926d0e560134106825907420f348a08f6d137a270c2df8a43144624bc4a791cea4df21943a9875b0e9e09947c18207009649bc7c59269098e432c9308071127224dc4d789f513da25cc12187251f32224c4438f8f24823e5a930d2612379432e1d283a321963e62937c86504ca49b67c1804b241a44e44e289f512e648841d283a31f323db44498f8f036e49ae8ef8070a4d3067c0db8f6d24be3e3a0f4c1e922d1499e7a492658232058a931c0ef1e1d497e396925ea4c31cb4701802b005e3d2438184e3095212ac2908515098e16a48b3525f89d246aa92ec703007a138c25484ab0a4200a42c9865ea4b73cdc92cc2ed2175495e3738028a4ab12541d591b9247348848f789c4a463219485d82ed01ca3cda915c6ff007a138c913c5230951478629085150cbd45f690d81b100e142fe39584e9217d45068ff8f95210f1c7c89b486581f63e122f9cf9110ca17ca5e6c1b305d31a9c30642a985d20aa403f828c90cb1b2436286c122823e4c9158f99179a3e0c02588651f0e22ac4538f8f23c23e6c3969231127224dc4d789f509c628fc4b984c7048216ec163885d11a623547ca87f722f9219602583a5048625ac521892f00e601bc0db8864979b48ac37890871f0e099c5e650878e5e083491591411f260f6c9138f8b24aa3e3c0db8073127224dc4d789f513da28fc4d1898f210e1d543ab84c7173609640bb81c8a10f1cbc7cc86f1210e3e14132923ca10f1cbc10686f10d8a1b0491c83a104b2096c3ad82c7098e421c2dd8f970c1a217444c8f9b08f623bc19352398e5e1bc491c923ca4ab380c27484c70d16173c30990d1212a494e289865ea44f48ac7cc92271f1e06dc1e5923fa22201ca915c6f10e56224c44a88871f1e3e1c7cb81b700e624e44d789ed245648fc7c5522b91263e3c44a8f87036e01cc36091411f2648ac7c1804b227548ae4498f8f112a3e1c0db8073127226bc4e3922b1f16013489b525190ce1bba8a0c6c90d8a1b0437c8f97113e221c45088991f1e3e647c38f9b036e01cc49c8937135e27d44e38a3f12e6263c1e58f8b09c649447c1804b22814946106872f098e16ec43183a120e209641638265243e3e121e5c04d24010f161e283cb0869493e3609142a44f1b049134bcd91423e5c4558f8f1f3208343978259219a0e841fd8f6d034220d47c584e3098e48b434591d5179920d60d08723106949364d78a3ea497291450386d8a49327d451e5247841a0962922cbd10ddd490e0d98f8e906b013424a85bf096e26f44e18a43144624bc4a78834a45f06947a4520583323db241ac06d000a058a2f9cf910be61bfc90288351f1e48bc7c388a11f2e490c7c1804b246224e44d789ed03664902921c8951f32) (q (ReplayFast.packedGroup 6 0x288c4b88242832f04640cb8162a343448c03550cd9f221c0c2a582450992380c866513580c6497a866c0e701e23cdc7878537007a197c6a3c5210951336629e865e9747018c2f484c6973f3e0c76382e91f22152c3968065041a099c12c83bf048a1324263868b219a3db412b88ab114e0fec1fa8f8f0bde3e6c83981a10c9a2e8c5cc86b511e62e7a5ddc05523412d9e33785b895f743bc1f34a21859a48da419c00f01710ba61748f831f0e152c12284c91f223b1c0258a21002a018c7b683a3033e2bec7cc872516ce3e3c2e0883323423e5c7a48703176b16dc2554b67809648d44b58a43133a0f9c452923a95f7288401080151f22152c39682450992380c38184ab095219bc57d85dd0bc621a432f84f90ddd2bee2a58a21002a3e44763824511263e3c38184c9095612a433788871f2e22347cd8f8700c63db40cf82e91f060e8c70184f715f614ec35a865f0b523d241cd81c706fe2ef42ff8bba95f7012c1038f950e42090c4b58a43133a11f41f34a219d8e0ba47c18f871f22152c39682450992380c26392690b76432c3458a211f2e20cc7cc90bf0bd2177443b870314623d241cd81c706fe2ed2518c041095612a42da8cd894433e1c1748f830a963e4439682450992131c86585bb1d8e4984934804b113e226438088871f1e3e6c7cc923512ea25ac4d78a4313da28fc497899d10c201ac1f388d511e63e54304853f0b363cdc25580dd007a3c3a419c04b24990ba69248f8f0a963e4439682450992019426385bb041a3e1c763926924c21c0c1748f97245a28847cc882315f647fc29f85351f0a3cdc02380e700d624c449c892f148a26bc5218a31147e250c5b380b9058e096c1d088630d8220ca5b3c54b048a13247c8872d00ca131c345820d1c0601dc03c928695f728847cc8ec705d23e4492482450e06152c264872d00ca131c3458f8715f60e9c7b685df226a3e442a58f8724923b1c1748a2115f60e8493982651f0a1cb412284c900ca131c7cc83a71eda177c345820d04b61d5c7ca8f8f0e063e5c91692691c0614dc06880cd0cbe497478780f11a8e42549218b669a8f3b1c7c28f0f01e216d40e5925a95f73e647ca871d1f2e208c7c882450e06152c03292690e5a132426385bb10c628fc4d7895315f6163c2ef84ab1eda0104024926695f73e647ca871d0a963e4439682450992019426385bb1f2e208c4318a3514862674381868b226a3e442a5806524d249649198f8494433e4492482451d8e1c0c2a580651f0e49a4264872d098e1a2c1068e030bd222342ee886910ee3e6c377927304b613f4145875704ca1eec2a4865f0eda3e147ca80cd245642543eb8f0f0b6a03c40e38afa85d33e4412287030a9601949308f8724d2132439684c70d1608347018899110e3e6c7cc8a2123fe14fc29a8f851e6e011c07382e900d60e841d3893704b63db44fa82c70f76177c4c791290cbe487c41f90951f2528867c888871f3222647cd82450e06152c0328f8709921cb4263868b1f2a238c46a8a21074249cc3ab82651f0a11ec3eb84911a8d4a1e92e8f0e9443235438e8f910a960194934872d048a132426385bb10c228ec51a8a23148628844ce92851f0a099485d875d058e1f1c3d2528588f60f9a924cf911f0e229444f8ec71f22152c03290bf1f32497c7b683a71f2e208c7cd872d048a132426385bb24d201241748f950e3a218c51f89af179a254c93342e99f22152c032926124d247fc29f8f851e6e11ec07382e8a26b152432784f7095244d486842e980d60ba41f3454b9d8e152c02280151f1609142648f9109a63e3c4558893113e1c0c5e684ab1f0e3e647cb8f490736189c30981ab06fe486c5dd8f830b8601847b6521b83560dfc9424a17948a285a2a5cf8b048a3e442a588ab2435152e7c582450a96486e7c784d31d8d336627b865e8a973e2c7c88893114a227c66c8ec68a8f151c32a854a99b33e5c7cd8f991f0e09142648f91009a486c3818bcd1e920e6c0d5837f24923e149428cd91f054a161d290f1246933667cd8f991f2247fc85d82651f2a0bac46a88e519b149260d5847b07d2267c4d08a45144625244b88935246a01ac7c180e701e2083479b92491e1d4a0e05c92819486250a93fc865064928f61038a3ca4fb25d44d78a26979b1c0c5e65249807a01f425580290b3616b408b90a50261490e3e68f92a44b076c05d520f801e05728f7c479064d2f362d79224934b292c4d2841e85d30ba44d045f3929e0ba65118934848b3e442f9804505d20194031805f1f063db47638f37040e2f34455889511423e3c7cc8f9703420eac39285c11046218c51d8a3f144626bc4b8893512a609140b18165000a02c40364bcd80ca3e0c103805f1e6e3b1c0318f6d008a3e1c0cf83a3179a08fc4b58a43125e03940394bcd80c601947c18ec71f0e011402f8f371eda067c8f78bcd0e4a3e64443920f074625147c287211f2a200c3968021058e490c4388867097e1cb466e87b70ea61bba921c0151c061f1436e84fd097e14ec91cc4a9095619bc8c0520f9f2e3b1c7b68f87033e3d240e3839b06fe490c3ad8b94a3df486c44980711f3224dc8f79234979b03948924945840e039c1658073224608fa0cec19d12890ba67c885f305d23e2c76388ab114e22547c78f9b1f320f2c2de89bd148627a45e6520d835a) (ReplayFast.packedGroup 6 0x42b47b683bd096a26bc49c92111e9200bc0d680fb00e9443e01781ad00e112d625a8244a15b091426e81a10e4624e44d784b5942a12d4852cf990e2e427e3a287470dea1f9c7cb86d7913a3e6a25aca15048a222c4488f971f361bd43f38748878b051c1228ec701761374186873d1f0e09ec0db84b500820f147b68063023a1b5c02580471f063cdc106873b04ae034606880288daf047403182450dae3e6438b909f1f060e948d989450fa648da84fc041041a1cec12b8029058e01dc06887231e6e24bc07392828daf018c9098f830dae2c6693580728daf091449c8937135e27d450a897321922e7c91b43c5808206dc12284dd16323e0c106906b078a0e847cc8723221e1b5a58cc049048a1374462c71b01f644921e2c737048a380c106906b00ca095c1d08723127224dc4d789f5142a268c86488c3250a3e543608f9b05ea1d241e287df118a3e4a461c24521921d147ca86f50f76474c7cb44b5848a1cf405d8ec71f0e06dc186827b028e13747a484b500c6230c02580471f063cdc106906b0e76095c17e83a11f2a43245088a23134248ca461c063005e09147018071127224dc4d789f5142a25cc4d190c91f2a1ccc29f8f37173e3e0c106906b04ae0e841e483c305ea4a141f284351f360dfc4618f96896b3b1c7a4802f048a1cf405d85f71f0e06dc186827b028e13747b681c7009229cc5ce80710b8224e449b8f99135e27d450a89731346432491d8f950a7e3cdc07384b51f061c6c89244b58e6e41ac12b83a10f760f948e990a4828f091476380bb09ba17dc186873d1f1613cc24a8719009a051c58c8275096a091426e8ce50b7a3e642df8f6d078247949114b19809a091438c849509ba2c6425acf49035a12d258cc24509ba2c645e78f6d00c20ef484f4b19809a091438c849509ba063c0dc854b1eda2b062df84b6828f3b1c7c5804d048a1c6405d85f70e7a13cc26e830d1f0e09ec0db8ce50b7e16f47b68f99028e3d2401791b700e21bd449c8f97135e221450a91c4828f3b1c12280bb09ba2b04186811d01f62cb4089811500b600e48b240bb9d8e09147c780bb028e2c644548897114648147cd8f991f2e1f9c38b86f510461d045058a4312d628d491d90ad09c2131c2dd85db10c63db41d083ab24e63e0a856c73b0e663e0c7ca8cdf840e476a58cc1471f1e02ec76382451f0e2c642dd861b0baa17642ed85cf0c3e184c7cc8f6d0e2e01240cf83a714e62e5c93780650e76095c23391bf07a60dcc1b690ad1e9204641bf81631f2e254444d89f51f36268c9424b199f0e3b1c0d88f87028e3e3c05d8ec716323d242708f8723ee48b466f924380c6131a916c245061a1cf439b873b0e663e647c18f950096486c3e98f9724862e828fbcf87048a18bc9168cdf9f0e0914186873d1eda487c26387370e761ccc7cc83d51f063e541d391f70fa63e5c66f924391362072893c733098d2c660a38f8f1632138470185af0082436425586310dbe1b6c824c66b098e007c27b868520912c660a38f8f01763b1c18686270c5e06ec7b6804901f6449c58c802b00be131c36d84aaa24f03ec035893713ea25cc91d84c70e261cdc39d8f99224e3e0a91dc24500ca017c7c18b9f1e6d48b603184c70e261cec39980fb08f23e0c7ca804b059a1f4c51e521f848a01948e58f8323ee3e5a902c04b240a08347c15213841a0f348355205809601247c18f6d21a70ef48354b9f8e3646d20a9c0390051051e7c78ec7048a3e2c26a804d173e228c7cb8943142627d449b90cd009a125444b8f99048a13544518f971286282c52189bd23723db438c84b70b76284c4fa893702a625ac08e85af0082051c1f790d303123e0c02d91b51e6d47163a387e71f352e7e7638f8703622e7a8b1c89b1f352e7e7638b9f1f15250e37a918885f31ce49094153831e091426a872281773b1c122830d0e7a09d413d88a9112e228c1fc840f1f363e647cb87e70e2e1bd441187411416284c52189f5128626f451a893721a63e2c032873b20e20b1c17c84c9098e16ec2ed885d10c63db446a80491f2a14fc79b80e7017602e40a9800300d50be603290710e7609147cc87170dea3e6c3f38741142627d449b82f9238a176c90242f9848a3e6c3f38f99061a1cf403980e71e6e0be417e8f9511ca207446a8bd4a1a7091438b849509aa013425b91b90b763db40308189023a43367a4802f034a01c27c8d10f12852e7e026824509aa1c6424a84b58a9612d2565c93922c61d0a51bd16312711f0e3e190d28a97091426a89bd05d3290c4978722848b3b1c1748f91112a152c12284c90e5a487c7b68063114e1c0c916875d2326131c2dd88a11f2e3e644118b9f0e4a3e6c10390cd1f0a200c4068f951f261d8446a86f9159628da866cf9105d222ac7c78e03048a13242a5872d243e3db403184c70bbe1a2c3818a311e9206b49308b9f009616ec4508f97112a3e644118725114e3e6c866806b127224dc4d789f5147e25cc42e91b511aa48da916cf9105d222ac7c78e03048a13242a5872d243e3db403184c70bbe1a2c3818a311e9206b44508f97245a49845cf804b0b7622547cc88230e4a229c7cd875704de103c2058f85219a01ac49c89af13da28fc304885d11e623bc5e4521f85d23e444508f97112a3e644118b9f0e4a22ac7c7820700aa17041d588631476)))) (q (q (ReplayFast.packedGroup 6 0x48d41d291b312ea25ac3e389af14862854497899d23ce01c403983e71f2646f406d91ba9343268450989f5126e2c624d0cf8f048a1d1469186f51f2e22147cd86bd0d4e2b1242fc835219a018c1e28f8f1d8e3e1c0db8245041a461c7cc871710be011c79b853f1f2a26847a4811d008200a48ed807d14263c3c84cc9f501de24dc03949a1a19a20d439d8063041a01d47c28ec710be011c79b82ed04b60e8429f8f950a6e14f412291871f321c5c1e28f8f1f0e06dc701909923b628445098a2313ea268449b83e500e60dfc0778f971e1e1c348e4803d23bf148425651db848a1d148f390b90dea3e4c7cd88bf1f2d4266701859b21320dfc85e8f9690bf0f148668f8f1d8e3e1c0db8a21048a461c7cc8717106a4334031873b00ea3e1449c89af142a28fc3a291e70e8e1b1437a8f930f8e3e5c42f8f952172473e45f8f9a90bf0834177876304b61f141d088d310bd4726413865f237f048c2cc5187848a0f1441a90cd00c61cec1068f8f1d8e3e1c0db80751f0a42b48f482ed1f2a3cdc38a8047230e2c62866c3c51f1e3b1c7c381b7048a01d47c2873d1eda01244618f99219a3e0c13b871b224a0e8c3b391f301b625d44b58f93135e290c50a892f133a1d1c03883e70f8e46f48ddc475056a0d72461c5c1118543361e2883500ca1cec7638f6d00923e3c7c381b7219a01c40399181a37a036c10680751f0a3b1c70180e51e6e0bb48b4917903d1433612283c5106a019439d820d1f1e3b1c7c381b700ea3e147018939126e26bc4fa8a15134646048c386c10e2a1d247ca87c705de14ec29a915f074243341f287c506e61d8c7c987db1f3622147cb837f1e92427c0a25187927226bc50a8d22a3030f140e450cd848a21ec47087b71f3644a43ed87091f25427e2da91809a4709143a291e70dea3e4c7cb91d30ec63e5485c9186906b0f147c78ec71f0e06dc7c5804d106a3db42f98a2180e201cc8ef80e500b63cda41acec71f1601341e282450e7a13cc7c781b700ea3e1441a85bf1f06288469182ed237d0f1603a8f851d8e09141e2909f0b7617642ed8f991eda230c7c39117028e26bc49c89532199445e1d083ab1f06098c93950cd8332473a461c3a7033e051c4d788c2828f1c5c0a3509f878a01d47c28ec7222e427c025920504c63e0a84fd117078a3b1c12291c91eda46ec84f8f990e2e4334031824524220e841de8f83040e484c121509fa3760f148e48f6d00c6445c76387370782476c84f51bb878a47247b68063222e06f41228939126e46ec4d789f51f0628544b982070e36090c1d0818900321d1427086f10dea47d47cb51c9a22e091490a8f830e3647247cc91c1242725d44d78a150e8a1bd44518f96a3933b1c8e483c50e6e484a90acec723920f1439d92138332427a8e4d117048a24dc4fa897323763e0c8e088971f3146ee8e483c4a22f0f1476391bb048a3e1c9098f990e2e0f1488b873b0e663e0c7ca923523661f3c4ba8f9b135e28543a286f511363e5a909c0751f0a3b1c909804b0092011c7c18f6d1e6e0bb48565213878a1cdc88bd1171d8e06c484fc3c500ea3e14763824500e601c406d91bd09c2427c2635117878a3b1c88b91bb808a012c9095117878a24dc4fa8973222e018c8dd8f99246a484e2708f8324131cec26351bb8e6e13845d15141840e090a88bc93713ea25cc1e282451eda1d9c8e48f828ecf081c38d914085531d9c1544a21858e091438c84951d8e013425b89bd148624bc039807101b600148de91bb124742940ec80b1222d0f167c589231d8e01341e289c513ea284c5108f0f237a47de077806e878b3b1c02683c4944309144a18f970b5a00f4510492392463e2a8f4c2ef2159476e908922ea38b081c84382d9242946fe1778546a16f037403750ad80c208341e6915ea14b036c03a8f85048a427e8f48faa9443091438c918923ce1bc49368f9292473b1c02685f3927226bc4e383c5848a02ee38c913680eb3b1c05d81b300e90ba638d8207048625d44d78147942a28fc85b40759d8e02ec03a83c50be6091426e85bb028e3e2c90282e90a97091426e820d20d6434c1d0854b1eda26bc0d088c39272254c8e745f3878a3b1c05d80750b76051c7c58245061a1cf413a85f31eda17a40d988c2918b010401448c3848a3e6438b84dd118626bc49c87229187091450a909e8be7091426e81a10e46091426e8939135e285485285bb028e3e2c032824509ba24e44d7854b20e2285439d820d11861b043a487e711223e6a2a5ca3f142a09141d083bf1f321c5c85b43c59d8e02ec03a85bb028e3e2c12284dd061a1cf47c3827b036e0f147b685e91f32152c9398f83219617ca2a5c2450b76051c7c58f87078a3db42f48f990e2e06dc26e83a10a9517ce38b854b924648ca1e2c24509ba01241e288c51f050f160db85bb028e3e2c12284dd041a41ac39183a1036e24dc4fa89a32465065e024910f0be6065a0a3c24509ba125438c804d096e06cc2a54075848a3b1c05d84dd028e0f1403a9205215a3db48698f830e3628844ba896b135e290c50a892f221e3d240dc811d22cb1d1437a8f97071e42aa869c20d21a542b6902824509ba068425a82e99f062884174896a9443091438d820704822e7c51044b5841a41ac1df8f990b82482203ac3c5028e091476380bb09ba0c3439e827500ca) (q (ReplayFast.packedGroup 6 0x25d44b58971148a26bc5218a23123e2854513892f129e01ac0ae80db03b207a43a086c30d8e1e8400982c705b201dc06c8f3683d3091476384c90f923e4c9139262828f25ac521892f1f5601aa096cec7048a009426e8f8f09aa3e2c264812d0b5e010425586db028e3db40afc5db2485051e7638245004a13747c7812d0b5e132402084ab0e1a3e5c26a8f8b1f0e067c0a385bb0bb23e6438b83a71046218c51a8a3f148626bc4ce895307ca058c1b981170291051e7638f87033e091401284dd1f1e04b42d784c9008212ac36d86f109aa3e2c263805f00ca3eac79b8f830e361d9c4b58a43125e076c0358005233d04b601284c91d8e091426a8f8b09ba3e3c7c38e031e9200bc0d5812d0bb6018c26386db0e6e1cec7cc8f83246a486c4b58f97148616b449784ab094a01ac01e84f70ce63c3c8e480dd0a7a3cda096cf871d8e3d240d58025048a13547c584dd1f1e3db408c812d0b7617647cc8717074e058c4a7895312a2288c4d789f5142228fc4d1886110c60f9c36288230e823e5c4789162825b009426482451d8e13547c58f871e9206ac26e8f8f1eda487c39e84c70e6e1cec7cc83d504ee0e9c0e08b96814f291c4ed40259d8e051c7c1804b048a051c7c1871b025a00941e28f8f1d8e096c7a480a71eda177c2f284b5142627d449b81b31441029e76383c51f1e029c0a38f83048a1c6c03a8f850342057c3a2874723ce1bc437a87c71f263e5c15a91bd03d201c20afc2451d8e0f147c78025028e3e0c38d81a1040e16ec5058a13148627d44a6896b126e09040388073058e00148de80db1246057a12dcec7078a3e3c01280a7025a051c7c182450e3616ec0d6910f127226bc4f68a15147e483430687450e8e3e5c362825b1eda17a47cc885d11de1b5a12dcec7078a3e3c01280a7028e3e0c122910f127226bc2dd89ed241a3e5c0f4c93713ea25cc8e0888b1f31051e09680a7004a16ec1e28f8f00ea3e1476382630a9504b601285bb078a3e3c76382450e7a3e2c27984950e32013425b89c5137a27d45218a13125e250c8878f971e92462437880411769029e01285bb078a3e3c03a8f851d8e09147c381b7014e04b4022804b0092011c7c18f6d1e6e083439d85e905da3e6412d83a10302051c4d7893900e6036c07791691e1d04b67c380a7078a3e3c76381b7048a009409681e90bbe17a42f28f990e2e12d450989f5126e288225ac041048a380c3a291e70de21bd47c98f970b6e12b4849925283d33e1c0538245078a3e3c0128ec70e7a3db44618f9903d213040328f8304ee432c43b8cdc83d3009412283c51f1e3e1c0538ec71eda230c7cc81e90e6e01d47c284b51a461c5438d8f951f060bbc43b825a896b029c1228ec7078a3e3c7b688c31f321cdc0db8a0b1426290c4fa896b126e1d9c038807323023e0a0f4cf87048a1cf41068f8304ee432c43b8abc825b3e1c05383c51f1e3b1c0db8245004a16ec7a4910f127226bc4f68a15147e48343068f97025a17a47cc87170e8a479c3a386c51f26217447791ce825b00942dd83c51f1e3b1c7c381b7048a3d24887892f1486253449b89f512e6029c03a8f851eda230c3b3819702323e647c183a102be0834032915f05da48a2053c3c51f1e3b1c0db8245004a16ec39e8f8b09e6125438c804d096e27144de89f51486284c497874523ce01c43788f93244e46f2012c0751f0a3b1c1228835004a029c7cc8717025a06e408e81e900c60ba49088f830742081c025824312ea26bc50a916483d304b412280a71f321c5c0128835078a3e3c763873d1f1613cc02692010b7a271467289f507f2284c9088745128600543788bb51f2d04b60538f99004a20d41e28f8f00ea3e147638f4903d23e2c1748f83009601d47c282451d8e0f147c78f49035a029c7cc8717221e24e44d78a150e8a1bc48f38f930e8e1f1c37a8f97056a3c3c364893713ea25cc41a802503d23e2c1748f8304820b1c12183a10d8e24c45228949123e018c017812d0312045c00980791e6e14fc8ed8f94825b3b1c7a4802f00ea3e14701812d081e10341ad412d80c60434065853d0a6e063400c8117024604b432f859b21250ad612282b50a461e5445f87631f3642e47ca42e984c6434a0f4c04d2402444488740a7804a20d41e28f8f0782029c7a491e52421029e41a8025078a3e3c03a8f851d8e09140538f8b0e6e018c44590c31f2e3e0c37a871b00961d1451b910e814f01342f9910e804b0f147c78ec7048a3db402484b51f0600947cc85c107560ba2012cf6d1d8e0f147c781a1106a012425a8f83134201cc03891bd214a09147b68ac10e6e20d425a8f8300ea3e1438d8ec7078a3e3c02481a1134201c401591bd00e6036c0128a0b148625ac8d183a111163e5c37a820704820b1c5068a45140e001c39b80db00ea3e1476382451c06039479b853f03d245a403e8f9508e2029c4418f9310421d848ec4025848a47ac0128d22958320d41e28f8f1d8e091439e8f8b09e616fc5e7840f19c92686122871b127224dc4d789f5142a25cc3a291c10dea3e644458f96896b0f147c78ec7034220d403a8f85048a1cf413184b51f1613cc2df8ce490bf12545604835878a3e3c76382450e7a3e1c0db8835219a018c42f8f8304ee1c6c0258b191f321cdc4d04b199d8e012c122871b078a3e3c0db80751f0a) (ReplayFast.packedGroup 6 0x1c3c11a52138c9617ba908c6db0465483e09e902ea41b05ac09252058e0a08ca901d089141a1d0a8faca130e91459e2c79166a3e7013c940875f241e02d285cc7e921721d0a8d6c7e90fa646b480251eba13a0fa28f4c2b7045d479e28d9004a3cb40143818936a3c714bc80251dd8b7e132c25b51db8fd240128ecc72f0e0a491c12b82350ece08ca8e7c7110469053e0a78012a38b434c7c051bb90261d728dcc711046546de1578f3101be2bfa8d9c21d1f3d3e5e7f28f971f0146b6296901aa3571a4c31a4bbb97763e028d2c94b12c9467e28d9150a30f1bdc3a2485f877a253442f9272a307132426d90af20310dde498892f211240e410e91010482450421d837704fe114c48d8995076146063938059059a380a8bcc2fd0e6a41f251ac2fd146945be014817901b1217e12380d7030d06560d183e682bb04640ca815c80af015c42f5165907a1bba8b1c7e90e7d457e02989ed05a248c289cc28b0ddd447632986590a9141fe83f9136a237478c89b51178cae19742a250fb85a21e82869c04f2449433e3aa8b3093a31aa42b44565934227442b250cd8cda23221dbc3b703113e2e5cf87e920723e2a865c7630ffa1f12862c1591241430e89b87d123c542e650590a5a20a2682851c6952061421e4f5860ea1031d8c8e94ec79d8e1d2283fc9d10acd41c637a8744a0d740e48a0506188d207b2827cf3715d9412632a86baa08b01e47d5c2cb148d3e6e81c823e9f331ed412b4f978746482a7cac20d00513e4e94080b69f1f0fec1ea4f8b94161d263a486c10e8d3e1e38483cc9f0b16dc81d4f83909216e27b6c4fb01013d26700865e9e6f1a4c0f34b9f80a22e7a787c71b04813b1e4ea8a1293af0b642b482410c1a275a701ca3f1341348e38484a899bb1d4c449889f179f20bc3774bb58ca619642a24ba3867a1d7258cc68920612b0648086bc94970b64523c0b923620902522c0531487268439382cb147f271c3068240947743d4342886094730bbc51ac73504ad28be3429190944f1a4c2389030944706140c4846914431a4c81840b3816624820a3c263028d285638d91b29423012c8d24a0989aa46da1e2c71b07890ad60e982b4940f1c7c8e24a01841a42022d8c1bf0b61250e268894293ff011c5cf49f5809646d24f9c055248127c608191dc93df016492a49d3892a46e24e7c05924e926ee10290c48433081410c421d840a08724bbc3dd12ed07760e781dc847f081c11f44b7892a12da120c2070481236645c88d891bf22e446f48db9172236a46bc8b911ad12e624a84b891bb22e446e407b937601ea4cdc9bb1335256e4dd895a934f28044d349cd940227fa4d7ca01139d24e64d78938924b27d449249c593ea27124e5ca2f1399251e52389469237291c48d411b948e046a4d5ca471395192652586489327292c4c949a99472274a4aeca3912b924fe522893e8027290c00946d994121b62324c9ef0c91269e4f98648928f27c4324441f9352107a49dc9ab083d246e4d3841e8237251c08d407b927601ea009c91b00252496492801293db014c84349db80c646b24dec05924410f2e26983ca9347082c8c1421b8df6086a4d0c059227125d6230906092d3018c4b4496b8e5e433a092c1d502490a36107828c84af083412b4255841a095211bc20b046d08d610582348463082c1184233841608ca1b8c21106e108be105822e83cf074c0f341ed83a607b20f2c1d303c90b9e03082e68f871a443e149538e6e2e8a4a8c06124050aa610782a8929f017492c494d80ca41c24a4c673208924de28d84a8924710bc21583d0923f163c2f548c382ce00a2431c373231d0be642488b2858b1b0c3d042438e36081c17c8242857f0afc21282c490c3193c2a440eb81d643ea42ec079017120d6325864f0a8917ce38c85f321464622411c709244d1d9e233904e8daf076c5c3460d935e25d22f9c207092a25ac4de8243096e0e842dd81888bd3076c2dec079016d152e27d8524896b081c86482cd22350f3627b8524878b081c16687d322390be688c874485cf08341e6907e856b08348bc81e484b70b1c05c42598d26091627b8542828f083412c8257076a0b9a096c20d05f101d67638245004a132426a84dd1f163e3c03a8045009601247c18f6d0e7646aa03acec7048a009426e8f8f09aa3e2c26480751f0a380c0968147037e16bc02090d909561bc436f86e10db61c243868f931f2e096c2dd85d90bb63e647b68717222e208c4318a3b144625c450891a30e823e0c3e4826300ca45bc7ca425ba09218c20a3c12d1d8e091401284dd1f1e13547c584c900ea3e140a381bd0bb6018c17484c71f061c4c3998f9504b625d44d78a1511463e5c37a87410f9e22a47cd425b80c6131c3998f95040e1b6c389824304820e8416c8189030e3cdc00c869303be14dc25484ab0cde414a0a3cec71e9200bc0968245004a13747c784d51f1601d47c28e031eda04640c981470b7617542ec85cf1f32445c0b1894f144625c449a91a300d63e0c106826300ca1cec8358257076a0bb417781251e6e152406e84ff1e1e07a601e8028828f04b41228ec7004a13747c784d51f16132444b8f9903d2472c0328f971f061bd40a391c083d301d47c282451d8e009426a8f8b025a132426e8f8f112e3e6488b8717098e1b6c39d87331f063e5410391c112da))) (q (ReplayFast.packedGroup 6 0x334e2738bcd1ed20ab47cf88ab113e3f941cd837b19a533561568f9f1dfe051c798802d102642ec80988ab114a227c7f2901f203a0df437e821d12ca42745e68fe51f3e40741be8eff1ed20e6c0d58b9519ae0fa431688f519a942ee85d8703237542ee77f81471e621c0c85d90a089cf467c2739004a33f132477f81471e62467c80d44e78992139a85dc72d2175139e77f81471e62139c85dcff501de42ea8d2d01d11423f9285dd01b0e3e3bfc0a38f31140f00b48a1495d91324072156c2ad12ba1c140a38f3120363bfc50390a1200a03cc85d919f89c63fd4869c71f214d42ee3ae83491659428640984ed0eb9281e15681471e620bac80d8eff0e261cb43978ff51f6a281c7a290a7200a13b485050a7805a03cc8a150a19dfe041c0778b2c855b25741568705099246ec80988a521b6422a81ec4f90ed92e8e396875c92bb1c14021823286bb0d9c1e942a7a4be3fd20a3ceff1746051c0158031244e3e7a0a3c1471746428440982eb20363bfc1538fb50e420d7449780710992080c7fa872d0a5e1d747a2870505b23e7c4ae824086bb406c390814705d640e4882824105b23d142978ff5040644da153c2a71fca051c5d190a110260bac80d8eff0e5e253c7a2835d00e224bc49a9105213a27b47fa84e724e625ac3ae83a11f3e1c041f2837d20390d7639784c9040625ac3ae8ff51f3e1bc43809273203a0e841be821d05e3429c1f242eb9dfe012c0238fb5129e3d12153c03d1746051c7c890a120363bfc85d8f69005e0a9c5cd84e71fea013438f913b00e10a9e77f90bb1ed200bc0a38ba32142204c084840d207a0d7414782af054e3e7c17582f11f6a3d1402590d32217039403542a7a1763da45d1814710260424206903d06ba0a9c8858f8112a2467c185510b855e3e7c1478eff005e22ac80990a10232228480e86fd0b3a0e0488090cfa34a04c285dc14717464284084901b1dfe2db40dc8f81009242ec14782af1f3e00c4450840d203a40f437e82c722164404072895f1e8a40e44a78fb50e42090285dc40d24c5428677f84831fca22ac827c1b320252e8e1378fe50906406c1328fb50e423bfc025826b1f3e00c40a3895d04820b647a2852f1fea080c8be49d7a14a24ba4aeceff006225cc1eb807100d6080c0a9c1531fe9080e01e922482a73bfc29780e51e89051e80d8eff200a051c135826f04ca3e7c7f28fb500621c840a984c9099e13647fa9013007a1c0c5e684ab226a3da42cd8f81035604641bd921b0262252c4b84153a036051c1328fb50e423bfc025826b1f3e00c41378fe5200a49b47a2810300fa054c2418071126224bc4999089207225744d4914124363e0402d90a501b23fd40ec9135202603f435282030ad211d41ee87c70fab428410c448383623bfa0a9ceff058e06c45084147a00a406c77f81471fca054c7da872f129e3d14074819d0906404c0db8073125e44144f68ff500ca42ec38184e317462cb2241ceff007a1c0c2778bcd09563da431381ab1735067677f84c9099e13647fa9013007a1c0c25580650339054e7f2901b1dfe012c39081531e8a03a416c824112de25cc8d783d70172000c936806b09b20ace0d59013179a3da20a9d01b0e42054a0cec613215d054e0818fe51dfe03f40d88aef02a6132426784d91fea404c02f861f215d054e5778a5d00fa3bfc0258fe5224a2cb40398f81125e016c81c90a504823fd416384e901b2072c0b38152828f401480d8eff1f2206742418487203e1f5407e86a9028e3ed402582b31e8a040c8678b2c85671c844eb41479d2e1cbc4a781470a8d06768028f9120363bfc74b819d055e0acc7cf803124923ed4397894f12a2051c7a28f811fea03a4914904ea4933bfc8028f91033a0abc7cf8031051e012c91890d39dfe00c4498908922021bf44f8c8a1203906764f890d324ce06749248fb4a4cf3bfc015803104663e7a924d01b0e423bfc025926d1e8a040c1a982c7048225cc1eb923181fa01ba869cf9113e2406c77f8e970db61c147cf803124ce3fd40a38fb524da3d14081875106b9051e03281469f231c0c91d49f19dfe00f49188f9f0062499c7fa89f11f6a253c4a880651e8a3e0485d9249008e03a416380711f22434a4f8d01b1dfe49b44f88f44a4db1c8402580e924d70b64934c06f22460902933d01b1dfe013438f9143226e036c07489c706a63d1430682c7129e09047da52638212204c1ae526181de3bfa92fc52f1e89496e77f8193035a3e0492cd1352025495603c82d90171494e941892ea4933bfc924924d9dfe254489a8fe5036e404a91dd23b2377132477f84d309b23fd4802872d237549260cc8f80a48306b491dc8ab202548de77f819f03263f941c58f68a4630ab41c4822ea45f138c254522d8e76095a888c71f009a00b40799111226d489677f84c9099e4792827c047244906764a88f81129e3d14397901b1dfe3a5c0a380651fea067412a922901ca3d147c081db1dfe011c8278109200a133c912504f86a60fcc827522983323bfa0ced01b129e3d140328ff50e3e3bfc4a88f810e5e0b1c0ce900501d2133c4f689c1235e434a0ceceff10261d7426484f1202603940ce5227855e4812912c9ed2223444403651e9871247a2911c7e9099a1d0a822c051208948868528fb4a43f00d41499100a43701541d19140a42b) (q (ReplayFast.packedGroup 6 0xec10585370b623fd480d807720321c5477f90c31e8a01f402f8029023a3e0402490bb00de0f5c5099115020a40143e887430dea338480e51159dfe00ec2d88ff50416430c7a2805f00fa00a408e8f81009214dc85d806f126626a42d88ff500ee406480d852f200a1f442b3850122a142ee85d91e2a18700ec29b911521863f5288aceff008e406c03b90190e2a1f4c16880e700de24cc1eb898d14260c943a1828f0dea268c1c9901ca1873bfc0238537141e339e072806e941f3bfc023803b00ee406480d892f07ae40e45098ce71f6a14f616c8f0e8a6f16c47fa80772032406c77f8e97000200ac0018031005e3e7c7b48711214e401450790bb0a6e3d1429e82af24ce09747da82d9017246c4787453da03601dc80c90050fa21c5477f8fd510320b447d58b3116c602e47da84e1235e097c80989331fca06dc03945378e2201f402f909b023e14dc29e8799213e477a85dc0fd1dfd0aae1558434941f16c47fa8eff00623e7c38890a7141e4012853c4df1021283e03b901900563bfc0188f9f005e3da4670901d0dea036c2d88ff520361c543e88743141e26a42b385690a02422c27086a52025338638885b7072612b404f82368b6300f477f901b00ee406438a85b11e8a27b44e28a1319c203948a14ce7a03601dc80c8715055e097411986f10e8933862578ce10a8d16c680d8eff009a01dc80c87150b6244da66bc5af21b116c666b900500fa3bfc026901b00ee406438a89c7138a24e45098ce100de01c407d81b1033206940fd81fd03663f547f28f811ed2404c02d811d0b62407437a87430f9e407c359848715b200a2670c07720323bfc018802f1f3e3da4388851b102212b42758cdf8b6e404c4a1901c99af3bfc026901b00ee406438a87d1028e335c07e91370de21bd401789c1203a3da44d485b70ace14042564cd79dfe013480d807720321c540a39143226e1bc437b80ff138e3e7c7ea8939055e01c4119820384d2120c7f241478e2a430a03bceff028e3f5407d807682c71c0c276881080ef01dc0a38fd520363bfc74b81631fea013466b820309a63cc4809802d179a3da466f8931125e422481c86cb1f6a017466a8f9f0526487c10c86fd06f6469266fcbcd1ed23bfc798802d19b306940354cd7a036058c7fa81471faa335c8c08fb499af406c0b18ff50e3e3bfc03b8e9700ba335489e8f9e99ab010c49e4cd380823e12408c03d126d058e03b81471faa406c77f852f200a1f640b1804900963e047da9135249a404c26c8cd300e5058e0a38fd5203601dc29790050fb2017c3968eff1d2e20447b4802f24b601ac497893320721d7c4c686cb1f6a3354264918309b216ec80991350b9e1c0c7c087990232058c2d583a1095641f401e8043058e3cc47cf82930649335680d81471faa3bfc4088f69005e496c03580770a5e40143ec8cd3926626a449890890a5e401402f8e970e06138c85785370ace1404868908b245e459c7cf803d0b663cc480e86fd243d204603b852f200a017c77f8e97177620440158031005a3e7c798870509c612ac84590af0b6a14548b34bbb9dfe13645e690129023051c7ea901b00ee14bc80287d91dfe01bc49989a9008220442b34a4b9f3e24f613091d8902314043d2c703245d1e6629b8cd88d971c8466f4077828e3f5480d8eff1e8a0b4407380771fca1e6481c92810d963ed44a891c48f4726a4499479980ee3f941758eff028e3f540738047203624bc49e806f00d61e6479880790f463da492d81931fea3e0438f89511f563ed23d1c7991e621324175870300820acc2548f9f0a020a4c048479989923bfc1018ff524b63da401c8bcd202613648f242eb9dfe00ac018802f1f3e3da4159c26d0e0a0e2c11a40779dfe051c7ea80e720360acc79880770056000c018802f1f3e3da43828bcd202606dc175892f00e6132426c893720090bae77f80e705a2011c941407785663cc477f81471faa039c80d82d1008e0ab4498892f211240e48828a1f0d963ed43cc8ff509c601dc17587c70fae25ac80f8f9f1132139c80e4799840627b2365c72113e9139e1be8cd680ef051c7ea901b05a23bfc07382b3008e0ab44978933131a4a0405c91ef0fb2401403b90391e623a5c3cc91b51f6a0834032852b0a4e4972175c7a30d961e92159ceff028e3f54073901b05a2011c016807924a60ab677f806b036e0aca0a3d01b1dfe0bac0a38f31055a09ac13782651f3e3f947da872109ce20447a2807901ba292a408c4c91dfe20447fa805f215e14bc2dd900509b2404c5e6913517763da2408ceff005a0bac2699013179a3da41bd81ab24c242ea273d01b055a09947da8eff028e3cc401682eb09ce40142f28f450a5e3fd4077901b0e42445477f45e58e4200b406e926a89cf406c15682651f6a1c841378fe504d63e7c77f81471e6200b41758e9701e6467c93690a700de44947a28ff512623e0402f9089215e17942ef85370cbe1c0c5188f6906f6087437e901d0b6619cc86842ad90223f9477f8cd5200a0ab480984d909ce229c80f86a30d7a339a408c1471e623bfc66a900501e6139c156901309b22cb4381901b036e44447fa872d0eba20441a8901f08fa3382156c14719aa3cc477f900501e60ab47cf802d05d62f347b48cd31f223f941bd81ab217701ac44f8931203a422466bc6fd0439) (ReplayFast.packedGroup 6 0x431203dc0770e6a3d1403d901923fe0994401806500c23e043a385b1126224bc844910509ea3fd477f8f45008e12cc2df9013114a13c444f8835119113d603b873505de099412a88031dfe25ac3ae8f9f0de21b743808031220208743e2901d051e1a44235837d06aa13d4473474789921c0c3ae407b80ee3d1477f807b0b621ba626d84d5200a1a6e2968ff48b633bfc02385e91e6216c47cf803119cd16c612e825b855e054601d91b880f701dc17787351dfe3d14023892f220a01ec7cf825d02a101ee03b8eff1e8a011c03d8ff504b60f9e26d852d2009096e1eb8a1304b60a9e3e3874884b701dc1778eff1e8a011c39a80311262422412d8fe509ce40748798f6900f63fd44a683a113760a3c49a909d1d2e14b429d8535054e1f1423588e71136404c0db83e708ea0d64020870d213e12b489488270a420432153c6dd0dd201dc29a853b1d2e0a9c020909f095a19cc32f82e9823e1662153c4bb19a501ee497910500f63bfa12dceff125e441403b82ef0e6a098c0a8c25700ca3fd403dc4d5017501de03b904f1e8901de0a880772032406c17485b11f3e1bdc38a807b0e861f44802869b0e8d054680d807720320ba42d88f9f00f61bdc38a87430fa2401477f8047009a0a9a03dc1511f020ba403d8f311dfe284c1eb85e91e8a016c6708eff00f63cc41748a1307ae096a85bc6f70e2a1f4c901921ea09f01dc80c85b11f3e1bdc174807b1e62406c38a8eff0b6716cc2f4c02d008e42da2d8d04f125e441417480772032406c85d90c30fa240142f485b11e8a27b47fa50c3a09e0f5c50982e9203601dc86390188bd3413c497910500ee406480d87d10bd2401285dd04f07ae284c17480772032406c77f804d1fea1d243e885b12009413e0a88f8105d201ec7988eff0e8e0114670c04b01de01347da80731fea413c507c5db238d1d1e1748eff00f63cc412dc02d23ed05461748eff00f63cc4016804923860ba480d807720321c541eb8a1302a240143e8874682a324bc88281511f3e0ba480d807720321c5412d901300ae3fd42d8c4df00ee406480d83d714260ba438a87112116010c28b8511095616c43a2485f84d20e3411a45b180ee406474b86f5203a169c2d8425b87ae284c0a88f9f00ee406480d885f0fa6096c7ea485f85d2406c03b90190e2a1d0c37886f5203a13ac364c5ad0a6f010c255425b925e4a04882903902a23e7c77f804905d201ec798901b0d363d144f6807901ba17947fa8fb50a6e1cec12e825b04ad1a6e49791050bd30ba480d807720321c54297853da26e3fd20a8ceff00920ba403d8f31203601dc80c87150dee1754802853d1fea44ec1748eff00f63cc4024802d2385021624a8205009200b45068a0b1426422488283d7137612dc038806f02a2021449045d5805a1c5407987d10b9f2b2c037453d9dfe01ec79880ef1dfe0124174807b1e6200b4037892f250214bc2f48f4485d301dc80c853d1f02173c7cf86f705d1173e77f84c900ee406426d900509aa3fd426e90131d2e1c4484580430a22145c25585a50b6314ac32f453d80f63cc403b90191dfe136c80284d51fea13748099261203625a439d852f1f6a3d1402582d900f249c429e42e980f63cc477f9261005a0124174819900d50ba677f80772032137480984d51fea136c80284c900f63cc40168e97126224bc8449039043a14dc2d885cf0a4e0ba22e7c5170b56129486c870d1ed20e0480e453780ee406480d806500be14da2d8ceff00ee406426a8ff509b64014264901b241214bc29bcfb50a7a3d12174c5d50b9e197a03dc07720323bfc03d84c909b6135426e90051fea404c01e851b214e422c25386f10db61c347cf859b0b5e25a480e80311ed23e041c081930232054e867821c80f7406c03b90190e2a3bfc2d88ff500f63e7c37b81530d3601240258f811f6a14dc1748fd50fa61d0c50983d70e4514de77f869b008e3d140a98077203201ec7cf86f70a6e406c38a8fe50d923f543e98743141a284c84483d7137643cc039828f1ed2036c01c917a8d933bfc34d80471e8a01f40258fb5041a01247c080450b623fd408182ed129a00f48b7469b82a601dc80c807b1f3e1bdc29b901b0e2a3bfc2d9807089eb121c7f2415380ee406403d8f9f0dee406c38a84f502a616ce1eb91f889eb063c2d88ff51dfe012402580471f023ed47a281b30362404c7f285db10bd054e29b8eff02a601ba167c0fb1fa9054e77f815301fa40120a9c5b102a501ee29b85b11fea3bfc01d8ce11ed201ec7a28047059e01c4887806f032606ac80980e901ce3e047f290051faa09a44b482af24210b3e03d8f45203601dc80c8715125e0f5c5078a1f14263f543e987430d8643ea08bc1a51dfd01ee03d803b0b623fd46708f69022e3f54157917a822f406c03b90190a5e40143e88eff061a03fc40c8b63022e1384809411781fe06b403983d71426432203dc03b0b623fd4105805f00fa00a40578ce11ed214dc041901b00ee406438a8eff1d2e036c0828103200a3f543e881a500e60f5c50987430de21bd480e807b00923e0409187990a4216cc256407ba03601dc80c87d10e2a3bfc7b481a500e60f5c50987430d921b1c3618933135224bc50f8931022e3a5403d89208593097c7f2407b8f42159c2b4879f059e0b2427a869b0d52236c03d8a5499c3))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc39a82fa8a7b00fc15942fb9f023bfc3818bcd0eba404c27181a107910ade05d90191dfe3d1403d8fd50fce3e7c15b8f81033e14f215bceff03621f9c7cf8f4500ee1cd403d8fd50176406415b837b1ed204740308eff0062011c07382ad12624224273901d126a42741178899203e4a141d0907d20f6062417d889d8d1e40c23f3c22f017640640ce87e712d50f267fa8f81202617c41e447e784c21c1474b8cd5008613bc27180610722404c7fa85f11f0248dc1e4c5bf173908be05d9019033a3bfc7a2807b1faa039c023818f045e3e041e48fe50a7a3e7c4b584c909de138c03990131fea24bc2df9105096514f677f870301ce011c01882b706f60ab41be8f69125e40745e685b70082441480984ab0992138c9038ff487931c0c77f80e700ee1cd402382670eba229c27184ed203e3fd480287eb13a10e461308234845f063c05d90191dfe3d1403d8fd501ce01dc39a804700c225447f2822f248e41f413082c71f3e00c40358931126642244c684e7203a0adc1b9837b1ed2047423c832305263cc401c82f58b6e052215bceff0062039c023806b12624224273901d126a427444c901f08f60fa215aceff008e0ad2117ceff00f63f5405d901912a23f94030818f1e8a039c0238e97074208bc17a8f9f127a00ac15b42f59dfe011c01882b780d624d484e83e4856b138c264853c845f0f0c1e480bb203225447f28061033a01dc39a8e97045e10d417a876b04ae1f1413086911f3e239c1be895c8557138c7fa422f82d210941b980bb203225447f28061041a3a5c3818cd51f3e0df41bd901d1ed201042db82b700523db425640bb9dfe3d1403d8fd501ce01dc39a82ab071e08bc0c78073125e24d484e80bb04ae491c16383a1056a3e0416492331fc90ade01c8148856b076c8f940bb871e3bfc03d8fd51e8a039c117818f00e624bc882804700ca02ec7fa422f85563bfc03d80770e6a3a5c15a8f6907223e7c3f380610592095c9238fe505f60bd41e181ab086a3bfc7a28fd501ce2bbc085847900760adc5cc843d045d1f9e1c78eff1e8a01ec7ea80e7056a3da4155819d1f02064c5d08aef17361fa42bb900487230e3c77f8f45008e01ec7ea80e7056a3da4017806f12624224155819d00ee1cd437b90f3043a3f941c0901d05923e040c98ba10fce227480f42c980c20ef492342b5871e0aac77f807b1faa3d1407380770e6a011c74b82b500c2047412b924705f60bd41de83c3086a3f941648f9f00621bdc03789312112139c10e901d06e642aa164c03f0722463a15aceff1e8a011c03d8fd501ce0674155838f1f020b246738041056a007c0a04ce7a03a1bd477f873d06e6339c49890891d8e08747cf923707162e845cd87e9200a282445984e51fe93b1e77f873d00623e7c91b838b17422e6c3f4900509d622ca673ceff00de01cc01892371f3d0e3e77f84d507ce3fd2164cf8105563bfc03d8fd51e8a039c02386d71f3e00c437b82c906e60e3c10e8fe512ce067c670c3d700d50b2602082c921511b5e01f870f072608d2164c01f056b3e041558eff00ee1cd47a282b503321b5a155c2ab1fea3bfc7a2807b1faa039c02382c88b5700f425342c987ce3bfc164806f07ae284c8d6874885930f9c77f802b006200bc0168f9f1ed23cc438890a7200a1fa48e88ce085573bfc03d8fd51e8a039c26a87190556404c1648031005a3e7c798825f19ce3f9428d91db1d8d0b2638c8eff09aa01ec7ea8f4501ce450a155ceff09aa1c647a2804700f63f54073913b0591067677f8f4500f63f5407380470f8e067415585ab1fea13541dc8f9f04be3f947638ce199c2404a763ceff008e0ee47cf80430e221c6426a8ce70a023b1c25584eb20fe4012763ceff0b5a16bc80e8f690dea00bc0d58a0899cf3bfc44d85af1ed200bc8a145ab80ee3a5c0328ce71e6200f47638f992026138490484a70a6a16ac8b34f9987ce1f1c670cce105913b1e6738f310a02146c763900485933bfc0378073006206dc1648f9e9d8f0f9c3e38ec70acd339e1f387c719cd0f9e03b83e71dfd339e77f802d0769292e37b921e91371c4402184ac876b338403742ab8eae40620cec7c71dfe3d1403d8fd501ce01dc155901910021ffc802901f11363f9452583b51f3e067479882bf021e0a4c592419d80ee226c7f287351496095c16382eb1dfe039c023819d00de24cc4c6847f064d0ed674b80770e6a491c1da825705f60bd421a87050712111c1184a4b91363f9477f80e7008e01947fa89d19dfe133c17589d100dd226e77f80e7008e11ec44d806500c23fd47c084cf033e01cc4e8c9331352274244dceff00ee1cd474b8257058e0c9c4c783d7055a00ac0188a4a85573bfc07380770e6a0aac44d8f9899c30f5c8fa489b9dfe011c03280611fea3e0426a8719033e4512155ceff0f8e039c03b8735008e3a5c7f282ab04aa49cc92382fb05ea3fd400f801507723e7c44d8435070e0dc436f823485573f9477f87c701ce01dc3da82aa91373bfc02383b91f3e47a444d8f3087731c6426a8ce085570ed41dc80770e6a3bfc0238257003a00540328ff509aa1c641558f9f19c300c42d8c6f70b9d0aae74b85b111363cc48f482aa91371c6477f84d5140d16c6117823307121b74146843489eb1dac14644f180da24c44979105250244dc25980b70da2) (ReplayFast.packedGroup 6 0x1bd429a901309ba16ca29ac22f203202ec02083271f0a407437a8eff1e8a0374016804700ee16bc25587111f3e14d449886e900dd14d677f802d2112139c10e8fe506e606fc0a2432780f63ed477f822f20321c6c7a284c90bd224bc81c804722820f5c50983e7064e3f921f3c07b1f6a1c6c05d804107463e043a2811d0dee1bd47cf901d071f0e4c17a432780f63ed477f8f45045e406438d85e9125e40e44fa85371fa908be7a28eff01ba00b405d807b1f6a2f34809822f1fea1c9c15ac4d3228508be38180bb008248bc27b80bb0e06010427184ab0b6a48bc03b808302bb14b429240bb80f63ed477f8f45008e01dc74b8f69005e02ec7f281ab045e036c035892f126a02cc940909d1f02057438987270e363fd480c80630e06138c893852d0a7614d42ef865f056a3cc40878079100602e43ae823d04d60f941bd8f9e856b00f46a3415d80f63ed477f80bb1fca3da40178f45008e06ac11780db00d624bc81c91b51faa057480c893121120ad47cf84e7203a1b2444c847d203d0ad6381807710061ca477f802f008e06ac06d806b125e441413582b50eb9057677f8f451ed202ec7f2807b1f6a08bc023802f0356036c035892f207245048da8fd5126242248798f9f02ba401426d871100860f5c50987450dea0e3c80e884b046d057638880431dfe00bc02381ab01b601ac49a909d1262423c49f81091e6201e4046808f051e14041f384ad07ba1a6a059c92f0ebe40e4498820724360e8c08c86cf047e02cc0ae422f9dfe3d140728f69064e08bc23a8eff01763f940d5802f1e8a011c0358935213a1b247cf83e780860f9c4d146c9926a427477f81ab06f60fa234dc59b02650f9e1b983e8864f08bc7b48eff01763f940d5802f1e8a011c1478327200a1a6c7ea833f033a01ac4989089043246dc7cf4327851e08bc23a8f691dfe02ec7f281ab00f63ed40178f45008e03a40358933131a0c9c7ea82cb06450c9e7b48eff005e02ec7f2828f1e8a011c0d580e900d624c484482191f3e08bc19f91b6845f3da477f80bb1fca06ac03d8fb5005e3d1402383270d8208bc80280e900d624c449783d7211240e450991b504823f5416383e706b20a3c1c782191f3d0f9e03b8eff0f8e200c80c84db0e910e3e77f8f69005e02ec7f28f45008e06ac074806b126224fc14782af1e620ab603c808c845f0c9c3608f691dfe02ec7f281ab00f63ed40178f45008e08bc34d8fd5055a01c45088931058e24fc8448359051e08647cf82af1e6201e406e808c84330dec10c42ad8d363f547b4822f064e1bc477f80bb1fca00bc7a2807709920f9c80c8729055a1d74498892f04d6422481c8f9f071e0dec16387d487cf13243788eff0dee1bd426e8f9f203a1b2480943279ed23bfc05d8fe5035600bc7a28047221601ec7da832720321c6c7b48eff01763f940d5802f07ae284c1f38a091fe90f9e1f38744864f0c9c802869b1faa3da41178eff01763f940178f45055a24c4497908920721f9c163838e855b3bfc02380e505590e3e03d8fb51dfe3d140238077071e090234dcf691dfe02ec7f281ab00f63ed40178f45008e01dc073806b125e40e48da838f8e4e1a6a117c077100e20047ea822f20310c9e7b48eff01763f940d5807b1f6a00bc7a2804700ee03a4035892f12660f5c81c898d14260e3c3e383271faa200c80c871b09b61d0a193c7c700f63ed47a28077173e0b2c80c83270ffe11ec80f438f9dfe3da4017807b1f6a02ec7f28f45008e06ac074806b125e40e403b838f20321ca44198fd5059646d411f872707463fd47c091352026136438184e30eba2d5413883dd2096087c5a74833871e406477f8f69005e01ec7da80bb1fca3d1402381ab01d201ac4979039126242243f382c7048208fc1d18f8110661c9c26c92591fe920ce05d8fe500f63ed477f8f69005e3d1402381ab01d201ac4979039126242241c790190fce0b1c11f80770e5244144d08ff50e06138c3ae8b5504d60f748d947e786b60d64135828f22023e7a1c7ceff1ed200bc03d8fb501763f947a28047035603a403583d714261c6c26d874481773da477f8f4501ca02ec80c822f1faa01ec7da871b1dfe00bc7a28047071e01bc29bc3d714261d14175c6f10dee1bd47cf901d0086217a155c7110a6d08be03d8fb51dfe00bc7a2804700ee039c5cf897307ae01ac0378193035a136c26a8f81202640147fa873312d102ee77f92411dfe00bc7a28047017601ac03880e71faa09bc7c840bb9dfe02ec7cf802f1e8a011c117826f05550ade4009004845f3bfc05d8f9f005e3d14023822f05573f5407382fb13e108be7c88077100624bc882807b1f6a08bc4d08ff4845f1c0c03b8729247902ee03b87291dfe00bc7a280470e0a09b405d8fd52476229c45588a1203e404c80e81ad0b3a0674036893513d6183c35190a1200906760728efe81773bfc9208f4500f63ed41658eff01ce09b4382802f008e01ac498892f20724a048da86cf1156404c419908f1dfe00bc03d8fb5040e3d14023892100f23cc401d823506e60e34098859d203901ee77f8f45008e01ec7ea80e7033a02ec80c82b71fca0bac4a888a11f0240741178f6903260bec7cf896b099222ac0369013126a16744f5860b0b7e0aaa17dc6fd070201ac4b0821c845f02ec80c82b71fca099c4a8822f033a)) (q (ReplayFast.packedGroup 6 0x236a838c915232d413e1a28f69881a3da2819c0cd060127c648b89f08fff20cc3f8863b0ffe28aa487c447121d407e04d901ea0531e6c46e501f812e00a280ec0c10101406e1a0821f04e1406632a8524a0271c2425550058292072a7fad06907613f961d88a419482236a7c8cf911fab18b466ac90b19a93ed634388fb0d71243e336890e9f3f1a142bc86b69f331cc40a541258b260492487c90f14693e5e48785890d793e4662681f918b50eb61d681db05b53e162328687091a222c4734f8198b607dc5854f69921a12427a2c1c9215a09e2798c21f072d3bfe2c785ec9d8f0d1c74cc9171d2b10342484d478af61af2673c57b2329337e48c862d19ab19b45a74bbb8cda1ba2341c6830c321ae25d0c61921e92e7609e839897371e6c4194b4f8d0a1ae2524c6850af619b435d4a358f16233a518c917091d2846248840b17f527c6200849093a31194481848e938307bc585495d9232233a419ca4911b9201e48c848e8fff26ac28546d79172216c1b086d68fcf117c1fa848c8fab1104364476b885e0af23a3c53711bd1c8e4d38a528dd31a0c30b86b88daf26b446f46c986721184247469b90b6236a2f9c9190b69177e1b089a48b6b188c33486b88b6710242a0c34b092114e606483068a6f278c52945358e1e08c2290c5b90907010469143e788be0fac81443c9848e0c021c4c45f07e61232178c70324790676273837d05e1045e02380e700d502ee3818a3080f7016c81940778712067403d80771dfe3a5c2a08539017600ac018802f1f3e3da43829238817702ec03b807b0a7e3fd477f8533200a133c08b9230817701dc03d83890a7e3fd477f8533200a133c08b819d017624c44979089220a268489b8fb50d82099413082671faa3e7c7f2921f0062139c10e8f31203a0dec7b480391f090eee3938240871306743ad80ba8407487c078911e822f01dc03d81171dfd067603d80771dfe067408bc04d022d067603d8077022e406438c8eff09aa080c015802f1ed200b47989137033a3e7c77f901909aa1c6405d89c7138a24e4509838904d20e2c7ea83bb028a16bc66f43bb9dfe063c3914389833a3e7c3889019017601ec03b8e9720e240741c985b7046e0abc0a2827900ba01f41058029023e04dc44d85210a2a4482101ceff2032135438c819d1f3e44ec10142cf80ba45e2101ceff00de01c4167820301750bfe37b8031126224bc844903913760874787843b04fe0b5a0ceceff20320bfc7fa84d50e3200c403d80770a6606721c3c03101e2447c52542ff80f614fc03b42eb81de01ca16bc71b00963c3c16b9140817701ec03b853f01750b5e1b08453056f0b844c2893a85671c6c37b9162817701dc03d853301763fd20cec22f200902ee80280bb1f3e01dc03d80b71f6a1c9c0ce8eff006208be07e9142833b01ec03b8eff0a7e3fd426a901900ee1ca477f84cf056e1d1a05dc07b00ee3bfc05d84c90a7e3fd426a84cf20324014394870510021d7205dc07700f602ec08bc53f1fe902ee05d807b1d2e045c80c8705056608bc0ce8f8105ae0e1c1c480430466452421a81df0776101c0c142d7822e406438280430469067677f819d1ed200bc03b807b016e3ed4025819322f908be1598eff033a3da4017811720321c1403b872900f602dc7da87270176082c0258e97003208d41c3838d071208bc7c081250326164c038892f220a015c90c9012845f008c091882f0dde1dac21a82ff03be08bc06c42b39dfe06747b4802f00ee01ec05b8fb500963f940d5917c833b045c80c807701763bfc03d80b71f6a012c01f82b31fca067408e82d7125e120c1e4807085af01dc03d80b72441045e17581171ed200fc1c591ce822f045c03b807b016e3ed477f804b05ad0bae08b807700f602dc7da8eff0096067417580bb00f63bfc36b811d203a1bd450483c9805a3cc403e909a822f3bfc08b81b11fc9045e77f8117071606947b4422f81b6450a08bc18f24523e0411781171ed108be05d8eff00ee01ec05b8fb5009600fc08e82350de217ca05dceff00f6016c7c0819900f6016c02f8ff51dfe02ec80c84d5033a01dc05b8fb5045e3bfc26a804b07160bae7b482d7805e45f2117c015239d067603b807b016e3e5c7da40bb80ee01ec05b8fb500be3fd402d8f81002a1c1411a8373246e02ec7f289cf074643c205dc0150e0a01ec02d8f81046a48dc03d805b00be22ac20383c8816f017451a407b817601ec7da8eff1e8a011c74a8e99045e3cc41759013179a16bc80c80b71f3e00c4169819d00de132426d91e721b10b4e37b80310e36011c498892f211240e44dd821d13fe3c3c8a0836108760b4c16b8327934a25e415140b780f63ed405d804105d6404c5e690190e3616bc1178f311dfe3d1402387111136474425585010a363fd42649005134203a44e089c7228615948d78939000602dc0f9807285d708bc79880bb1e8a3bfc193901902c640140748bbb05d50c9e77f8f4509ba0394175c2eb1dfe06cc03942eb80f63ed477f8f45008e24bc1eb9039142614d480c871b09ba27fc19391411faa0bac1f38fe48a6b24bc882822f1e6202ec020807b1f6a01dc74b870302c640145dd89a11fea138c91784ab0a2a14ec84f432787ae284c03d8fb51dfe1c6c26e8744845f02ec020807b1f6a3d1477f822f20321c6c1938f85203a) (q (ReplayFast.packedGroup 6 0xb049318aab1f2a1f3438e875f1ac203c43bc815d1bf51de6931875f0e3a3584078842708660b040588f950f9a2aac01587790f3a41f443282671bfe2b34499898d08f20ca2566c0f10056197432b86510cb62b3403782eb009a01240db8f491bce44d47024acd81e22aac015865d0cae194432d84c9140a045c0358db5009a01247a48de70a5e48240bb852500ea140c5d44a0583562812432c02b1ac203c413d8e07077a379c024886500d6064c502c0411b9d219638a86f30f9a1d8432e86570ca2196c498893307ae285c4c68a130ef649243a185031b6a135403a852f1e911e76389873b0e5e3804703804d0de613542e747799986095c5668b248ebf1c742138433058202c49318f950ec22aac3e686fb0436258c50c87788e3b109c21982c10162498c7ca87cd1556194432b865d0cb640940158d8b1ab21bec880895f2072219438e8d8d00961b2a38ec7610f9a362c37d802b22024224506895f0ebe49646d0872f04ce41f46c98d8b040a006c213843100821c0c6c383950dde0dec4108acf19e6281438e879d1b5621ec68052598e2a1d0c26484d509ba365c6cf8041141e48244a68d871b1216ec1d0804903264992432c42708660b040eb81d30eb232dc6618d8d05a2095c6c2872f10ca0362924c2d101c20c927cacaab1c16369c015865d0ca2086c4b383d7008235e46f180f115a214947378503181d2b4632e86570ca2196c0d2811700d64234026852f1cbd2b3639788658afa20623acc2cd196d0576166872100960c944328240816307540eb909b0162109c21982c103aa10b40eb875902ba2b347ca8302959b2aac0ea81d7159a49245688e91059a3e5470f4ad1959a2b440ea81d70a06497492c8e6f059a3e5470c525d83aa075c7ca8a7ca4b307540eb81d301b215dc01486e10951492656681d503ae369c1668f951b192aae55592491b4905763ac80b1084e10cc160865d03aa10b432881d70a4a00a4106830302ba29f45668aab24be3692555c293052e382253eca7d05a20b2c7104a7d8cba195c328865b1b6e0b34846415d83ae074c0ae47598162109c21982c10cba0754216865103ae074c7198d8f1c6a37f453e829b0a4a00a410683031c262b3416c8db902bb15c406c40b1884e10cc160865d03aa19440eb87591c66363c9318dfd053629f42928029041a1b847098ab502ba086c715895f0e4e016481c824103a62aac29985711b7202c452f4a7d9bfa0a6c0ea81d715a2140c7168029041a1b8425484ed04ea2ad23acc1d503ae426c216842708660b0492c8759060249740ea81d724be29f4014525f9b1a36146c582cb052a2b3253ec42708660b0492e829714f924760ea81d724bd1d6692e842708660b0492c865d0ca214cc292853f0a6607540eb8759052e2b44281909b1c32394401480750e4e0164370821b0952257c264891c8eb314cc0ea81d71b321f8c9318d8b052a00a437686e10dce1bac55a8ad50eb212a2931c1d503ae426a930d12300dd497e105802895a307540eb8ad1005149762138433058207540eb80291b4a082c704829314f9057632e865124b60574254525b89c609d292cc1d503ae3e52929c719228549368448a0d0e812b360ea81d7159a00a2924c2951b1549060388117009a36142978d96a1db19c422290eca1ff080487f523d848e0fdc13c47598eb209d4105802904521bba91dc40f0eae071c01f827a8ed31da432f5239841e0834180523783fe2baa919c17b02fe00a28f7c24d04e90e4e1c991eea4630a2418348558f0a1df43774845908a2154377418188d21a3c0c08634a45319dc33c8d44a44f11a40b781e4a44b1a3c0b881e6a4431a3c0b88634a43311a40be81e4854b196432a85ee85430a9420a82a0a42f19e433d8ca6a4232c2487fc1f717c13e463fd9216883f107c7c890fea40f0cd408945a38b1a17f42d14f91883e3e445f150a9869e42a2901c0c5022547e6438846b0d22239a8fac64b0c9e42aa8f2c439061e47928f9c34f022947be3878236a3db0924138430990de1a344734305861210ac18251e98d1605ac30f85eea3cf23fc43791928f8721bc3e151e584fe0a8a8f1c0830219477e0a680af03b9476e48588cea3b302bc08651c782ea0722343c66d0d0e23ec35d50718cda41c28b1c62d1f2d3e06204911e883f2f8c8b1841f1f0147162308356a38710348ddc90d09193e162629190920f241c220866d1f0a233220fccdf083d46de22088ce92bb19b4220895ca367244c33686b8a36310f41ff848ca35f49cc2a351ad8f36469622e868111b9467e23288fd0919458e4869162a32f118419c8488a307020c14e517d8aae20ca8b7c70b0465458e2a08bfaa0bb118482e51518dca47b28a4c27f064d45161898b9a9423212c1cb49c1880212322a0c40b0a81107e5f189c11232107c50842318e1608c220fc41f06962fea4e0cb7903e6316a49dc87111cd107e4e08b78875b11540e7841f1276265c4c283ac930f25644c3513d920641ca890c50b0c761aaa88fc911069a124288ac333091d442e230833b091d433e42488cc8d93110448686c8a18f12bc2a6505d86724172861c27f06260a8a85dc90b0d7142ae2be87b5019a1522854c40f0eae09ea1cfc62d073d41fe485901d90962332492c4ff20391e1e12891768db3249436c477f8f0e1dfc377507b88a2) (ReplayFast.packedGroup 6 0x13846b28e2b21a617a416b4cbf8b5e16b46ea83811c6d2eae3708acd17551bee0588e3103ae075401486e11c5a2b3437d8bab899213342558e2b0c26131a37dce2d1c621f441058dfd041a384c6c780351aa607346b2827501e6012c52e806f021e02bc17f40b183aa075c05886fb00512b5e02681b700e11bee213865115ae1bec7174ad79b1e082c6fe8035041a02c40468a7b15ae13242768e2d24b638ac6b2804d175603cc497806e95af0834709820b1bfa109c37f842d0ca210c425588491c6e2334453888d1c520f441cb8e3906fa0e9456b4bab841a384c02c872703aa074c81c910500ae12dc6f585bb031a0e844de4acd83aa075c92b4aab81de01b2058c08d1b1e10cc213804305761d04058475f8fee1d8c66e875c8e83109c32886fb913e229446645cf83aa10b421881d3030a06340de83d0816301046ea8d651c5e06b40588d650dfe132424e84ed09c638b4715911124f238d2058cd650082194432d80b10a323e0c86840b19c5e38b426c8778811b109c21982c1016202347198d8f1556010c6fe829b008237546b2802b0436258c4b3894107ae173c71886fb1c5a140c07984db0122002403746fb9c6237f410d896707ae0a6c6b284eb0df61c4c71584d518191c4e4b48acc8df738c46fe821b2112283437d8d650e261d7c26a8e2b0a5a38d43e487408ebf37f414d8d6503aa074c3af8cbd031e064c8f781831bd52b362978deb1b7203743f04aab808237546b280431bfa00ac71781ad1556134c26c8e2b1c5a14bc6dc804701ba086c4b0806a955735940208dd51c5e06b40218dfd0ebf2b3410d408d816202343af477983a6107a3afcda50056010c0208aab1c1235dc6f080f10ebe1de473f87e11be62eac74389bb12be40e465f82eb00d613540258e5d141e387a65fc1d503a6063c0d591a9030a39241d085db077a39744de8e1e975700ac3f08df3226a39740268cd88fc301240c9806a8ef306b4175811709a613646e28e5d0a5e39b23afcda5126242248808a4b04321bf47438e4911423a4a0aec07901c20242046c42708660b040468d59052e1974328815d0a4a35bc28180f910c905762138433058205740468d59052e03d458085330215173e44f8778811b057404685cf1b2e07540eb852d213602346cc80ff0b9e365c0ae842708660b045558ba88b9f02340ae80b10056109c32887e11b0a039c2e78da10ebe134c6cf889f11a11d7e01580e7009a01bc498908924c6362c37d875e967b227c6d447e180561bcc2e78da10a663664267804d00de450c49886c10e4e42246c680b704c21d7e55591011b151bce07f85331b3102360ae80b1005603c43af87e1167a02342e785331b85173e02687df0de6135438c85ce811b03c414b802b00f22eac0218e070436258c4a0808c97571f7c37984d50e322b2c2f44b3d805614b407882971cb21f7c59e893112da262c19282c7008237642998dbd173e045c70b819303561cd483e8ded077a390259ec65d03aa195c328865b03ae422410d909b1e911f86078829702ba109c21982c10fc22cf42818e51175314fc0878b00967b1974328852501e20a5c213843305822192567c4db0a7e3962566d09912cd1f8632e86510a4a1d7c07882970162109c21982c10fc2219608a8b3c8fc3013407885031cd6010c3ef83b900e91d7e3af815d0162194421388d10df6487c4b383d712c6250407882970056109c21982c1085a2194048800900f2080c0358acd10022264450889f09161f8426981b71c8214fc6dd47e19c8a1f847424acd81e20a5c2138433058219743288525167a043c29f889f140b281472884d91ca9281626784d31cc9219637d802b0a06219426484ed09c6080c0268e5090cb1404868842721c51f863f0847b1a111d7e0ea81d70ebe219484d84270ca209c445088d090cb0a5c0ae842708660b0432e865124c61de444c8e110fc2330c400852500ea140c65f4779884e1944468475f82ba02c42138433058207540eb88650ef2426c394875f248d1de6432815d0e5203c414b80b10056006c213843305821944218865b04c22b346da8779159e01e45028931127e024428080410e0613b48689129107e33742dc4acd81e20b3c56689330a6614fc4d480751c021f8c28184cf0acd2b3e432815d0e5202c4213843305821d7c3dd907c940b00ac50281168ebf0e845668935213a01046e7875f07ca4a141bf8e1111323832432c86504c2099c6ff486582ba0a5c0ea81d721361ca4923842708660b0432b865b1bfe25440968de71c1e22ac70285ef0b8206841fd8baa8ef3109c21982c10cba1944292810f00ea140c59e415d82ba0b1c058802b0ef221943ce82950df644044af8a1f1af20b1c3b087cd0f421c7c219842d1ab235ac07c90831add21966bc88651ab1263e844898a90cb1f3414b83251316422410d879d808635823bcc433085a05741818307058e02c4015926315561de437d910112be258c50f898d0f3a0c943ef87cd0fc21f8c7448da71d3e39bc2978e5f009a080c26988a51d011e76219842d058e03fc0788d991b4e420c3b087cd0f421c7c6cb47798056197432b86510cb62aac6c58e0b01e21f34192898b131e24fc1eb80411b9e1d7c0358009009a02447a485030a5e01d23afc1d503a6063c0d581931bfe379c38ec3bd0305057605884270866)))) (q (q (ReplayFast.packedGroup 6 0x11c6f7814f022d0ab60ea81d721360ab400480b103ae074c1bb8d591af235846b787d30526292c07c8963131a49241928d5b058e1bc608a80d886ef07540eb84dd09b613546ff8e651b3246f473780751ca21f4c1498a4b12c6259c4c683d7064a0b3470c820d141e00a46f780410fc2376a156c009099202c4046926306ee137426a82ad1b3e362c6cb80310e12146424184a50a5e361c2d68d011b0a36a402382fb031e064c71442ad805a03c415382ad1c16292c28c848312ce378c1eb8ad0855b14bc3e982ad1c0a1bc46e042ad8fa614bc16b8041055a373c6d886f18526292c4c79248855b1f4c219842d0a5e0c1c07882ad052636d41688b030afa30aa156c7d301e200b4378893f2112292c1568db48de303c4016893113161f8492483251b66283c53e42a78cba195c328865b1e920a9c72f4377a4c602c46ac8d791ac20a9e3e987150dee49345254291926201aa004d2630e2e02c414882a70fa600246c58da7006214b46cb837724a51396384889686ef1bcc680400981621c5c1488009005a03c484180b103a633cc40742a78e2e0a9c0588291001202341bb802d01e21bc47ca84e5101f3a7c70244e589ca3172378c719009a0ee40378e0507ae284c3a186f10dea3834275851907e316b425243779b3e362c37b803106ee365c38c804d22350dde058852d1b4e0fc438a80db0e8628dc1bb471781620a440048dff12d2367c6cc87e91aa6498c6c586f700620ddc1eb8a130e861c5438b8da7101e1764270912692d307540eb909b01620a446ff80091baa3e544b48bab1d3d25a605882911bfe37547ca80091cc23812153c0b1052200244b48dff054e00b459d92632107494c7cac73d0cba195c328865b1e920e1c85b804b008e012472f8e171b7a37b405b9179077a09ea59dc291016200244b482a703aa075c7308b3b1d3f0e1c85b80471d0214fc6e04e6183a6138420f4bab94960e1c85b8967008e01241eb82eb031e2eac6fa853f1b650a9e6ff87c71b3e354c9318d8b00620ddc1eb8a13054d0dde1bb806f031e0124714cbab1b11354e0ea81d72136354a6ffc0ff01e236624b4c291016225a407d808d0ff61f1c058865d0cae194432d92631aa637547a490b71cbd375601692529aa7362c6cb83b9809a0ee24b4c08d0ff602c4148800903aa075c4b48d9f1d0242dc59dd09b1c0925a604687fb0afa0fc629784e5016210cc213842d08620c1c6808b2d169229f439d907d241225a42ec83d304be0fc415d8b55061e2cea680c0e701e23612679c4e5083d336632e86570a85330e02c83c4997f15dc20f474980f203848af471d8a7e043a148cd59016207540eb8290801302c40ea81d700123564148d09b1ac2292c85b90891af228340eb81d52136358437b874923120a42004c0b1011a10cc0ea842703ae426c15d80091b161bdc018871d141a284c84483d7043a0ddc1b9818f034206b46c48d8714bb01048c7471d83ae075484d8d8b0dee1d2486491890fd2369c6cb852d1b310026384800901e2075c0ea909b0e121c741eb8a130e9243243f48e0b00ea225e28c8f908e3b00b40ea81d305d601bc0c781b70342012c6ff8de70e3a37ea1bbd2410e890026078802d0526292c1c390b712c6259c8448009009a25041eb8a0d01221d2428087c70fd21e541bb87631cbd203e6d58e0f070e42dc02680471d3a398429f8dca8e8b01cc17580ff1b311c4e38987350e623892389ce9d0e7238821e0c04d096d0dde1bb8d991cde17a429f8dbe86ef14b42978da70bd2371a148cd6b0fd214b46b7412d8ec644a2058cd8f016238c4148812d1c52359426e81b705d624c41eb9089142607540eb909b198637f401486f7041a1d1438d8e12825b02340588e31052204b465f81d3083e363c0ea81d71aca03bc014820b041a09d452e82438aee04520c2c4bb083d04b60c28291016238c46c78dbb0486384c0968e39031e359426e8d0105d504b6207812c848736ec015818f07b6354c6c781cd0e36203c6f581b91aca375426e804b05d60f5c509804319e60ddc6fe4185852202c4718808d03aa074c389818503060e841de83c11c26336444b8dbb0486012c6b24cd98cb617dc0e98cbf2336107a389c1d503ae1c4c66c8029041a384a66ccdeb016208e4148871303aa075c84d802919b206846b24cd984ea29ca65fc4c909ae282e71682998e120a62389c29101621c4a407c80f112f13746b2480f8e3636ec6c7874514260f5c6b281a105d51c4e7188deb1aca012426e8dbb0056010c0208dfd1baa443c49883d72112284c10e83811c6e33cc4458e38852302c471882911b76282c0158e2f1b1e023421984270ca2225c2648d6509b613547168e2b0086010428c82bb1bfa375425285ad197e08744b383d70e261b8c3ca880f11992eae0ea81d30bb6061244bc0b11c620a446dd802b1c5e363c6b28bab23ee336444b8e289b771bdc0218dfc912f340444b8e389a030f5c5098cf38e2e1d1266ec22b0575336649890891987010c0208dfd21e637525d5c04d009601247158e13141e37aa505c70901190a46717808d05ae0a4237dc1d503ae45d216bc70909d60a6628c84a8852302c47188d531b1e02340ea81cd03ae38b4014820b041a37f470980350dee1c6c37d8bab0e8628345058a13211240e41eb9101043a0a641488cbf2026) (q (ReplayFast.packedGroup 6 0x254401f8e411bb206ac0394329816200b40a78dff00dd0b167058e4b0a7a378a15acda11aea39ac72c8dff009a133c01681d503ae426c7038197a49e080a04ac14f001202c4046843303aa109c0eb82b5041a00a401582c51b4235d47358dff0e3a3a243ec87092136010415d8e071bbe0a4c04a850106521e7473d81ad0e8a24c44999089131a08641928e47058e25341d083bd077e37c474685c1032d1e760eb81d5041a00a40208ddf141e13846f89209094a064c30a8ba6865314040eb81d5041a00a40208ddf2136381c2138431099213642a89209094a39ec2d686111d160e741c08cfc812b36840eb81d52136381c149820d005201046ef8dff1cd600ac19484d91cf6283c6f880950fc10ca66d081d703aa426c7038293041a00a40208ddf1bfe39ac01583291be2283c73d81ad0e8a0256498893f01290ca6024819306511cee41e88cc8e3b00241628da103ae07540a780b10866109c84d82bb1c0e0a4c6ba8dff17510b160eb81d5056a0834014808d0866109c218865b0dfe0b143b187f722521c7413082bb0f2a127490488690bdd1c7637f8763225210c432d927310d617be41e882e8653159c3d1806c858b138c3bc80b1029e023415a84270866075c0ea909b05760b146ff820d0052010401583291b32362c6c384d91b3e44d46c4804903260bec59e43298cae197427185492412075c0ea820d0052010484d802b084e10c419480751bb60a4c38e8e65035a17bc4a883951c860dec59a8ba5019a05dc4a645ef8e3a39940d686570cb637bc2f7804905f6221c738471da26a37bc024819305f6227c738432989c648240eb81d5041a00a4020909b084e10c426c8329129a48b413383950e3a38146ee8e45052606ac1bd8ba502ee071a38ec42d086242fc89a83d28653138c90481d703aa426c06683291c161c7474082930c3e2bc2194c1d703aa426c32b842d0fb20ca41498e05217e23ac7078b1711aa2294708432996821d5c59242c58cae197427185492412075c0ea820d0052010484d802b0e7635646b78d790f3a03e43ec8293058a48b493982f1019a20248f388771b022d0c46a8d7c858b3574213843104ce359c1ca821906f6258c67f898d10120ca423d8d80856b053c05881d503ae0ad46ac8d6f1ac603e43cf8d79059a1c843ec909b1ac200d41498325131626248448a1f058a44023cfc2b51ab202c40a78d6f01f21e7a26bc6ff0862196c3b186ef1142225441742b5856a135c6c6804b0162053c6ff81d503ae426c3cf83931b4e1bc603791230d950ad626b8d8d029e36640588dff056a07540eb84d91b3e426c3cf8bcd226a0e4c6d38d871b12064c36144d78162053c6ff82b503aa075c01684d721361bc470c8dfb09b2386c5e691351ba237a4024819305f6227c71146f18162053c6ff84d7056a1e7c016804b0de239bc26c8e810e3a42fc89a806b1d3a37d44978725075641aa3cfc4270866075c0ea909b05760ad4396814f0162023421687f70a7e0bc4087830104e2102c2ec471d9d022f3489a8de3032637d2378c43303ae053c32e8657085a074c3cb83030de21522361c04b23421b2a2b4c83d105e223446644d78162053c6ff82b5011a10cc0ea84270cae10b40eb909b09c60aec26b85690096012470c8e211bf637a43ec829312a6342c4758e251012343446a8e268ad3075c0ea909b005a01bc4978933143e26344d4871d1c3238846fd87d90526080c2b483291a161b0c36088090f3e23cc713471d805a01bc497903903ae075484d86cb1c160a4c1018cbd0dfa09c44508e9a89af138c39687f70a7e0bc408782710816203a15ac14f001202c421981d5084e075c6d08d751cd6387407882b51d12426c15d8e0704ea0a4c38e8b24856b012c07881d503ae1f6416686cb12de263419282932136381a0a7c2b50012135c6ba80b11b4203c40a78e8908660754213842d03ae14bc1838dc305a2426c15d8e070526042c599488582162c9a15ac00909ae35d40588da101e200b40a78e89011a10cc0ea8427085a075c72c804d056a0b1c181820d0e12426c28c80290576381c02082931bbe225c1f88e7b09a6443c15689331d1a263444283250fae3a3a3acc1d5007e0e2c0df8140856b002426b8d75029e3a243ac820d0e3e02c46d080f1005a023421981d5084e075c384909b0a3200a415d8041112e0fc415a8e7a87e313ac1f848979bbe381c149842708623a2c1ce8381180d1d660a7800909ae3a240588da10866075421381d71c3a426c15d8e0704ea0a4c3ac48439b1a388470b87491b6d135e26b808c901f412c5aa47178cba195c2a645d98bb21bcc59c831316b51bce1878317168117665998b4d063a2d1a26bc6ff0ca2196c28c84ed090612943a08f828797229c45088cc829f02340a784e4872700c40168d8a86ef00fc1c942ad809a444c1e5414f884e10cc93182ba8013023421981d5084e075c156800921360aec2724009811a0ab43b18009099202c421981d5084e10c432d81d70e12426c15d814f1ab235846b78293006a292c26684d701f2258c6b58d7312821ccc29f91271ab6043c2ec815d14be140437784a5108620ba0a7c4270866075c0ea800921360aec15684c90162074c26e84db09aa37fc7328d99237a01d472882050526292c29f912712be259c0878dbf0bb60f5c5308b1b00f2) (ReplayFast.packedGroup 6 0x81c01685e9126224bc1eb910502ae284c4d082cb1cba38cc03b914123461b3c7438921023237842a7865d0ca2020c2928703008248ba03bc54f0cba19440418525074608f41d58e4900ee22547438725230e3822392c6510cb609a484580430e22226c270885f046a0e2c2dc41859c3e011c3eb85e9125e44144d08e5d0e4a40e48a083a103091c9638d87251d0e3a5c3f5c4e312a51f5e26784db09b2397474391351cfd0616497910503aa074c4d08e5d00c606140c647a385b21c845234157840e4a0481c8241047e02d4367815700251e762678ace8ebf197432b84d70a8512260e9848903a61e722fac1990d85170e71884d51c55135e032922c897325f44da448995fa07e4589447b83aa47c21ecc79f15fd097e32e86570a91086623d8dae837f387c6f98e5d1c9239b439384cf224903ae0df83d90eae00240758d5b00ba358c02d8d5f037e0f6412f826d1ace0e8c6ac8d65043235dc14b842708660b04218842d079e1e7c59b80c519ea341418b84891a05097e1ec800901d6356c02e81bf043235dc6ac805f1ad6358c02d8d5f1ac209c410d895f2072097c4de43d9801200540758d5b00ba06fc213843304320b046bb8d5900be35ac6b1805b1abe48146b0821b12be40e44e789bd1ace097e1d588951af908660df800901d6356c02f805d1ac6016c6b28433085a08641ec8d7906060b343eb825f111a36021ecc1bf001203ac6ad84d700b6357c02e8d6300be35ac6b383a3139e25cc4e28727008a482c25c84c90b7e099c6b94219837e00240758d5b00be35ac02e8d630e4e016c6af8d591aca1e7c02280150cae10b4218865b07b20a4c3f58d6104da359c1e783a30b861fdc10c8d730bda16fc69945c39ac63594219842d1af20c0c1668a3d1a3611ec4048d8089af008439484d687b306fc00480eb1ab6016c6af805d1ac6017c6b58d650f3e011432b865b064635e43fb82191ae617b42df80c716d108660df800904ce132410c4323859a49fc36542678dfe0084218865b0e521d7a10cc1bf001203ac6ad805b1abe01746b1805f1ad627bc4498d7c837f00240758d5b00be35ac02e8d630e4e016c6af8d591aca1e7c0108d75037e0b346bc82191ade13344f78d7d0e62099c3b191d31af61bd485c4267843235bc6b28d590f3e197421984270ca20b046bb8525052e140c4324219801203ac6ad805d1ac635943cf8d59037e0b342998d78837f356c02e8d651aea086413c80c7037d097e6af8d631ad6195c21684310cb635f41ec85f50b860eac68b41bf9ab6086402e8d63008a017c6b58727048225bc4c681bf1aee25b48448a4b1ac21c2c02d8d5f002a097c147823708060e2c6ae819115d5097e6ad805d1ac6011402f8d6b0e4e09044b7898d03a60c8c57e81f1081e2baa10ccbf3018a2bfa075c00901d635ac0318d5f1aca01946b182cb085a02bc2198301114d06fe14b87df064903ae057865d0cae12bc2a280eb0f46225c6b984951ab201e400480150866109c21881bf04be1c4416b84eb0956472c16085af073208da0dfc00900c2357c6ac8d65008a00546b082191aba06fc3a0827a837f07540df91f0843300d414982050232004c4af8a4b043235d41338d6681d700243d180611abe02bc6b281d3021603aa3f5c28f0fd5229e057879f03a6042c0ed8b1c912f02bc3cf80090216225c03087a38f46358a44bc5f7095e195c32d81d31abe17b40ed85bf1645203e37f875c8fd70a4c8b78d608f4700246b287271ab201e43cf80451f551e7e3cf8d8f01de35923cfc0fb01ea35623ced21116b11d1637080288e3b01447d54569921a123a24ec65d0cae194432d8d9705263d22194cdc30596387215acdfb173e381a0cbc8f71199053e32e84af226502c6219842d03ae074c06c853f060502562578cd88013053c1948d6f012a394402683cb016237fc6cc8009056a197432b85430a8a15a48848e19093a065c03a4569829e02541948d6f016200243a282b4879707540eb909b07250ca61948501016200240a78095056a023432e843303aa109c32b81d721360aec38e432983aa075c19483cb2136358224ec261016d0f2e213843304260aec1948d5901620a4c0468009029e025415a86ff03aa075c24e8d5d19b21d8c3fb872924f615a402083cb0052126c55a81430292100c138449d812a053c32e86570a86109c2198213057635640588293011a00240a78095056a1bfc0ea81d70ec61fdc394927b0ad20f2c24d84ef093a35cc0148ad515a61fac2ce8d81117e35ea1e5c4270ca21d741e58270865302c4004814f012a0ad419487458e822812194c0b1029e37fc0048095056a0ca46cb81d503ae1d1484d8d8a8e8b013404686ff016200c4037892f126644144d485c11b4e1d8c2b489a11b190ca61948745084e10cc10982bb181e109c2198213057602c40a78dff03aa075c3ce8029022a297a3cec4270866084c15d849d18191d16058814f0012025415a808d0cba195c328865b24c63d24026802d1bfe1bfc869806f1c1624bc3b191050e8917063ec856686530ca4497910501620a4c0a7808d0012025415a86ff0b82434c9318e0b0ec61d162b489a11bf515a621386510862196c2b491288e3b49ec2a145c1852607540eb909b1c010ca60588293029e37fc0048095056a0ca4026804b0092385c7008ded123a))) (q (ReplayFast.packedGroup 6 0x299c26a8e5d0a5a3a4418582d914c508be0df8da503ae075484d8e09006a01dc73680411aee37841178501056639742978dc500f2037402381a500d6023c4a089328567038c74381bf1b4a041c046871909aa01341578dc501ba2c2a157c1d703a60aba117c1d701c63a1c6bb81bf020e02346d281d3045e397438c84d5009a2c2c06e8dc5055f036416382ed226e28fc70f422f808237846bb81bf084e075c0ea909b1c12041c6d280e31d0e01dc73684310a5e371406e8b0b09ba39fc117870d1d260e741c08b04845f075c0ea909b1c1235dc0208de1037e369408380771cda109c21883f11d260e741c080ef1609041e0df808d1b4a038c74380771cda07540eb81d301b6041c6bb8dc50796107c03c804709ba39fc84d8e090dee08bc0208de1034a01ac498893f2112023c10e850107023a4c137c70d07e108be0ea81d700521b842b884a8837f01dc736843303aa109c0eb822f0212426c01e851b037d08be03b8e6d02a300f428d914e81c701dc736816300ee39b46d2808d01c63974297852d1b8a3a4403c8d7701ba011c0a882650f46387a0a8c0771cda1cb4046881305e1038e0e9841f011a12bc0a88e1f00b236946bb83cb09a639fc5e688ab01c5054632e8657129e47fc2a640e383ae075484d80ef016738246f08e49035601ac498892f211240e427392351d26222474b407780ee369401e81511b8a038c7048d55039a35dc01880e9008e08bc1348e1f04de3924059806f126224bc169908920723a1c27392351d26221c74b40b384de392403b8da5007a08bc1348e1f1aee05446e2804701d2038c704803109b613643eb8e871cfe37cc38191d1033e3784059806a84df35dc13784db09b23a1c4558e7e84df01dc6d2803d045e09a470f8d77055e05446e2804701d2038c70480311aaa0734037926d05a63a447438733100609bc178422f82a208ba157c15101c601dc6d2854f0866109c15e8113014509a60ea81d7041a0194014422f8cae19742a78544837f0af40554151837e01dc6d281511c66040c2a781e900ba387c72e8d77099e038c70480310e4e08ba0f4c65d0cae075c0e980d905e6150a0dfc0771b4a00f40a88e330206028c0ea81d703a6017c06c8029159a0bcc198832b1d220bc474387d1158d05460718e0900ee369421981d5084e075c18682bd0146036c6bb803102a2017c0df8029041a387c0f487d70a7e37cc2fa8e9083d3012c0718e09006201dc6d28433084e0c3415e80a301b6074c20f806f09c60f5c7438a13056506fe03b803d1b49054603b8da503aa075c72e81511c3e083402e81e882a301dc6d2843301c6109c18682bd02a2028e0eb803d014505460718e0901b635dc01884cf2211038e0ea81d72136135c17a8e1f00ee369401d81511cba1c440718df300b613046e28d771c66268407482af138e08cc49c826900e606c472440e382a2153c32e86570a8a01dc6d2803b03ae038c7198103055e028a071cd77029a0bd470f81511cba011426b854f03a603fc0df89ef1d2e13c4071841e89e3066403940e385ea387c0a88e5d09ae1c9c49783d7220a284c0718e8711161fa43a186f51d2513060a88e5d09ae0bd470f805b148a37120a8c0631be6017c6e28d77008a135c17a8e1f00ee3694219842d03a613c40a882af1c660c041658c81199213842608e7f199606840ad894489e337140748df309ae0bd470f80771b4a00ec2788e870e36449472482691c660b2c4ff87e912de25cc4c683d7064a01bc147802f13460e2c6f044f19be6371470f8433085a10c4271826b04da38cc1808e49079e0b2c1d18d1489af0bd470f80771b4a00ec2649263008a35dc26784db09b21f5c72e8e871cfe37cc02f8bcd239637146f080e9005e135c13687e10166392226bc705084e10c417fc8ab073208d217ac54f0cba195c87c80771b4a0bbe01d891c830b07540eb802880ef153c04180771b8a061417f82f51c3e0174046825d05dd0bfe0c2854f0cba194404185250992422a17ac1851aee03cc03b8dc50a9e07540eb82f51d0e426c016804b00de24bc88290390472074c02f805b1cba37cc0df8727137a12dc136815b17ad0bd60c280771b8a153c32e8651010614940ea81d70e7a426c845889b00be098e31284f2830b35dc01680f300ee35540e68e09030a3a1c26d86f704c6387c02585d500de0e1c17f42639c1235dc0c28e8709b601dc6e280830a9e07540eb820d00ba023417782631c9206c41758931211243cc4628de085df0bb402e8a390ebd061603b8dc50106061470f894f00ba00220c2c2ef0e0635dc2a7865d0ca2020c29286570862196c26484cf09b2061425490d11cba39fc812801500361cb485f85ad179d0bbe6bb804b005a03cc0e9806f125e441420f80e389c6268472e40779aee02bc2a7865d0106195c03b80e321ee0022071c0af0a9e197432b85490e4a392403b802d01c601e404181d5030a0bbc12e82650bd2382474389310dee422410e84e721e60dcc7498de100820bd2177c2ef008e28e426b80611cba37cc24a819f09e11c9603b80af0a9e197432b854904c602bc2a7865d0cae0bbc26b854480ef387c02380e300f2020c3d18e91030a17a48918076830b153c32e86510a4a132426784db09b239747438e7f0e0648bc86880150c26449a03bc07901c6011c70f81851be6) (q (ReplayFast.packedGroup 6 0x370c6d08009002a0f643a48e890ec61e7c022802d00de24bc88281bf0042109c328814d13a6019c7468735016a0b1c194c159029508163fd854482b31d8c47087f90f8902d6038801507b20114016806f125e4a0442e4013837e0024022879f00e210cc21681d3225a0e4c153806f126224bc844910508f6125419482c70602094418380610492004c7188e071b42370c6f8820504060a4c03c89210d8231fc0ac84b6802712543cf8009008a0e4c037892f250244148968719096e0e1c6da8d8b1bce01e405a815902b62aec00943878f3e0024022806f125e441438c84b7092a4a044988205070e36e46c78deb00f224840ac80b4870f0ee403883870fd213946cc447b9cb238ac24e89bb1c010ca6194879f072601c40df82a724a6002413a824f00c21e7c022839300e206fc153806f125e44140108e311c0e36846e18df104061d244e986fd1d123a341f8d0811d150a9e8968009002a170c15384d507b30f642678e6a854f39646cb84db1ca2139415343d989aa134c16b8e7a865306fc1948716879736d44f68e0a8783170c7158e311c6a1c548a14329837e0e4c3cf83290b8638ac9298e30865306fc88b80710ff61e7c442912d0f3e042c1e041bf8012019402f81bf04ea0ca408783d887832c941898b308653002400a807105ff137c14c425f8e421b2c12082d91b7106fe03881bf09be0cc20dfc00900ca097c13c805f00c6011400a879f021e0bfc0df83291b86136c6df4329899201c419484db09ba37bc6cc8e19202639940168079059616bc0ab8ddb125e1f82194cda11be238741948e6b005a01e426c81571cf624bc3ac87e11bbd06fe02f806300ca01141e08da11be2370c70e8329037d0f06022806500c6017c08b865d0cae0f042a441179b7e37bc6cc8e19071600b403c82cb022d0f0601080710ec61c2c39986ef00be018c03280450fd20f046db8db31b0a1c6c016806f125e0f5c81c8a1323821d0c6e586f5104a37221e0c06300ca195c32881d3071624bc81c8b9f1bd2107c0ed819909c22bb435b840909110e2e03985e9045d0bfe216800900be10cc032830100c600840388e131b7238c46c78deb1c5a1c6c01684db24da17a471a892f07ae1d8c39990391426470471c91d31c6e1bd43a187c70fca1f144708e3a84bf002402f879f05fe38c41e08e2d04be136c1c543c19b1e002402f8db900ca384c0228071071e17942968e34871f1324198c51921150bfe004805f00ca1e7c17f832914fa0cc41c5c05f097e14b40878b2c866329f426d852d1c320b2c6df42ff885a002402f843300ca0c043cf888485eb210c70942f1897e019a0a9c03b02a50ace2ce837f17710abe3848e0509ba083432e81d50cae194432d81d7008209a40148f4900c21c646f381a10b7e015c4e189eb212e404c256826d8a3213ca117c1991b11054e38582b9046505060e990ff0911042628e914e8167454c575408d901a1bfc3ca4085901a1bfc5d1407783aa075c3a24071811a132403b8e6d0866075421381d709da137c2758e871cba39fc6bb871900e2369428d8151007a02ac06d81050212371471982bd0366426c039892f207244145cf80571c3e01846f9407180ee39b40468d7709d639fc0598de1035a021470487110086075c0ea909b005a137c72e804d09da3a1c38c84c903a601c449783d72072441450983c100ae250c2dd8df31d26016c0308dc51c3e2e7c4de8e330742217c0e5818681670214704804300ee39b40468d77005a137c72e804d09d639fc2768e8709920754059807107ae284c4a1838f1d2502ce02180771cda02346bb84eb1cfe07540c781b702820e2c72440859aee00b40598de1008201dc736808d1aee00b40598de109da3a1c37b84df1cba1c642758e7f0992054c7498943141a021450490891be6063c431821c82a702cc6f080771cda02346bb84ed1d0e1bdc26f8e5d03aa16dc0a1818f141102ce03b8e6d011a35dc2768e870dee137c72e84eb1cfe06b4504408d80ee39b404680150ef202cc6e2805f00b639746bb8df309aa134c7438e7f02c61c0c5e691cb1b4a12ac6f08e9304da00b42cd81190326382437e838102a502ce1178e1f0ef20234022801500ee39b41578df300c635dc72e84d509a63a1c73f8163179a472c6d2802d01ba09b445580b284db2f343818163084e10c417f8433084e10c4135826d05820e644d142af811a005403b8e6d055e35dc018802d1c1236943888936855f01dc73682b3011a011403b8e6d055e05446d2807903b635dc1788f93125d0bc60468045002a0cc2157c2af045e023400a80771cda0bd4178433180d61f840c781a11bc211ec73f42f582c624dc084871104e90bc604680451aee0664035892f2502076c2de8da48567036c0a880df1b490abe0e981db17ad08be3bc808d008a005403b8e6d084e10c402e806500c2371472e8d771be613542698e871cfe058c381872f179a472c6d284a91bc23a4c01680dd032608bc455875d1c920e642c2837f165108be13082fb1c1106fe01685e900f2045e0ab892e820f0b2c0cf83a3022e448c11f40e38e0a204c135875c811b35dc0718e8703ae07541178029041a387c38d8107037e023403b8e6d00960acc6e2852f1cba135415742b383ae07541178029041a387c08381bf1b4a038c74380771cda10cc21680af01ba) (ReplayFast.packedGroup 6 0xb486982ad1c6a38e43b1872902960ca632e865702b20b5e06a854480cf01c415781531c56097c02681d700ce148c055914f051e0ae406d8dfd00de24c4844924f22010ad603882af04ce000214cc2af02a638ac12f877884cf13b414c425f8992133c5054153855e01c412f81531c5e136417f8e2c84bf0ad402f8db9055e09a4709804b000201c416b8e2f09d2099c71a85e504be363c4b9806707ae49b40378e2d01b6042216bc2b500be36e4157826900c637ac709804b040e074c0d082d30f3e363c039802d00f217944988e350a5a043c26284bf16c22c8453490c485a700049158070856b0004038922b00110abe00a803d00110a9e0fc8b6a845f1c9c70141538e8200020a3c6ff00af109c32887630fee1bbc1c787c480272c140958aea800301c40098001004b132441140018002004c718807103aa075c384803d0a46208c25680ab229e0a3c15c80db1c0e00c40128e1d041a09a40148e59008a0174030806f1b8637c4498892f2112441488089ed13a61bf47448e8d0e260fc2012c03101b6012c0378931125e422481c91010d961b0437e8e8913ea3a2c6e185ad020a14fc2794001802601c40eb80570002051c01580310a4602ac10282b90049051e00080570026054c0df814682a7004c02b8153037f00f413441538026015c00081bf00e207540eb909b040a01d47378e2d1c321bdc0a942058e12429a0dfc071002a0114032805f05fe38b40df8e18828f14b470c804b028e14b429f81bf9b7e039c93089fe82a7012c1e241478a5a38b2000c013007a004c038852300ae09a4000801300e207540eb80ab229e0a3c15c80db04ea051c4dd896707ae01bc0228a7b0051051e8a780db00e2075c05582b9051e09a46fe8dfb0fd2012c191806f1c1624bc81c89ff02a5000602b801300e2075c000802b0062019c13480ff0fd2148c055828f057237ec19181471f16054e29f81be80af004c038805702a608140158031005e0734117854f0a46075c05582b91b9e1c2441184ad0b5e13ca117c07103ae148c11780ab057200946e78709095a0b5c2db8e05055e383415a91191285081603881d7007a081406d80a4840b081401e925300e2075c728851d021204140558dbd051e0ae40238e0100de25844dd4205807a03fc102893100de01cc026804b008e01246de8e171bda0b3c1de81b11c81081684480ff0a9e01c432e86570ca2196c0eb87090a46208c25680ab09e616b414782b913763d24706804d0e321bd40378a372445054e03881d71c5601340a9806700de24c41eb90891426081429180ab1b764622102c071051e0ae44dd8dfc80cf075c03340a58a46029202bc01300ae054e06d80710a4600f48a740578026015c1068153040a494c72f87150fa601c40ea81d7007a00a40e680450b6108be29181d7037e02940558105057201d2102c20d00e207540eb802b000600c40a381cd22be06fc02e8028839b197432b86510cb6075c05c8f48828f075c0a341bf83ae02e46da4153802601c40eb83c100cf00ac0a94057802601c40eb80570e36019c71581bf2286054e01880b91bf9019e02b871b0026019c72f8153037f00ac8a1415380ce355c025808300e207340eb81530a3a042405581050572371c705803105a601ba0a9c0671cbe01c40eb8e6f0fd20ee40a3ce0b01730ae405ac5230155019e38d804b0969015e009807103ae384c70b8e21009a1f4c1dc8dfb0e16054c15c803b04f208dc055838d0a3a388c70c86f5028d004e03880090f3e005402281bf0026017402d8067016a081405c8d8d1c2e37a4710802d0e32434c0378e19125e441402b82d71c3502e6004801300ba019c03881bf016a081402d80450f3e1c6c117802d1b1e365c6c480b91b4e330c89286f51b26222c6d4422f8e360024022879f00de24bc81c8f0f045e0b348a18e2a845f1c6c3cf91431cbd081600480450f3e38c46d08e1d1d1200b437840b58012005415380b507b2396205ac4d5070d019e00985330012004c02e81bf0f3e08140338e591b423874016910880cf06fc00980b5040a08bc03887630012016c02e80210f3e109c32880670e32450c01680b90e620ca2033c1bf001201143cf8e2b1ca21fa4033422f8012016c02e8045058e03141da8e591c2e08bc78743b5801201143cf83b51b423874016872724d10ed600480450f3e0ed41178f0f1c261fa458a422f801201143cf897307ae01bc039802d045d0ed66cc8e19005a498478742058f3a39ac26a8e50817336846c48d8d1b5613544f740b580e21fec3e380090026016c02e81bf008a1e7c0e98067016a00b401783931b4236246c68d8709aa1c648928d930eb213cc20f40b58f3e002402281bf002601743e380710ff6019c00a80b507b2442470e40679cb2365c728802d09b60ed2009c1bf001201143cf80710cba195c009870b00ce39647158dbd1b2e01e41c385e9125e40e49408b9f1c2e02e416382d11cbe1d8c39a9129040a45443b18021084e19441c7c3290717195c21684310cb620bc45f88e6870f136c1c78e5080cf0024022879f00ce135438c838700c2281c38c84d51b0a44ec1c5438789aa002402280b5005a363c6c28a431b1902d638c84d50f3e450a033c009008a00543cf80711c6236846e1802d07b201bc497903900ce37c40308e1d0e4e27d2033c0711c62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef601787e08777110c79843b78e064282140c121076d074602891b48237074408d420984120a02194c68106510b4e22b82d283db1a140f641cd888a07320a9c69102a5053e335814e82831a5c0a043b98882467a1dac66d1f690ea60318a0e8727118c58c40d78d26035a05cc70b01710e4602191b8871f0194904438d8086268a1c3c46324410ca622e88da85fb111417ac13d10ae0e6216bc24722ed0b4e33e869a83db13dc2b6854881af11b406b81ec858b1ecc47f80ac857340ac46e88d90c7e0ea44d242b581960432157c345091d0ab6488906e85331a4c12fc0cb206109562fc9050845f119c1e4421988a21e6c18b8832840b1a5423888e6839b212c46541bf8882118c8e141858f6202b20acc4430ed60e5a0a9c7bd10da238a0a8c42b08420d0c3c682c0829f13dc2b68524829721bc458414790de238a08bc05d22c1043e3c990da82131edc37741058ade0f32075c86d24a102e601d82b9046d02d627b865f0a2e1522058c5130a3e197a052c7070259025601886f7141101ce2ce8381026101be38184e3245e019425590af00cf19bc27b916680af07cc589402580c6254c012405387020872012c5db0b9d0006038800101d6014c012922b1ad500960128067029d014e000802500ae03ac038805309e6208a029c001004a35bc6ba8d650fd2019c6ad80ed01d601c40eb805304d2358c1658b9f12de148c4c680ab051e0c92029c03d01d500960008067085a014c91c802501d600f40c24053800203ac0b1800100ce03ac038805300de08146b5406f8cba195c8634053800235d4037802501d601c428e80671ab6015c6b98657085a1d8c29687350ff61f146b5825720fa014c2688719226e271450989431af61c1c7c882b9117e09ec1df88e680df00040338d5b00ae35cc6b280711ac601440378d6b00e635d42688a4280e700040b180ea80df08140754025800203ac0388025000203ac038801505ae0422033c00101d601c4033801500de0414084406f8002019c02f8d6b00ae35cc02d8d5f0b7e01746b187270cae196c2f680451aca01c43288d6f099646048ee89ef1af2271c4e28d7d0c1a284c39883bb139e0b1c6b3815911161ad46c08d7b0d46250c6768d4b0eb635d2033c057000235cc07581d300de45a416380951ade01cc6b180b11ad6132c0334073812a01bc05a8072812b01bc000815101d501ce00080eb0cba195c0df854280df015c0008d7301d6195c32881051ade1adc35281d503ae00f454f802880af00040388057104603aa033c059045d015e00080eb00e21c2401e85230c4a12b2000c07100020abc02b80670e82099c5024067855e0004038865d0866195c216826900ce002402f8301012a0ad42a4406780ae1324411807080af01c400082af04ce197432b80b90a8602e4038800100ae019c397820d055e1bfc3b182c50ddd019e03980b900ae0abc038806704260732033c0b900e6385c02580671ca203fc02b82af00e2000437f8e01006201bc49790390d96397c3b1872910460b143778e51055e01c400086ff0cae148c25684ef231a029472a40b985a6015a052c6a5153d0256010872d028d015e02b806700e600243cf8045004201c400086ff1b2e00b4037892f2072445c02e8e170d96397c3b187f70e521bbc0a5815280af0abc033807300121e7c04a805700e2000437f922e812b0114728826900c6017c08b40578a020024010879f00ce0abc03880010dfe10cc21680a5012a1cb4134805f0602043c5a4805714f9025600480450f3e01cc033800100e2365c12f802d00de24cc4d48094814b140400480450f3e01cc033800100e2138c6cb802d00de24cc4d48299012b170472f407380ce0abc000807103aa12bc0268095005a00bc13380a500121e7c1c98d871b322f3429e8d9f1b2606dc039892f126624d488289a9213a48046d5872b0172226c0a4850106e617046d3832904320fa205cc001014a0254016802f1b0e2f346cf804d0f3e0e4c29e8d93036e01cc4979105240236ac395893513d640e403882af04ce366400484af00ce166c305860f0b7e1a8c6c48daf00b6018419482ac814b01c400082af012a099c01880670dfe029403a80ff104613bc2918e05095a166c0d986a500e6421c49a40a580e20abc0eb80b8812b0abc000807104ce029404a40b583ae074c17e805d01b10296157825500e20004052804d01b601bc4989089095e0b1437f81d72212450c36080b500e21d8c14782b9220244a46fd42d783a632fa052c1d701490b1639487f70ec61bb437d814b04be054c2bb810884ab01c4000829904a9052e3b184270ca20e2c470814a8533002401086ff0e521d8c37784310cb617bc01087290ec6109c328888d02950956026879f00de24d484e892f220a40e44988009092a019c157807100021bfc32e84330cae10b4328865b05320c1c156872f00c2450c36086d10e3e369c8468df5040601e41e5892104c20e4408c825506e60b141d0819f07c90a663cf800900ba0a62156c4af05ea29f41dd4299a212450c38f8e2084bf008437f8433085a1d8c3fb87290dde1d7412f87c502a614cc124830084bf195c21684310cb6219c4738899105d054e32e865705ae1f12033c0710532019c277800080cf0ad47168071055e054c715825f0002109c3288e2f00ce00243cf8d8f0042) (ReplayFast.packedGroup 6 0xd5a5d4c45702c914d68e2848c846314d411888ca8917117c2454b1b8882117c58d4ba788822bb23d4c437087233f216ad02b11721ea416a4ba59da63b542688ece926b033c49a802897471cdc88645a38256168a5cfc27f0876246a5b4c34d22b92d86385827a86f3279448d8379053d2d561b0850a821f111c0874b4d886e30e239dc4470e752d2622384349687103c3ab8278897f23dc576446b88d61a4425f87b711d52d061ef83b0897f1a4437784bf0f7a23aa59ec88123ad20b6416859706e100ee3c5803b11952cee1b783d0870b0d841c24b3798aa2cce4788c7890c3192c4304b3188ae059442d815522b503e659880f901fe3aba598cf2d01e23bc2218c43122991f063cb88d682cb19f43e0416182ca002c0b04b2d903e14cc40b4b2390922522590c12b18d909ce105820d04e52c7630f887711692c6e486848b87ea122a576c671219d2b8e11080a1057d2b5e0e986930ce613dc32f85a71291290e48b8a4295ab118c82f4ad3867e118c21f915495a305545124acf8f122322566c849131d2b1e22584511a692aee0758a698ce629a2453c789114d282e4248a0a8fdb1cf43b787ec85e702b41798a2694fb118488a4a698f1e299e42388c88f5f11ac3d74a638ce6436c46687810f1e45924c5c6730f12262a17bc84905ed298642488c894bf374c6eb891a94971a4c523c4212061291606d840b06ad290e205848a947f1dbc3ba90db18c928f63ad827885af0db416b42f78c4e22da03fc2f700fd28e6229879b0cfa1b5a14ec41b06ea0a7251bc21304f5289622b885b22b60b4a50fc25106010f0e1e1830094270db421a44178e0a08d2171c83f22990b7e171841705bd229e3da88a6941f213445b4a0b8c4e22c2504c72b1105281e02191ce940b0cec230848a80770b0415e803b24292806222901c93ff00ec01c83949077118419d82ac906f111420091ba8d8b20ec362883693eb11841e049ef88720a7a151c439054527b64f282a291bf43ac46f49d5873200fc1cb4715844a1c524e9c44510ae19c44684933a35e0c12181c20f041a0c0a068c0d113a5237e1ca870f04651d0e31787428f83216c46f417d8f761f04377417982fa05e401440619266018418049d3860a48c41288028926724cc18349c78ce6065e222884b032d04163398789020913d68b88c1480ff01fc27a491d8ce6436c3c0891c938b14dc2e249c38b2e197a49dc0890eea199c3ff493788d624ea387c3950e1e0e623bcc6930ef11e9e03181888c8f13dc2b785490f4e24da2e0c5c11386347a2f2c3970e161792285c2a3064e25fc32389af0a1526ee33989ba93870c541888d0693771e2446849a98ea609da15cc45b13020ae238fc1390e3d1b6611e823b0db10b56229902b13260b544d2490588ca24124d1c27f0539268648187f8931f184c817498b879a262601e917a92fb18bc3aa88b692d32444246496188b61e6c170495188c640c24a7c4c30a852516349903e92871d5c40f49398aea1d0a49bc56f0a921eb48e64905920a1c623ffc55b0632116c3cd87fe918b1edc462493582da3cda499c7c1248e0c023c3c1730f0d24761028f99015923fe425894891b3118c24648c58f7a2112461cc790f3630a2455c0cf1e6d229e2b7881a9133165443488410bd1225e3bf92449113187c2f8488586ce0f3a43fc63500b640c243dd02b05a5219627b854c90c712ec34585428b9f1a2c2e747498e923c9a42fc69102a6042447447418d2618d43a0903090bb067c77b484f8c3e0722116c22d02b1210e19f849090133f3c7e587c91f991fe643882048fd319f41ec47e58bfa41423f0c98113260b7446a83ae8faf053431a47b38cae239a34dc69508e21a6a3d7c88111d51ea631f88da8f4711143cfc9090e251e7621c8c148ef310a41b480cf20611dae3c589090399037679080dd1e750b5616a88d88ebf1a2c1c747598e62220a3a4c0dd1dcd04ce31781328e8b23dc83947438eaa13ca0c5c8f710e2062c466474182ce033a397c78d057d1cb61458bd08b9f173c2f647258ce6319238fc22507350b0e21582c28e331ec43794717815e0b6a38ac13907291c4e3c490da837b06f431a41338eb622da097c4bb0a8d00160998005025d035e0b880d68e23192c80c46fb850e10d237bc443045a213c1cb42b985720b7237ac16d1185034e40d88150eae0d4a067c0d3019d1bce34888e885ab106c16a83ae81a3035406846f183aa0da482646d1845604e41cd46c19f623df41d18fe08d6f018412b46a38d2a40fa34dca0100ba428a32ec3150642349a306c42f084a0e5a305c63520a606222fac62f116d17a61b5882e8bcb0e5c1cc803f0465175657186ee897f21fc25f45cf8cb2150a2e1d05b227210d22e0c315063633e22dec03b240914f6226853c8b6f017492345ad91fe061229ec44b1a31147e1b584348a27275451244f1886a416c274c2870ddd137e01e84ac89af008c0c444c191da41ca146c07f051912fe43d86ee84a7094c1e844b790d621d437744b58f4e1eb4377449d843e09ea244c68b0a9111ee3d487af0ddd0fc622d914485f700dc17d421991e20862039c03700e5041e025810687d3134c56b43d988b640a21e5c463055d095633b825480df09a4037405783de015a029c6fd00a50f2618a86f2878b165c8f443c18882470a1dfc201246d)) (q (ReplayFast.packedGroup 6 0x3e841be90209b3f3fcc4a992731efe0e8c7d94d4991b2124421f835696cb35245b1855116c935262af85591a91366646c841e96bf15742b18b5e9b2f01d4804837d1fc1364e1c7887724e5363e21e8d590919363689886c49b1311044654d8792262332308c6690c2240ba00bc017002a2cda6bcc36115a1201e22088069aef15cc87a4b9d86ce0fb45ce4d5b921a46da4d6c84b1ab5253e319894f0cc62c3c4d68d871612362458b88f3109225245808853162a35e46bb8663161e361c58489d3160a0f741f18b0715d625145954d77929e198c5878853162a361c584894f0cc62c3c4248949160210e46c48b1708a223cc319831d090226c481583d91aed362e18e84809b13295c4a78abb91ee2aea6c3c6631b0b2e9c5874d7d83a6019a6bdc44112221c4a6bcc76f07e235de5818d7583d62caa6b9c3dd09012e9e4868ba69adf11bc47249ad8cc62c3c4a7849b1616157458a88538f121eee4848a608e3f1e3c42988d08cff22e413f89ad07b104ce207813287d300c41f442f3888e0bca22ac4550cfd0b5e1fb82d680a7100c38f4037806e014a1e5c43f07951cb63dd872c9ad710cc000876f084e0b02380c03100e9055e02781568daf115c36b422d8e0208b26b3cbd703e62db26b2c6790cf6321a6b1cbdf05a62fba680cd01151d358600e80150155159e09a8566996319e433d8677196134de2fc8d3699db1a2c2f64ceb8ca633b226fc52309bd339617385ea99c733ac67185f919c933ae30185ff19d5225e3778287112d357e36d84c69abb196432785b89ab711144684d59885210841cb4d57823e050a6aac62f09e5354e21e913e80af1a5c02b494f8cca2c322cbc68b129d159e2cb85669a97352c60583151809352e18d8311183d21164228afe9a7b422c25290d90e1a0e6a69ac1fd16d934ce38184aa844b0894020839a9483115c52083b2978734cc5e186011a7934ce30285f91789230e332866318c1015e8ac80570d2e456457e405780ae2baa422c1f717ad0406222884511a103de46190fd01ee04047514d278f0a1e242564d1b869e044a68cc20b041a09da1cec429073933fe1058cfe9a2f12a400d86ee9a2b0274014495592aa1aaa2b3c3692419144e289856681b3005c00a80d89a1b31341008b0a9a0f2fe41008afe9a0b2fe40fc8bd69a0704d40c64d0183f229da67fc20d04e133f662781f917c90a9e1538cfd17c20a9e0ff82a699fb07cc5bb47098e12129226fc70909bd32ee09c8135019d32de34b83bf21ba2c22442c559189d017602d805d11092cae87f8b0903f22bf2592cb25198e2cac65d4b25996e2c9267ac44b075d33ce07886c296570c445954ced8cb21532592cb25164d32de18d8315196d336633b85c489af007426b4b25861e2c92665c341021614cc08a4cc981964892661c01f002a052265fc0cb244d19fe33f815b03b931fe27b809f0ae242ca204c471081125ee861897b07b1317633886910926232446790e708421ef44744a618ce2298255dc1530d222aec3c08492981b11a414c4bab88a2113c6594b4d8196289a55dca631576108447342af88ca10fc15749a993522ffa59bc62720ee072a522c45f078128fe20583b89353102c4d4425f8d26118c12f49a9935212424fac247206526a601f834b162524ee1b08b9e92471bfc38388ae923b0fe41238923045d1fe638582368e931d3c45a472586e210d21e3c4710ff20c240c44371878e0dc2382c7db1ddd05963a48f3c807f2ffc3828a9f179a43740b28725007d230e87e8ea701ea3b42392c4710e820884392482b905603dc07e8ea490573c8c0778ede8e4b0814433840f0d2a40fc0568a27059e11c44d4885e8e0b00fc0b28465087e31fa1c4c023003e0362179c791044f211c465403f97fe036c0b28227179a0bcc51380ad21ba1a5481f82cf08e218d40b3820503a600fc222838920b6033a01fd0dd081e1c944158705112608dc01f81ca9057103c13c4725881e09c2179c2f306b110260e9905b1239089e0b280db088211945d591590772123c204822686e304841b8438988060894138437190560dc2114c22904ed089e839835682cb31ec1138bcd03d60e2463c8725044e2cdc5e689f5118630a4223810f18ca156c49d903f188e0c8454f8165080e212c368877907762ffa0b2c451169a30e41ee8361090226c44da902b05aa24ac0b288590fe231cc3b7861f119e19348cc493b8c9619d4467876f04311c961138bcd03d60e243ce8c1518f20c841138b37179a27d445c88c3185209fc349903f188e0ae44d8910707ba30e48768445109631b4466893b0e4927d611390dc81ab03541824843881e07221c4cc55044f29141c4822689eb10244214389881a31742484227948a31e45d589f5197a110460a8a3f0712311c22b88b901b630a43cd831904fe32fc61c83ff236212442148357182a28fc06d8c0d109623341cb81330ce6089c20f858b09ea02a43ca85610ec63caa65fc27f06c210ec15b80df064d32f60e78bea981b305406d90db039a13d40548c391b4630325d5c441148a036c231848d091e10245d54a45948a11048ac846318ff123c62ec33f17fd29168ac81eb08824564231848f148a11048b6848c981b10ec1b08326979f18bc20f42d782d20b5a5e6cc5503ea2faa4dcc9b905a528e613f8a389773056c5124bab83d6) (q (ReplayFast.packedGroup 6 0x3e4468893006e00ba005c163099225ac13280fd010a002c02084ab0952099c2cd8501001e00de0d881b51ded003e007803109ce258c4b3894107ae00dc269804d1fa63cbc078806a806f00c47e38f2901e20a4c881806a801f0df437e8edb1d5e3c0410d8293006a258c4b2819d1432250451983a102ba20e475986d3059e1dec3e68f02801704c4070807300163b047578033006e06744b2800f23d5002e018800b09cd01ce77b8ff31fa63d9c797804d0341003e22589651466252c4af86fd047221640058d7f1b063b6c7608eaf08ee167403982931072003c08c83650da63b141d990ad132a0b1c104891a8017259c1eb896512960fa47e38f5f1e5201cc078800b05f5021680b8f0509a63fe2023c4c90e06221c3958893111a1d740238015003601040428d9304ae491c0ab84b710162004145903d0eda35748684085911a224c0178047008204c4443889500860e6c01e802b002a1c0c39584c90eba05941db880b10020afc04280fd03563c147808edb06fa0a5465c41ab81ba134c02690171fa63d9c79781a181e20bea06ecfc71f5a3ca46798ff6810b1c0c395875d1002202c4468893005e04c444a84af12a614bc04281c7060a15f45c88b9315de0c4406e416582620e6c2648157095e254c26381c710ee2e545cb8d971b3e1364782837d1d91055e0ab81651fe6133c800416589a613647f841579dee3bc42658ee8826304c477b81af1d8104c60db81ab1ecd03f67648f9d09a63e32070c37b06fa3daa042c7030e561d7440088130f8e22347748f011db63c0c4a9852f0ec23b14759804f010a364c765408585a21c84120927d21f5011e44688930e56221c381802f01fa13243ae84ab095219bc0428ef7202e3fcc03789531f663dfc0cf83a301c2011c2a783cd0262096c7ce8031033904c61d1819f00963f4c40d853f1e860b2c083823f006225c47ce909d23fa105a070c5190a4620343fb90011e5e3f4c80a80f3005a1b0a042c4c90e0612a444688930e56221c01780fd0eba021426c81b701c2011c28c85230fee3fc47e480f91e5a401c037802d0d863ec2023c0e10e0612a4395875d005e2254443888d0ade1cac3ae8ff1008e3f2440d895300de14fc7be86c11f620f947a08049133a0b2c7cd40e18e0612ac254866f0e561d740178895110e22341db880d1fe240241e6895300de096c3608701033a01d2042c703095612a4337872b0eba00bc443888d1e0a3ba403789531d963b140d18055074603841db808510060f34781825b0e423b241be83e521de4502070c88d00de3b2c4a98ec500aa1c0c25584a90cde1cac3ae87c71db6038428c922b0fee1e3475780f91e0645bc19182931d9103864468ecb005e3b6c4a98ec507460154381872b0eba1f1c78080e10a7e20047598ef1079a0b2c076823f12de2634192828f052a16f476440e19db63b2c40d8f03214e14bc2c282cd1d5e3acc18280e1164d03f6264875d0f8e12ac254859b0a0203f426584d31e0a3bc40b18267076e20047578f011db63c0c14b86f90ec21dec50d8a1d1466249c90f8ec90416105c1198373088620e4160882109d103f677b84cf0ade4002074cabd157e0f7455c40918cde2d9c4c786530b22443481e842f08560f3c4748882808f0dcc11a8d96805f00bc2648895110e22347f588931fc61c0c0238041008600f47ad8f891dce00dc26989671fb60f5c4a98091077a3dda023c4c90e563b9c26c84d31fc23f6c85382ff0a5e254c0378f2701223f9c79e8f771f5200b40238079034201ac498892f2112055c10d82cb026100be44a888d1dce224c44688951fc6080c7bb81a101d23c9c1758893111a22547f182031eee00bc7ed85bf009249da074c893111a22547f182031eee00bc7ed85bf00920684074923f096503a6446889502c603f47f0402f9126223444a8fe304063ddc0d08e4d0e06221c39584e3070212ac3d2802f0122058c7f080e91e7a017c03384c681233c9c0b280f30a5e3f82017c88d112a224c44382031fc63ddc0d084e3070201bc7d487a50a020124381872b005e3f8485382ff0a5e3c9c7f38f3d005a01e40368931127e024414d829702633e240718fbe805f2234449872b110e2254381820309c63f8c7bb81a107021e942a7802f0a0212ac72681310a4614547f3909f0bc6131c02f853b1e7a3fa439087cb0ec20b6428987a082631c0c271888d1126221c44a82031fc63ddc0d0838109561cac3d2802f0b5219bc0248e4d1e4e0f3401680b100da178c49784c72502017c29d8f3d24aa3fa2017cfe31eee06841c084ab0cde3fac17380491c9a071c7ad8b671aba263c53a8af9005e046432984c700da2e8c02f8931223a423c3b1813100e631fc1b9838d1f110e067f5804100860e6c0e38f5b1f120e045db42e78b36167425580411eb5080e44a888d04061fac7ed4203912a221c4468feb11263f8c381804d04063ea4173859b0b3a3d6c02084ad095614042768fe11fc603f4352856485cf223444a804d04063ea417390a513d10b9e4468895009a080c3078fa884072254443888d1fd61c0c173875b04ca1d5c1308fbf1f121bf401882031e4e058c01e88231fc212a47f380ff0fc60a545b1809f1a15183e44a888d11263f8c4eb804d0366183c3528fe102c63c9c0168aaa9b4720e4366921a9b1b0df46c684e69b43) (ReplayFast.packedGroup 6 0x3adc0c88ec2865b2f0c19643658e1604b2177c2ef00110cc600c91a6865b34fc6a085fd178d0c9667e8c64864730543ba8c7885ff2f640fc8c0a85f70a0c16842eb8192489a173c283065e0c1a168c46d0a710b362ae80ff07b10b0634780b4837b06f446c42b38d2a099214dc90d021d0a5e18c845b1735095e22f8256852b19e41ec429388c600aa135c3471d29099e2be854684cb23f4870426186722c6a12dc90d0399095e1f5835c84830a0421a423f8a6a124211ac45b0cfd08ce2209154844b0334182421d88c2419a10dc77507e1082633691948407080c23e84791f91080e7f0847f1f7103761ff80dc816b032405a41e191fa41ba0e8c90d0fcd071e23283c0836f23dc8fc41af96ca155c5af41ab914a224c10241a3a0fa3e9a0d0c4470f16232a0cfc44714690656231883682bb10f40ae416588e248820b1c84b02c311141cc415d86ce0fac1cc415786ce0fac22f83ce8263118c4e041198eaa207a083c405043e0e6a01ac679006903fe86a86aa81fb19ac2b690f481f301e420f40df81be039475640f19d6203bc78340ed8a661af2073c32d20c9038e231889c81c30d4474c40dd86a2124206cc6730b1502ee346865e816b11b481840938d0a197a019c43d006502460f98b82810b1b6c371879480f31a2435c407390ae2e72037c55119f901ae6828bfe806f19b401b405fa2b2015c5894055a1ba32dc589404f96562f34589404d854e2e04024cbeb03e23152023c8730bd500de2208d86806b23cc83d4033922e1004502402d885e0f0a015c43f068e123a007c4450cda41fa005c68908c618d2002c4f72121000e0238757099200bc44a88871126223400280030016003c80b8fb312d609940ab8ef71f3a3f4c4a9802d00de067c07f804900820bec7b3400f8016132426c8157006a00ac4a9802d0346003a015c2611d95003e26c84c91d963b241c7806f06fa0894020802b1d82071c30891568017132480090091f6225ac13281571de21c0403a8fc912a601bc0db84e7005a00f44b3804901f23382001c005112622340ab8005112622340018e751d0a13646c04003911a224c4438005006a002c2648953005a0154023802f0e06000c77b90011f3a067c02182ab04d6166c7e9803301fe0dcc1bf82371ece0a3c2d480bb0a7600dc80a4003911a224c4438005006a002c2648953005a011c01787030e56068c02684d900ea082c155908b04d6166c7e4803306fe3d942d4800f098e017c05d853b1e82401c07381070e42000c38e404d911a224c4438005006a002c2648953005a0154023802f0e061cac7788ec90416010c155908b04d6166c76d803306e60dfc11b8ec1051e16a4026800f90d2178c00786ee809b131c02f80bb0a763acc78180ed006f1f64191403387460f944ce8033207227ca01ad01720121364782400b805e223444980050992254c01683a30e060df437e800b0956166c01983e503462172019c99f133a452c81c8da2805b3df47bf84d91d8900ae09881c7177e15745de400f89f2427a005c02b008204c40ce4005801e001429784c912a6011c0178895110e1cac449888d00163a846fc8e851b9a068c019806f1c4e36041d1802d020e067471d80e31c2100ce7428df903463a84328865b044a01040e38de50b720aca005c4c9000a14ac297872b0016005429684c70bba149c32f80b50ce24342005c06f0015003e002852f0992254c0b180470eae00bc4438893111a3cbc7998f0d1e12068c0278eaf001e3c544b5826500de3c44790804101ce0bec785400f82c6224c4468f2f005e132400289531e1a068c6d788871e6608e41d1800b0056010c0ce8f10801714ac4a98703112a221c3958893111a12ac25482670a2e144484f898f216200842968090800b223444988870e0600bc02387570016058c042800f000a00d4025804d005a00cc4b6897321120f5c0394033800a22344498163009a221c381802f008e1d5c007800b006600b401a804b010a132415580fd09ce259c1eb80ef00d500ce002888d1126058c026802d110e1c0c01780470eae003c00580350066140402580850e56166c251807900d624c449f90892296139c07e826b006e1b2c3628373046e0a3c0ae809309a63d0c2999014812703742998f3e80f300b426480f1006e038c6c680fc80e701ac27380f101fa09ac01b404d9e5e134c79440379fa6134c7e34033810a132439590d10952422c2cd802b008203f40ce84e701c2357437e83a112be25944b3903914660f5c41c86cd104200cc68b40359f66134c7d640338056012c120806b058e036c2c586850c22220c3db80ad01b21532002c00f111a224c44380850e0600bc02387570016058c26488950e563bdc7578ee90066038c07e837d0dfa00d410e896312ca25044a58a33006e4344254859b008200147604037806a140428c8f01053600dc03c8092806f14446c08eb3006e3b0402084ab0a62427a01bc59d0d8900ce76587271d5e3bdc26482711db60cc4155908b1e02166c28085170a220a5c0268ec5006e3b045b3898f00660dfc2c9807307420464759805b0396062208cc1d102ba25044b74073a1e226f201bcd81006e427a026c5bf139e0e8c4b8919d213a27ac0b0819503f2182201bcedb023a179c23c803700b607840c683a115f626f201bceaf1db603d439390451d65)))) (q (q (ReplayFast.packedGroup 6 0xb62c78613060a00b493987cb1dfd00b6182861310ee119c8ea8307059200b4212843305150b8e2c786130d16130c023428b85160b8c2e190e70ea222ca106c613041a21dc1058766841b184c10683038cd23e7a106c7b503061a2c106827308c2245c82b910a84e707ac027420d8b1e184c93980470b6d082e0f587b5041a0c0c1828461019a1be20c1c757066e060c105820d04e9035612480d483070cdc3ab87b5030609cc448881710d221cc42a4273830621cc43483370eae09cc2d4418383d6163c309868b23aa17ac2628767066e1ed4013801b0bfa034420781828f9749cc67247b3921a110453147a58ce623423d0c81d0ec6207a3bdc90b21990196032893c8ef321ac1b783d28ecf19c442489090f761e143be88cd115a108c3a5914d0ddd1d862c880048ebb1c0c5074517895212ac28b85110b4b169432f4747803200540c4425188ce0cbc91c82508603281c15f42e796da2f5c0f88bf884a3119c141830104a2111c173901f03aa284a173c44708ce0a0c6b590b505cd1cee20381628e4f1a3439340d188ce03421f2c5f907c91cbe3278ce687d31a541f4459d8c2a1672098c43d026100b6214802c8e570f7c6bc472782ee2cf237fc4670dfd078e1a481e28ddb1114376429591de0a522b9c6690ae5169e47c85a68bcf0fec2f3471f8ce22b32039c44500e51b66339871e86f310ec1bc4207840e1b62390c4570fc1182e43f860a85ab114c16a42b991720ae238ec43b1471034618180d08daf19f436b4715896a225a37fc33513e9104e37f8b60853b104c14e422d8dfe08b2371d0ff17990bd620382f48d870d3452146b587f62c72315c4030e290846108877880cf15c4033911703ae075426284a30051122627b8571091114e622f82ac84cb23f429c82648c131194481830883c7027c39741df88420a620d5c6e70042032c3698cc90af618ac2638546811b13b430485cd08e218842df83350dc613b435a86090d8616fc68c84210dda1c745428621066a1bac37385cd08e21f14107820b011a22946d08fe8811b13b435a86090d8616fc68c875b08421bb431083350dd61b9c2e684710f8a0d0401081c90356078c0ef817121c642bc432808c8e3b006c0138849113e4012376c2110416284235ac609081e1b0a2eac5d5151d188631086b514f5188630484ed0d85175653b81f114dd13b64868a7b0a8216fa107caa30baa23b427686970b7e2d342e686eb0dc2083c108844107721194274843511161eca2eac4ed11de2a9a276c4ed11da16fc304862115b113b647685bf0dd61b9c37086ed0e3a13b452485d489db1c7423a85bf09da2d340fc8ab28e3b16fc47a88f10e3a2b945a684750b991c764768a490b7f16fc52b46f98c121be22dfc5bf0c122a7c1008a8e8b7f182454f85bf03ee29da14bc679052d13b638e84ed15b51c7647a88ef15b9139e25d84e68e0316942e946fd8c322e840b892250a5e17c237cc6f9155a296c1008ab08df31be40fc81f714c91be656c81f514d51bc61a08a7a8dc72a04551879b154d03b631680ec8da7032c2bd8a3a8d9b18ac26346c38d8629ba365c67911b91b1645c827f0f360ae2276c8f315d10e9e36283a709da3dc21d3c3ab074e3e8a362cfbd074e3dd2310c541158917ce1b082348ae718842b941ab8036009c0a481aa8b9b340454f45bf83a6118c2df41ab8be6182453786c50396070430f814d150a2a7c2e68a990d963404547816f03562a2455383dd06c223cc51246cb9126187c1068021004e08440df818d08be0f42362c5f314de103c53d45f394f618242f9840b0d872a7c0ff8a8e8be71b84106801b041609dc3ad84aa8a6b19ac29a41b5834e3ad20d9c5f3035206cc0da8eb68be717cc77081a71d7917ce0d881a51ea903c634285f281bf037c07846c1881e072a35ac40f19fd16f642d85bc8cff0fe43ad88b28c2314b42f8460f92162922304ccd50c4618a400d86e1095517f63ab82728bcf05dc93745e392162eea2b9c6850ae61ad22eec5eb0bda21640a68fe48b9b0834105827714f516fe220905a8b7b0d845a045a990aa1eea2d3c77d0b4e23a43258655119e10943b645a7884210ac467864f0ed909c611082708b3b215c907439380b6018c41a41e788c61a2443f800b0726074c220895d1226201c24682a90481007600e801503cd0f5e34483d68b0711b458c45698ae20f322b2c0cb1e6d153623680c903c914ee187910683cf1a2437a80c303cd0ff6230833307f914e623b88e68a6b1a142b686ba8a6321f443c86ee8a5719cc38f81d30d2600142c884f70a92464421785a711a1149e25d8cec8a4721bc41e810909f10d96141836485cf0a0c173832f06cb0c0482c83650575144e29980ac838b101c0e2450f94ba16e227cc68d11c501ee3448b1900f618d2084c7bd02110e9e1d383a31f4913b67ba83a51edd13a6466864b0ca2239c82d80ea89cf2ed48cd44cb90ee05dc44444b380fa00e403d4479888e1cec17988cf0f061bba23bc7310a1d10be3b187330ddd105e228867d0e8e17321f5c75710390fa6238905287cb163433b85c687af19ac2c186ba879f11042b4417382d205cc1bf43c38d2213f43db8548828f1a340a343bda08e31321dbcb9f13650176233828306ce1d9c37881d71ad627fc014805d143d0e0617f8c1486ff026468a437d9e8e) (q (ReplayFast.packedGroup 6 0x198c54b866510a62a520aec1bb0b0103e633e8499092a216c4e282d28187030c05e80288023004453840f381864862067c1fd0355001606780048023082400880f2819f164c06740f3952e2e9c39740f18d2a0992047c69104c9004600580111541007645188a9119900460c880f90b3616ec00580110c6206646b840118322007407c841902ba19f42cd85bb0d9e1b1c36a84950992178c04784e109c639e4079873f141a285c49f8777002239f426f80f08333198c24c8495033206943b383e481e7198c24c88ef0fa223740d287651499023e24a85e31ca6023c4778e63115206c471f408f892a394c2778e570bc6132436786c70daa1cfc5068a17127e004407884df0eee396a008c011000e03cc04745e39ad213846b8415d82ba06420b0c3ef02c103f653c8a5915161a4c065906081f3198c33e88b909321fac07e89d901f1007600e819081e3002c24a8d9501e2367200ec15d0ab200740ff81aa8b43245c098415d83fe2a44331867d0bc6118c0ae86ab03fa23bc52c8aa5079f0d441e7415d8cc6126424a89f713f2277c0538cd90b42167c42d8127025620c4545815d150d178e00e8a788323007453c800b0bc62b9c0fe81ff03211cbe0ff8a908bc708240fe85c7969a2962104c00b15410646536825f15bd03e60c885a081e31384318401d801607cc550400b80161fdc554400b901614d440985e310160824078872f0cda002c2fb85fb01f1002e00e8037106225743b7867d01e2126424a84970b3e27644ee89df0fd6272c2e381cf0a0a05340058aae9027202c07886670a6a2a522f1c5e31535202e48c801c8413007448c82088fef241c00e42098a9e082200ec01d15211fae24c8497117219f432440f1803a2a440788a968f6722e433e80fc87af1b9c13788c8876b2724283439f839e06ae52c8a9104be29e207ec499092a1eca046c4f722ce075c0ea808d02ea131477f408d894600a200ec0fd07ae18b48b1808d0e5e15ec1cf864f0cd62b841da801d199206aa1ebc0fd0fd61fdc48583d690032a6c42d88008fef023454a46eb903611ee41e847a81fb296407e86ea8e4711c425640fd811a18b407e8a94876b02341da8aae811b1c8c344808d0cda42ea391c08d0e463e5c53c81f514b11c8e3918aa4811b1fdc316808d14e1201e0a68564811b1c8c0fd8aa5011a2962400cc0d15151fde31687eb94f207c453847e3894e129400a8d5e8fc3076420f47238e4614041da87e10c5a29c23f0c1f10e4719b453c860f14b2242c03c86eb83f629c2343c8b90932125c3754513944e23ec28986868dd719f439182d2876b2a541da890b0cd22d3a1dac3b50d021cbc5548ac111f61baa1dac3b5039e1cbc24c84970cda2a4c54b8aa90aa6199c45c8649139214143b7877514fe111c8ed42b581060ad23ecc8310b3d1ece37789e10b8d1dfe14c8a588ecf27843b2c0a70b411d0648586ba8e5f19b4106471589764874431470f90de466a37cca950deb126c54b43f383920fcc548418b888a212c0c546f186ce0fbc387833706b905861b381608ddf125c24c89468ddb15b451742878fe628b48d2406f80de107a117c32b045d08b634481790c6905663a7821f204e08b40ac82871082083a375c66d0dce299c25246e78a321c22370c4391b15099623284410ce60992369c74f0e9a2fea03cc62d00f10916342856d04891b363838765041d006e00d87b28c8f006c3b3426580360992033c01b00cd12ce00d84b28a57006c295401d803600720b9c01b02e510be00d842e8213006c0844531803614c223bc01b08ed11e600d84788a47006c291407b803601ea02ec01b00b90dfe00d837e802f006c00b462180361c52080c01b020117f600d910c8bb7006c65d45d580362cda2e6c01b1575170e00d8c5c8b7f006c5d14179803605e22dbc01b126916a600d86f488d7006c2354581803622aa2b9c01b14c505f600d817c8a93006c46244ed8036191a25ac01b096912de00d885e895b006c3a040cf8036033a075c01b01d512a600d877e88f7006c23d4337803612da183c01b24650c0e00d90768593006c42a428b8036407a139c01b21cd083e00d86ee8053006c01441ab8d121b4c06591270a8906163aa84aa820719cc56740e988b640da00dc01b0c410236344866d0b12462a013c27f12c10086216865711d1006e046801b0042349c01388ed0dc21e2425485730b7e0d445768421030900862df80e9011a0d4401388ed020a1c4c0818421004103a604686e100361eec256408d841e009e07485bf004e0a640468a7a804f13b401385bf14921732010c2990ae2061401085d4804f13b447b80e9035616fc37586e704e607ac1aa87c5004e02340c24027819615ec0134273921617320d5c6f10b7d008634286e7004203f48c886190d99061614c85cc804f159401080270a8e06ac36985db144503a62df835106920d3c19e830d156e2ad455f844d087209cc0c289b109020f6c60686ed01d1061613986930b7e0d3c19e8ab706922ad413f8351157e10e4145857d061a40ac484818515920b2455e82b905a61e5c561854919921cbc53981ff15890b261398c0d0b7d09ce13985be851716fc065827386a241c42e6420d8c5235da105c5d30cbd060e3448581231500b6016833b067a184c1818272805b060c3da82e30d16082c01680cd0419) (ReplayFast.packedGroup 6 0x1040e1477f8ce61e62009c013161d1dde2c581af20011d9e18a832117650cae326921285770a0c19582ba8ebb130c43985f08e7f21a42f1473999d633b2397c4030656087c8f6471582ea1c52158c3ff106e212c12d8f690562356237ac6f50d2e013c02f890d09ea211238cc55121c91c560b580288e1f18748e38028838b187c0e246f9852a155c07f46f58dea2b4c65b81710dea187c42146f59a0e0e1c378cd3515fd1bbe42c87c106090afe10f9055057e22fc30646d5921a138a367d0d505291b1e67788ef19e1138e36384e316221b3c0fa81fb1faa2e2a367c4e30d8e2c4465081ef1faa2f12363c4e3162208b462981fb16fd1a762238aec8b4f007c26343f392120fcc40a44ed89ee209c27642278f621c648c981530b4e108443380eb0592089a34dc2f301d51a1e18688168c9320f425a44e3962219242718d408c932c441008c528bbb17746a188ef1a8911de3488476879f23dc1e7412382461e9a2f4c829237d178e3c88783041d177647a88f31aa1171e34a847108ed141e39c888289df07dc5f444e3840231ca270c43f067e2b5226fc79b01d112de85688b48933110c0e9836702de11a491386fb0bb61bc2114c40d08c61a8c481869b1a9210642568703045111ae3ab88ae840f11ac2554007800e081a24bc0072495125600389208917404c0a7439f887e0e7a23cc46512062702116c66d121601e203ec469045a01f458c41e188ca078220cc691083111de47b82f3083111ae00c85988833239c43384b683cf246429a41bd8d12118c220891303ce06f48d944178d26074c4a48673020a13dc2b788270e1a42f405084b50c4212ac25e825887e71d5485743cf82a611e21dac21313dd0e7e1a38917091503b62388b19120203b4056436f91ee04ca19cc84d107e11aa104c447021e129438482268357118c1e7419986de17ba07cc61f113207344258407059203be43988b081cf065c0e684451096193432587850efa13a40758429105e238c3d582c881a321cc434820e819f020c3b78568811b1a4c0658571137d01b648689a8808f10945e8402d8b2a17a2006c6150cde0232003c0070411002e34584c3008e17c48ef8cea800f002c34e800b0d4e033c0058007001a29e40168a9b0bf22a5c1008a91002f118c2068017095900b60068a79000e01b4067400d83ee001e0038aa90d22033c00585f7001a2a442328609081a240c8748a9b096e17e43ae8a96801b29640038aa9169a07e453c400794b2001c5528499092a003454d802d14f206ac0f58801150615943cd814d082d00b6067800b001a2a6c2fc8a970cf222e40038aa50bee126424b81cf08ba1a1c4a381f91516293454883fb07e623741ec801702d21e5c541833901a1003633c88b9000e2a940678499092e332453c81cf08ba251c3248a4d139223741ec8a8301f22a542ab85070a0a07e4041876f0eea2a440738a7e800f033c0058007152617fc54d800d14b23324070819914f100360058007152617fc54d91e71552180c54b802d150619e445c858f019e003437781cf14f201b61c384de801b116c33c80cf001617dc52688db03ee21648cc8a78800f15d43aa84771536001c0068419152a15644848e72801b15d426487c7019e063c00586a5073d001e48480ef0eaa002c2ba84c90f8e033c0c786a5001a001c36786c71de201b480140ef88ee2a6c2ba8419152a19dc24c84971212156473b8ef10c9203bc1da44df84022a4223bc00b0bee107625d89388833002c2fc86f4873f003400386cf0d8e35b4734806d959601b2067c00b0bee29c430386050c022a4c54b8a9b0b1e033c3878aa8819f29c423b8a59083219e445c800b0c0a2a5c3008a9b0b1e181c54985f70932125c34584bb0aee466c43b8a8b08ae033c52686f90cca251c20e839f07c2177223bc1fd14e110660058605152e23cc26f426591c211da0c8c4c519d9033e46d88dd10b21e5c38a401184fe03a2005c00b1542033c3318a970cca2a540088a9b032235f453c419180162a840c8819983f22a420c8c00b1542099406740f98f2e033424440cf81f2033c54840f980162a8420c800b154207e453c80111536002c55081ff199229c2067c00b154203e433c88b90932125c067846308c229e454181cf03e6269c5388a5303ee0a5452c80e11549033e0058aa100222a6c06781f3078229c2067c47500162a8453c8387019e29c207cc01115362aa407c8609152103e655480f909c629e207cc5c701f2066454840f980222a6c1c38a7103b211d400580cf1541004600880f9152206440df8a78832303e454881910022073c2708aa90f66056c5228a8a89c303e454884650782004207cc00b154207e453c80f908e206643bf40fd90b223dc10240f980162a840088aa911e603e407e84198402296207eca79151605bc06d80fc8323002c550801109c21064548819103f229e40b78a8b0b8e2aa447980f883231064548800b1542126424a819119b224a45278035155213bc8fd8a7889df106454884e3801607e4550419188322a44270800b1542198c54b8661002221640c88aa511ea138c55480f903f203f2271c6271092125425f88f70842232445888ad11ca3fcc207872909c6203a270c00b1542198c54b819909bf2e9c548441980162a84132c663174e2a5a0ccc00b04022a820c8c00b1542))) (q (ReplayFast.packedGroup 6 0xfcc4d08afc88cf11c422188f710960734179878309d10fce157826080bb0cbc02e426183fe09821a3c28908cd098e1b3846903a62d2414284430df6098a140c1fd16b909861308281196d0586425816085030984140828d83fa2c5a140c261025e015c0e984630b960d1c22081fd0cfe153c2ab8b150d2607ac48882ad10fe18d4818848d050210d414682a900fe0fca33fc1fd0882180433c86650d5627dc81582d303a22c1a1fac44103a10d1e1a383f50aae156458a43f5868e172c30086790cca1aac4fb902b05a607f458a8b07052a0fd440546258c4a19fa1a3c347087e015c2318a308b9704bc0fe8b1087eb0fd44ba435d866a091c377891c84c70fbc42586f713aa0cdc0bc835c84c30984131825f18b1098e2e586010cee0984131866504be315c2ab86ab13ee40ac16988548b9704bc629825f04c318140978cb104c6172c153866503e618045f685570d5627dc815884d052a09845ed45cb83e62fa2131c12f10be48a462c8c530c020a9c332857d181a159461f814d05a6216c5278a53125227342e582550d5612bc6288551189a1d54131485f86a207cc097891713e212441fa885e80c30324030854c90bf217c12f8bef17ba1cac5ef485f84be2fa242ec0c7022521566068c3e909b07cc1698bde8d6f1e143be83368a730d4429c43d3916a0f4c1e887570e961ada420c90d140120fe41f88f511de2f2a41fcbd511e62f22364c439086e2cd2097c12f03d61b221f5c33d07d50a8e4f282a28d930a9c36480568bdf16542f7483991e62c22410c24704ed119e233912e87d71ed41f5833d019a2082416c3f9066a091c51e4829905223cc47a8cb4905332944778ca680bb0fbc02e44e78aee139a413cbed104723bc5f746c98d9204ba410c57d1265206606687b51265094606682508c0b07cc5f7412f825e1824302481390262dea378c7750aae1bc44bf90c28c0b181440c8b7b103707f45864819825e097c40c860516f52066302881383e62f92302c6051026202c5b84813825e097c3028b710c0a07cc5ed46f18cca27344d791208c0b1bc40978605170a04bc37888130c0a20644778b82903319e440c86f516de086c5c1481984be04ba409c60500ae24342a08b6c8c0b07cc0fe860501c602bc40986f5162a2c0458b879b11de09fc189867901d1204e0f9825f0c09086e2ab821a8c0b19945f68bef0aae0a54477867914a627343558605174e2f9a405c1fd16051bc6097891710162da4378480f83fa2bfa405c12f122e15040d58d66900b19e407f88d6900315f425a881a8fef116c45c893a851b01fc811828c8fd72e9c46140b9817220623b4c4290bc9186e41e820e879302bc4a842af91fa0aba09fc61b0c3904be097813f03fe2dea0acc40502b104fe280813e86370f2406d831a8d3745443b445bd91ee1a6a2cbc40f20d903e648480f8804f0c4c01341838cd6060a14bc8ef052d11e622b8596844f23e411340e791ee039a0ccc86b033109a621e8478845f0a0c117406584d20192274c8f709d1165e0aa85bc80bb110c02e452391ee148a20ec0af01d104fe097813f0aa2155c0ff8b8316f2186c20e412f825e0a9a2a2c9091132073450087850592193c25a8596825f313c3f5813f0a9e154465b80cb053210846268545025e1fdc46787fd02251fde065812f100a044a3f5c13f189e155c62b47c18d2e1ebe3e08cb68a47211c29146cf8aee04ba309c8f7028d181e2be88608a1f1dd43d741198b0e046209fc13f054d13f63ba821885971b3c872413f859607fc65b8b4d170a23cc33c856502fe05ec5b8844d16f61994065818116ea04fc5b983dd086e0d8427e89b10fd640ac16a8b7d07b221643098647170513f6226853b09022dbc1868317051604442be8b82827f159414c84210852181c14c842101961c7c309850f21c604fc48484fd1a451fae33c89b1136e40ac4e688db07b21aac8728859170617dc5bc857d09cd1f1618386348f6708645c146078f6610145b6453b887214ea165c2a7196e2ddc16586970f82313c33286068f5b0a2c82a46078cf2307c14c842101961eb462b829514a6273435585f70c0e18146268c5109fa2bb23d6c0cb0afa24243e2850f18620514628812b1ec90b2e476856502fe032c0c086970f82307c61f88ef18ae143c2be8c510f5a1f14618814507be04ac79a8f4b1ea60b2c208834f1e9d13f625d857709f9187630e887309cd1f160e6889914021e1425a88608a1f1a3c576858f0ce243b442486130842143c31a47c198b22d3402647af86261fc21e4c3c91a420c7c67b43c986320c44684431b86420f2418d8cfa8f5b253483e87ad0a8d1da68b9842e8c3b12ec88b84bb0d1604bc2a28bb50c391cfe32688cc8e6319c48b3461182ee1842006c68b0019184634587af110218422a2c4bb106913f634585470a8a487427e8731228d196e465873f116113c632d84f08c1b087c3069054833b3f740ce8ffe8e93102c3a4461d8ed21f12278c595105a13c2293c61d0a4d1676338859c8f67212c3d9470f8ace101c38747b38732275487541c582e248942ed81c48b9f12ec2e745eb8b1e17ac03191d4852f158c14b41018ce604023d5c44710921c7c871894909051e9e3318c5086031e2c3dd40a181422b8c18045b98ce213f427f8273060616e23bbc6970eed07560ea89c28f23) (q (ReplayFast.packedGroup 6 0x153c2bb827d1066311c3cb8305047205a4639861f039600e405584ff0e6243620b4c68102b6216c1698a41149a106c151415998f20ad40ac834103462faa0acc8f10682114461483170f3646b45288a55125624b42078287082a12040b48c4707ba30e40ac87ed093905a61a0840f044646b452889850f36076417583cf081e0d0442e8113051602bc0b482df039208e4317827907aa000c20f43cf8aee2042143d1ad14a226143cd868101d20b740578239022609e42a7873d050d0bae0ec8341022a042c665854f0aee14bc76b8287083e13547e242b585d631e45f58c2911e21e741918c15079e19f427e897b0a9e0ad21e7ccc918e50e2647884511922322c64a83170f3610e413f83dd05720c9e4d8828485d72ccc63c868103b21e74614838106460c5c3cd827f09fa25ec074854f010647620d1c5650196059c0b6828b021503be22380ee8047212c39781a30046041a16bc5670345008e011833e848f042c05f85d484471d4c111827a800f001c62a420d91ee08320acc40706820562030c54d05d611b4064816702da0184117c28b01150316197824705ae08bc1fb80c482b3056424e42918106021c20f42858dc2120418b8cf884e310dc4f2891b06ea27ba003c007006e31ea077c61f01dd031606280bf04e200a2077c0ef0cb508ee31384072081085e0bb884e83470cbc1418284825317c4195842f119d00de47b8036800f001c63c408b866a042a003c0070e8a31ea003c007169a31ea003cc7b000e2faa043c5530a11001e00f81b7188e0e244768007032e212c0e690ed00d6014c8494007988e007c1c488ed010a11f4614838104fe0c7421c8323089e073c61c836100d6103c0228c6d000e199c8f2832712fe19144d7850c808b170c25f82f7084249ec37940078702021c045801f064630a46238c3900d6103c6398153153a036c6368007024e04a42cb81c118b6490c08d8217008a12c411d81a2842f1254148411b8e123b92003c15307020c74191800702363d347ac83550b2e1c22003cc39188e0e046148323198641f4003811b881e01aa003cc7318da1634043808b0106056c18e800712ae1154057831b21b1001e1b0827f089e073c4f28b9f023627bc45d88bd1c2a085c003438998520e0413f88f7071230e442590ed00d6101c0998d3c87130c7421c844f039e0f741b086e11362269471e8e4f081e0d5219fc135027200a218dc57702190a1639787ac841b24dc43890c107f6194c32587bf0f720664107884712462322016c7b70a920424298802c837b0a1449241478c2a247a042c30910de051c291861f084222b493d88ca806f0bcc223815308ee0f3c21480370926186c46540378c9a1e0c2f188c70b7a20ba00fcb810636181c48c8bbb20e22e9c00f89130cda110434291b3003a124419f8b6c803f00dc4ae8707010a1e543b1895d006e20f436681bd122619b42208685041a46cc00e823f091a29f4216865f0b32007c1c484c719d50fbe0a6858087271594065839310c2449c41a431b970241c418d432190c220d48938d6102190c6e5bd8b7717020c6c3038b83064207ac5b8832103d60fbc22685c70cda111c485820d119e2e1437483f30ede23c43cd84e30cfa20ca190c60f01650c6e5c0863317062dec3078b770642242c054831b0a2607ac5c2835911e23c8225cc4b9218518ce05986078c1e2e0225cc4b90a7500ee3c583491212067c338803a8c0b1a3c3e245e58196044a2ecc1eb009909f6066835d0dfe293413e89ec8b972dd442d8b7e88d719b4235455ba10a2e5a274d1f5140110fe0448775087e25ea235c6e9037910fe31987fe886b0f745ba4321863a0c8457843f38aa6156c57c43ef87de2ebc3b38af287df0c5c18c8af686372bac0448b6e86170c2c11c8cf484670d2c11942b3986604ac6304121805604840ff8c4e824300ac090825f103506260e6884b088a1dac200883716d21da2090c813005707fc0c481210d2e00ac47787ae805706240158c56831304bc18d82b30312118c23b43cb8796062218dc2b3005604840fe825f05a32c5c4778b1485670acc153869700be07841a58d668567048401581f30c0a23bc5f642af887a1f9a015c2270055096e83487e4805700ac09088ed025e1a5c12d82af24520acc1688a0121da0a4c02a8c5918a230fc42d81550fca24a45278ba90f2e032c30342d184b60abc34b80550566180409781210056096c157922911da31646058c31181a30fc42d815508f20f7c1b0899513322cc44f187970fca1724628864315da1fdc2128c1f067a0b42052c57d0eae0d3c1fc881d103e1e843c28337115e20f40528278856704bc12d8c53055f118c22081ab0d86203a12dc25b054d0a4e222884b039a0fbc1b387850efa179419b846a84b70484476869703e6017c2a08bd684131da412d411990b60952015c12111da00ac0fe82930f161a74584834900770464104402b824223b434b84470ed6017c153802b06921504215803a84c30c6c2ec412183fe0482120c317182d04860fe82610d2e048412082af169a0152157c12f03120982120c2a704c207cc57e81e106962f5a0c4c69508e221fc8fd8a2703a6110415983b900fe0902090c12104c2234c3e0412184c204bc1f9843f08ca07cc1578afd03a61a548fd887f0312048421a88fd0d7e2bfa1f9c26103e6) (ReplayFast.packedGroup 6 0xd7c8b542b9819e04dc13e8c46850f02940c7804c814b033c48481371402212c30380f9080e25f405280dd8afa0e4a052c0cf026e09d413e89090c0e037414384571096101c4be80f91402111457680a51946350469f8d390d02056c42d858d0bf617244f3895b0afa07740578320850f02946974275819e04dc0738c7a81e7489c0b780f307da0a1a112c5870225077e19e87b5044906163c489090ce6232441e885314d2161408284b5013a061440a4137819e242413a813703be1c4a13ac0cf121209d409b87890b0a0ae41b6c34f12850ae6070806a826f033c13a80e118aa09d406780e1031e0292092c36d026e049215ac68b03aa0dfa13ac275064e2ffa13acc151872315402683cf019e311c48482a30c0e0764636827518520ae4160825b18e509d63038b21028a24241ee8361089610ec13f830f044e31ec45c83d508220d3c3ab8a5f1ba63d4415a89a5047226441c1821304e90f567a6834f17fd096e33e847910b6055412d43cf819e14e416f43ad92120cf433987890b0a29a437588c8873b19cc2b4438b88020826220883710960822067c06d019d0c9e486854080c7018c68142eb84fe0c4c07480af07e225ec2a791e285c30fec10b40cf819e3152132c673079905f63398840819f31e40678c14824715c413240cf85d6033c17081d307160c9c064839d18ca19cc1d689ad0f1e048c347817c8247063c339846d024505f627b84890cbe16540be43ad98f6311c61c88f10e560b0463943278716033c3ce853d073a31ec62383ad11e20f8419343cd935a0f0e06586930ae20ed64df869b23210eb618e8c7b1852311c47886c4873b0e74339838b05c2033c1d680cb01750eb60c7847102450e761758c6487173034170c3ad019f033c0f582e0864715fc08642e1819e11d400384750ae203341da40cf879e0e2c23a80070ce61e74067832305c2074c33984f70532032c3498571199215944df84210cbe059c8a8852b0b310b8618e8bb117a62f0413f88f10d8a25e44d882e107b60f745de89ad10961dbc1c2c9ef0426356414c4323958e0c743ce8cbd1966324464e88b911e21e6c1c2827f0d8a11144bc89b114520b841ed89ad10961dbc8f289ef0fe2020c109854f072e04341af80af056d033e60680ce85c3120488384511a51033e1e183cf071611d400386731922033c64a83ed06ce0b8410b8cac85c3111413f8cb311e20c743f48a4d13ca0e72067cc9104fe32cc4788bab197a11d4003831d0f3a033c65682e1136212041ed821685c33244659879b11e22eac815898111ba0b8433a80af04e313dc19140cf84fe23c445c831d0cfa1fa411a8a4d14aa2794496848104e2033c14e43c388ea0b7a091c69303a613dc06581e50ae2197c0918bb481d723dc53484bf0c4e212453084230842435c3c080eb041e239439488ac871711d4003838b019a11d40ec8571076b481c035432383aa1a2c2b8848923221a6c262832287170f3c22781cf08ea001c339831d0f3a31ec61488f10d021e6c13f83d9046a03a45268a5506be02bc2b889e5125a12041ed838b088a0e764d6884b0ede0ed41cb438b863a30e48f1829c805b1114346867309ee15c405d81d50182031c1bf8029079a3e1c0208781008600b429884f911d622fc1ce40bb8d1a19cc27b8571137e46440ea83c3098a0dfc2928f87021214c42ca838b017509ce22a89872309099636c86910ce626fc1e187bd04ca042413984310ec10f3e23a85cd000d0c8e1bf83cc82031e3c08042eb98f2305423a8501000e10e418e832305d62b1c1d68c7b11e2311c1f08481004626c463986c5058230a21d6c47500910e262a98504870b0e2464e42eb981a0baa191cb4d05d711d42808049000d0b7e606804c858b10e425c42bb84ca239a111c1a1107a2002052c007014a088c48484e91871088e1b9801f000e088c5ff42b998f60b145f540a59852007c00380a518721114484840710962bb4149c97d1a79029600f8007014a0a4a151c1df15d90a4e1b98cc104470e3485440a5814a007c003822704fe0c3c21b8c7b05260a8c4768c4717d60d841ee82230e4225e44c882b9070a0a7c418876f03be232a15cc21321522ffa15ac27f061e11344c1899505ba235467a42a384fe0c3c21b844d188e2fac1ee82230a76008c4d88c7313021c5c912429398f622e413f830f086e311c1b083dd04460eb2143c0bd067e0702142c909048d0296052800684fb2424149424787f61eec35b8a0a814b24240528bfe844708e45ff8221869e2d0a003c0071a76007c1108ca9044600e4065809b02160d0467442239a9a2d346a781eb08a223c4687831d0872349413f879b044634c415c897913620a141ed83dd1a5a33a44258053053215942158d590b52084c8c18924844740fc91386750839088600381d906490186197828300c1035606a808b078a0a2a0acc0970e2a0722003cc55000e2ffa0a4d27319d6187c34587cb0e7103162bb811280730a642b2842b02ce05b42d4828b1249008e22889b8800f001c00f803918f205640f580c5088e23c4011814917d6311c61c8c7306c20f745dc4149881e0cd430f81c9039605d40b5828b0576091c110814882d303342bb9206807331e400f800702b200e40f58bea807305643ce840f11e20cd422881d90d020e04191831d0002033404592070106))))) (q (q (q (ReplayFast.packedGroup 6 0x101c22c884b005a07dc59c8b5701e62d72032c0c300871a5c595804d080e159c42580bb018e030419f802900860e6a008cb2b0d2e212c153859d080e187c0328c9f1936114c0088325005a329c14a80f314a632244e686d102b2485c38c81bd0e1e107a016c8f70295004659589c7242e02ec01688ff015e329c15f8c890f36004205dc68b0ce602ec13842f58d1615c47c242bf857e0c5c1878c8c857f32941898c888503030c0f18c8f03f2344c0fb8b45064e33120f1c1e301860a04158829305770c9c1c542b9974e3092032c61f109611142038367099621dc2f389d5072e0194459414b8c3e052a150c6d311650a4e5ed81f716050a2e0a6852685032f6c0fc8c1e83c7030c0f18c8f03e62eb20f1c1e305010a1e3b5827c8503030c1534269980a0c74615417f81fe0b4a061c17f018609a40df8c1e84d3030c0bf826905020a1c12f8d12850f0a2c12f828685171114339884b032e0a2a140c17f18360a040bf81e382fa078a140c17f01860a02143cbaf00563472140cbaf03fa2d1a134c17f04d216845d68d7b024109a60bf80c31a262ebc3d18120838b23f41e5417f838a097c0bf41c5838a06fc0bfc17f018630c20e2c17f0389088e4778c3c838b2dcc0fe8b0482ff07140bf8471080e111442588f70832232c3858223073507160bf8b4d02fe09a465b417f82fe0714203884b0532059c6ac823b1135098e22d8c571816313c127c8ef01e70c4c07941c582fe030c0e24241880e212c8768262838b06fc0e288ed080e2c2462c88ef10960904876829318ad07165848c590cf2090462786650ab2093c62b8297052a1dbc52989d3139a071462886ab0bf2314a127c84b088a101c48480f9049e098e0e68a0112fa4252120c84b088a1e8c3d2826318ad05fe061824104be05fc5bb424181860904476813101862ddc061824102da0482120c19504822dda131c76f052d090614081210ce61e8c47f89ad03fa1dbc130867916b62ce43cd827f07e203a42a780af0d260ed2115c5f916f905fe0908673088a074c065869304ea0f320b6c8ed02fd058e418890d119903763cb808c8187030c60d8163169a058c06e80c302da08ac6198c3d199219e461d8c37052a155c14c8cbf0aca293c10c8421185e0534494876f10b609548718c348457030c0b180cb0afa346c5fa416d82c6059c06e40f38cf21e6c3ba917c81bb030c0ff8b72818703740b1816d0186078c079823b169a309c60e8c25185a216c47982d3149e24a4403825483c704845b840c3818604ba0b6c16302ce03740ff8b7081bb058c5a680dc82330c3c12040dd82c611d406e811911fe05b41158121107d05b606e816d11fe08ac14f416d82320374115867911fe098c090812f16f6172c5c18b7f0cca155c3cd8219100a1dbc2fc89d316f904663b580dd83c6037408c88f511e631f208cc11918fa306418b827f1096101c061823b18ee31c433b85f90cc6059c63485570eea1aac4fc89e50709046607980c304ca293452789e5125208ec0618407109603cc14c8565085210ac6ac814d02da1cec109833f124a020c1438c1118120464609428788720c3c4d14265852a31241698c7481bb078c48480f910962804203897d01b9078e23a826511da23cc14381e3107d0a1e2228713053d099614382a104ca0a7a150c7a3053f04845c24287850e1114425828b024219e45bd8b6f1706155c27e428b87861e92143c27d0f462424090812f039a2dbc5ba8b7f0ede10e4187827f05a6008c5268b6d07b627943ab834f146e0a7a13ac67309da26ea115c443053200e421481390456101c1ca41c38b0a346a0b3ccc901961a4c2b2816702da09d2061c61f018604e40b881c284eb15c48c8837f137e0c6c893416384022c0c10083bf02c62c120bdc85b05a614dc12a4163889a080423a894f02c61bd424c876b11fe119c2718b07162a0b445868b170cee216c18b879b0aae201441985f90ede274c5874163888a080423a869716020c3c0b18b1701ce23dc1ac8b15081223d413a416388ea071427188f31096101c10084750d2640fc583885b05a6293c683892900a6084417e8163161e04d40bd427584ea155c58642759096111420388f7015a10240e68fc924f617d42c5424f880e189c42882f5173a22dc458836b1411088e09c872283c704840bfc673140105ee1f7825482ab281c0f1407f83a611c40568205144e01fc8fd41438226042c2c280aa827f15f41f5413783960ddc45b412582e604941bf4107a3c60a82052c3b70a75006600c8015031901fe03f872480930474895400797fe0124003818f014a0d044258405020e0eec30683690136050c87689d310ae0d0415f83bb05160dac2f1824f20350086328865705760082024c0a500920d1448682f3026e01b2024c04918a9033e2bb813e809330e4052803b000e0f8c06780a5088e00dc0248c470532159463d8c7906c210ac4788ad118e605fc0bd828b17fe06f41a09075060d04de3c58222819f001c6068048800f029401d80a5016a0294303904f000d030e9128567018502d604f87930739029606781370f46305409b80cf1212062413a80a505720a1c0678909026e280432581cd0ede1114576884b18aa31b405a815518e615f42a2415598520c3c13f83e108ae19f442d81550fca27844f389e5133627bc1d8821317fe) (q (ReplayFast.packedGroup 6 0x9540a68789051210843cf401d8b1a17e42dd81cd0cf21a4c0f5903f06b209840bf82090a9e0b4c42d8a4f125209542e28673029a12bc79b863504b210848a882cf0eb20e9c00e8fd0810f05bc0e44073864604342a7807281030c3c5f840738d56439469b400b80160d141b980810017002c3308373010e01cc0618841165501ce0058087129e07dc33181eb16562f9c1ff83fd00e604f2043c373017e030c0058663010e08ec00582bb0f4d021e0fc8086817f002c82e81eb0cc6021c0fc823b0f4d018e031803517090276064854d067a1d1c26b8142810307ac1b4400b86e6002c1b481070d2e1762037c09d0645018e0ff85cb1709002e1b980650016062c031400b8016039c031400b8016041c0318373010203bc055867703c61a5c1c08bed057e01bc20f855d017e271c67e40bf8d5627f449589f913ca09fc3ba850f17c21e5c4f78407109623dc37982131ab101be03189c7051a101c31781c906e6020407785bb039604d40c6805b020e018c00c810b06aa212c1b7406380160dcc04080ef015619dc0f18bef00c6107c1668bed04fa002c0838373010203bc33b80ab17de078c031841f059a2fb46b18a53139a1aac3d1806e80c7002c5f7806304fa0fb414683730102078c22d800b020e03bc33b8697070209fc5f682bf07b21e6c07980e914a233f4057898506460b7404c817304720704178833e815717e4043c23b17cd018e14680870b0e0dcc04080ef0b7618bc20387430396018c0e440878016041c1b9808101de358c5288985149e24a45f78bdf10b6078c22d8697070209fc1468bed057e1e6c01380f305ba02bc67e8323093619cc0418be7135a09543b783a3058a2f82040c74502c2002c083828d04762f9c1da840701022fb4043841f0c06070c07c8be8810f0cf42c39203015502060058107051a08ec1da8697070234145f3840706ca0cd40b481cb0392107c09c855d0c0643940e189f917d226ac38a80bf0102020c67e8775010d0ed60058107051a17dc30f862f17d205840e1c41f06ca358c52989cd0d56153c037855d17da0cf406681c310310e0e2b8920686cb19e45f740ab867a161c0e583650225006600c8d6120f202aa05fc1c9021602fc38a4365817e0cfa150c20118a105fe33b817f04110a36083837300ca2caa144c63506ca0e0a104cc3f04022c1a0e6cb170297080462c410786e6041c1b481eb0295065e1468b8482970dcc0838369087a052c20091968297015c083c3ff0476212c486817d1136363a080c0ff17dd01960f580c2801707640058065088a07e433d8697009a212c0cb84bf11ee271c073818b039a101c3258c51029633f462b8c3f18a6155c0ad85f90d5627dc4ef825510b222bc93d88e280cb0dcc1dc88fd07fe0da43ea8056801708240fc81d90d2e013462c823b18a2002c0688c3f04fa1a5c0ec820907020dcc02681f918b22cac11d8c510016034461f816103c609fc4258445080e0d9c1cb82130cf6315c03287a50ede0f643cd831307e22934074854f13ca02bc08340d182b605ea032c1f90412315c34b81d9009a08ec6288c59001617e433d837319fa098c2ab81e30d5605844fb887b187d002e0fc8c5108ba1a5c0ec804d080e212c222867b06e6019462988990c3e03e462b828902020a843d2855d21ca1e044fb80d1041e40b4459872900150a260fc81d918a22cac14483b18c060e7620f839b82d23412144c1f918ae076467e85570d2e013422e8407165619ec35589f720561b2c3cb80cd0d9e34f2104c1f706e60aec2008837041205f42248461223e2c341b581e282c3101c222828902c10a8644c884b088a04043d28781041e034415043478ebe42aa144c3670f0e0a2419f413d8b3a04f44e9885703820e6c00c916e8513075c1a34081851202fc27d80990101040636d86dd02010e4e2b584f28717111425f43858cca2dea0e6c8f703990e0e0f2863522f61c421b2c03d0e210bee40482fb0f9a1f4c80542fba0221f7c8064283819211b40e9832f0506110c17d809f0a3e0d921bbc32f0506110c66e436981860d161538057080224341a240ff8cee158c07f87e885fb1b7c36d8882856313bc588416d97d207cc5bf40ef81de01940618be903e605b41588b7e82db2fa40fb82bb162103be032828101860bf40b680ef06d207dc22c86f50c120dae1688b15160203cc58b436986d203be28080ef025d0da637a860917da208c190416d8a0205b2190cbd917de2fb422d80f285fb019419082fd03ee05f40778b0c868b12441a282ba86bf35ec097432180ca030c19040ef87fe243442580ef05750c860be8be4860f1d2c401880d207a083a165c55d17de2f9c33c82ca85fb01940be812e84e31d5c45b40658186010c008c065002205b607c812e80cb1e8c008402d8cc62f9a008c0c3002200b4032816d025e09c40fc8c56805b23d4629816d025e101c47788f5109600b462c4271880e23b4414884b029501966a181f9195d004600880c300872fa40fc8c528023030c0088c5703f22fb2008c2810186004402181f9025e187c2038697109616740168cfd009e2f9c5f782fd0cf20a5420f8a53139a1c62008c28101860044032812f0c3e101c33d869710961674138802d064a314462c8557235a294c4e682fd21ca107a17ec5770c3a031c060889b067e0e6a138c6f5025e) (ReplayFast.packedGroup 6 0x293452a810d13ca24b4041811305d61b8414e83550fba2e7c3ad8e7882f707e44fb902b052a05a62e68bee82cf00141c18d0481f31dd405389ab02cd00be07c802f1186001400586970702005c67e8143087617dc5f081cf0cf6314462b87750aae1aac4fc89ab014e34140b28c1f062609fc22c86f101060c6c20f81678712190432283790b3d05960458169052103e607c8161800a050e2be80c881f300140fc800b0d2e0e040178cfd118617dc5f6855701f21d145ed81190d5619dc30f8042823311340fc8017140624b437083dd036e2f7a083c7c3008503e634b8005070200bc67e81f917da1dd42ab88c30bee0d9419086ab17b627e44d585090106022c682401d8afe0072017c5cd005d02e68548757017100be0c2802f000a041c07c8c56820f07e45f680f98aba2f3a017c005005e039e2c280c99a363412017c5f70ae2001401787a7242e1aac4fb902b1a0a481c5f08c5918ae46b460f402f83f200b41b28bef17da1aac4fb902b07b22f6c00ed2071a09005e61881f917b9001608380170b5a0014017801d019206bc00b8471093e12b2064c01d005e005c0f5835904c223dc05685c309ca3f2200bc1bf03a6007400b802f09c618542c7868f02e217b48eb8737032201962c786150b721cc2011c36107ba289200bc0e70192005c0118559181d008e0178b00802f007400b80e70192008c2ac8201189d008e01780e7019203e4032801d00162c34582855108762c2c3aa8b091212212417b824702660f6c0f58b07164a008a07ccb170ab231a2064c0c9005e2c0407c8107974e007207cc2011815032600e8ba7005e039c0548065003a002c06480f91212091c0e682011172313c05f8c3f0112293422b83611b5a2e7c07ecd75183d03e60178065162e00bc4a7801d12122124123817f0bfe2c2c0998d0681cf0074429806583d6030c349903f01ce01946158c49023206fc62b406581ce001408381eb01861a4c81f801d0b36050c0328c09180a046407c4065887610fc60e80fd00c9050e0618677181e308c621831f0f3609fc08c80e90792313a073c1070402039a083c0050cee00bc0f58b17162a2c04586821b1605020687185190a55001600e84f70d2619bc0e9865f0946164c00284ad0b6e0204210852a810340c4210842b21c614747b640658572307a017cb4d005e059c032801d0c4e021c604808101df2e9c61f4081803a189c22881eb010e307462180f302ca3122032c02f003a189c0438c4a805f00bc0328cc918250196017801d00ca2e9c6648c5280cb00bc040806508760d841d0801d0c4e0f740f580ef0a7626c481582d510b2191c664826481df33246134081805e332463b402f803a050c16380c3005e041c1698a4f132e216c1b08453174e302c21b80ef07ba046404083af04720882083c02f05a6293445c801d02860b1c061836108a6189c21d8b9f020e058407089091d0617fc3528c4d0b0e39ca0b0c143058e030c017843b020e059c12f8262805f306400e814302ce0b1c061862718d22e9c62c83dd0a7626cc4db89e5139a058463e89090c8e00bc17b840f1805058633286770eea155c8f286ab010617fc065831b18bd050e0f58c05028607ac032801d001605820b2c9090545058621d82d3149e265c42d86270b360ae460f80ef12ee0c34134814d0f762fcc91d87f92151021e1fd8086828707ac6164119886e0464077413d88a60d8421b83dd023203bc88383b7183104e62ff82cc821710dc07740fd887609a40778c2c81f306fc60540e7837e316205fcc5905a630fa00ec0bf01ce07ac061810b08e2059405f801d118603e407e8905045103f68fd814d02ca1a8c271820901fa19dc12a89e71252266c4fd89770d562214584410b817e039c05f801d1186042c0f58139037e030c05481cd1612313c6058c1f09c619e42ac8d4b011210ec131845b04fe06049128171187e02bc1b080e90f2e04f42fb86031a1a15d42e7413d8cf222e435589f7134a24246d64139821602fc00e88c3037e17e40e68b09189e1564349903f02fd042e05f801d001611d410081cd01922c3458086c9117211440f58b0304fe0c3c1b58945160e0d841ee80ef0a762c444d88909244a05c44c082d5134a37dc05783ab05b502fe5a680bf18e23324635810b04be3142085c00b186a304421d81eb181a30946228107861e03be1ee8022817f097c60681eb003a230c05f80cb053233242248c7718c6304c61380f318ea15f468d8bfc817f019433b85f901960a642b28449029a041c08589b113ee1aac0bd8c090a9e03bc2ab80bf1a362fda05fc43b1892315c05f8c2a821716ec81589df05a61b2c1f28c1d0f2e12bc1338264820f17e433b8c691832312c62c8c2d07ba14ec4d889b713be27341f286ab0e3212bc2a7855718be1d0c63e40ef8876308c6278c43017f0c3c1ee9106803b00743318167017e253a00ec16701ce0074238816502ce03e42d680ee81f317e41e084e281df059435180ee81e32c545808b03160e0c4c229918481df47ec0a6800b01e203242718677041203f412a89e71252266c4fd89770d562c242b18c56803b059c00e80e7961e02fe0df82a0803b06fc0b3801d09c613dc0b8868f0ce607542c0861f0f2100760b381cd003a059c4a280be81932c141008c30817f17e40bf82090a9e0b4c42d8a4f1252))) (q (ReplayFast.packedGroup 6 0x8d46004065987a30d461b80d1185d00b620683b90882465c193890d005a01945f2840d08820c9c486801b190a15746cc862f0e9a12f41c9406599621aac4fb902b006a01942b88be480cb10ec03a8e731fc20dd46428c87046a3202017c177208500762258d72800700140018b2a801b15bc4c54003801a089c00e8c59003a302c00180cd183e09fc006857d001600145f080af005e3412006c01d00ca313c62b855700060304063800d00ce00746278665000a2f8433d8003015e103c0db88f70baa30fc0428c51008611542fc895480cf0014682400d819a0032017c459044200bc11c879705ca40d48d24065830a001400e8003181602bc5f0867b019a307c62b831304fe137c0834035992e326414a8280803b001459581f9003a00d43d88064806b00740028bd9000602bc1b28bef006a2f6c187827f01d21e5c032c57d000a002c0178d04806b0334001401d803a00145f28bed17b2002c5ee8003006a03345ed80c7063a113413f85570eea06dc5ef83dd0dc226cc4da88f713ca24ac0a989ef0fea41f468282130e7a103c13b4035864200d200ec005003a2caa028c56f0ce61e24484879f1192205453488a7084a20f41834035819a2f6a00ec185003900be1a780b923e5007600281f9003a17341b2401d8d2e00141c081f917da0c7400180af019a2f6c13f84df02d1000e0028b2b000a050c001400d983e098c62c4003800600bc0028035001a007460f826318b21a5c1c08c5719fa1dd4028841f0aee044c1aa884906dd003634b80050702000c62b800d19fa1dd401a802f0736107c028c5f7099217fc021858f05c61c7c09d8d2300e201940ba8190801b003401ac003006a0014017801d19fa014460f826318b2341447b840f0089014662b85570cca1d1433d86ab13ee40ac62c832910b2014402186150d1617ac0a384c300ca075c181871e80a3316433d80bf06ba341200ec003005e059c028801d18b1014634b80050702000c01a8c1f04fe116462b8313151a002c00b843b0cf6073c017879b052a08d40288a5106c2153c2ae8985187e043420f82dd02e6049411c82f080a309fc3cd845b052a08d41f880e914a20d841b187730ee2261449582dd0fe6014438d849712da450201ac00500062f8200ec6910ae226fc09184270ec21284084400380ce00bc0028697070207e43528bed003a33f43ba800317b60c8401a89b3136a279449591e50a1e020c3cb831b083e17fc3098042806b1a5c002838103f22fb418e84390016005c88383dd1a0a2f7c4388727008617fc20f83390c49000e34b800507021dd418e86a503f2002c00b802f00de000c4d889b5205624ac3fa8073013200d41068bee81331cf42fb885907f60be2039c6a5063a000c4da892b0fea1cf43f887971362264c81581f90bee2f7c1b083dd00e611bc47b84bf1ade109442c830a80e707e45f78d63006a010c42c868b23aa1c7c42481b9116501be0fc845108962fbc1068bde800707e437083dd1a0a2f7c4168335247a107c001891c803b00140fc8bed00ce1a6400580170d2e0e04017800d17b600744d8902b07b203ac5f7401d863a10e40fc85f7220e0f6c1ee8d0517be410c10b817300860c8c2ff841e801b0014017801d083e17fc0064067805e001400586970702005c0fc8bed00ce33f40378bdb064201cc22681f90c7a18fc33b80430e4e2f7c1b083dd014901ce2ab87750cca0c7435589fd140624ac49687f50a761cf41ed88f705ed01be002839d03f2001434b838119fa1dd418e802f00de010c30a80730f860d92039c4c919fa155c33286ab13fa24ac3fa87f10e7a1e5c682871f066a120c17d406f800a33f42ab869707021dd4332802f0b7619dc35589fd12561fd439e8d050c4e103c19a808b039248f400c4067800a07e4005802f00de18dc31c869f02ce2f6c2b8806700860e3403a800b000a005c34b8381042a34140c7862701d62124207813d033901be002802f00de126c20f406f800a07e45f6816717b600bc03380430cee0b340b4400d801a010a017c161019219e434b80050702002c00b843b00de1e9c0178c5117c2315c0e78099183e0c4c13f8263052a1e6c11a8a5301d20d844e681db017630fc039804302e617e47b9904306a90266064800500de314433c869707021e9c0b38cfd0762315c2ab877501321aaa064c00b000a005c34b838100de1e9c01780c9039e19ec6288c5718b2039c60f845902ca33f40bd86030bf2107c08c804282f7155c13f831308761bc4355808313f20c6c07c841e82cb01bc083c5cd18b1039e037874518b103260028be100df00bc00281f917ce01bc67e80e70d3217e430186a50086107c08385870191041e0fc80050d2e0e045f6810717b60c8408cc86f09cd041e3ba831d03f21f0c3678bef0f2e114441940e782c200140378cfd03f200b434b83810872002c00b802f17da1dd42ab80e717b60c8413f844d0de2046404186ab021a18ec31e863f0cee15dc021841f0c220e245ef85df1391039e0fc800517da155c07386ab0cee041c1b240e78d2e00141c08775013327e44d581651a0901be00281f917ce00bc07385f90c06010c20f832300de341404c87151085039e00280e70b9a002c002802f0d2e0e040fc8bed02ce2f6c0bd844d063a00b421c801717de0d9416588b9052a1e6c3558571083e) (q (ReplayFast.packedGroup 6 0x1d2c2df86a70d5215f40c78fed1ff601d404a8eea811b061444d90a917f1022e0958c50810701cc5c78b8d005632aa040c4d5081e046a037c33d0afa077c06687b50a8e08941c74063805a0a0c0054061969a074c03085bb005a19cc27b80cb0d2607ac14c8565011a197c2109151010246fa030c185005901762c28789121200e61b68bf8805b00b4486854100dd00b6002802d03b20a9a016c073000a00b401c834b04be2e1a01cc005054e07ac0028073025e030401c806101060a9c5b88b4d00c500e600282a703d60014039808317062dec5b88039053e017422d824f16dd01760028073025e01745bf4083805a0d3c037c00500e62db2016c00500e62dac12f80050d2e01345a6802c80c701cc0978b7f0cee2dec5c186f9053d01861158b7e80bb111c002807316f62dc4871876f0cee0a7c0398b770f66155c5c14039800a2d34153402d800a00b42a785e5054d00b60168005054e032c062402d800a0a9c060812f00e62e145bf8b7916ee19e42ff86ab13ee40ac6068062800b001401d8002800b000c8278004802f2d3462c4005800a004601b8002800b000c0168017000a33f462b801118b2485c5f0803918a6017460f8295088e294c4e6895906e6117403085770976033c1708d55015e11cc3a6870303ba13c4145405d80060cbc06680c517c2117402e800300c3107c38c87ab18a10176001806113ed00460168017000a33f462b8be1242e00e46298003010630c400880c70e2a187c20381c88073316422e85570cca000c01c8c1f052a1e6c52989cd0d5617dc2ff85f9189a31442bb844721c61dbc419830d17f2090c08986c10966210a01cc5570cca000c19780cd00721aac2ff80c5189900e64fb902b04a202fa016c017000a33f40fc8bed17de0d94016803917d201745ed8317052a2954496801d05c22f7a02ec05d0bee0334001869700de01aa030d02b04a20182037c08b081e026c0ac4061819a000c19788db0d9621643cb83c5060a0524124822e80bb0334001832f08a2155c33286ab13ee40ac46d86cb10b21e5c06a8d048073155c0fc836517de199400185bb00722f6c14a821914a61dbc4e684470d56438c038403983f2000c19780cd007217fc0628be28073155c0fc83650cca1aac4fb902b04a2358a016c003000a07e45f6801719fa1a5c5ee802d17d2004416b806a805b155c0fc836517de199400180ab0d5627dc8158d6307b201745ed40058006068c1a08bf9000600e4065809b021a153c18d81a306820c346648c0d169a001400b802d18fa31d40858c48805b000c002806100de19945fe867701b217fc35589f7140640ac496802d07b22fca037c003000a318c0378c6905a6310a06ccc4118be308418b810a802f140400b409181222fb2064cd6717fd007621b801c818f026c1bb40c180e60e1205cc0c705e900862138020814b2434235409990d217ba04bc37306d100ae280802a8107025c0de4073831e0482033c4eb07ad006e2758516802f000c34b801b002e019c1928c4f18ce0184611806f052a2d34634406f800601846118317086e2954496801d181a310a033c0b5000500b662c8437185a312c18b801c802f001400b401b80060dcc00280b519f9001603080c28007000c5d3801b000a00b40fb8b00805b000c1938bf0800b00145ec801b805a006c00281f717cd00b600d802d161d006e0168067003600b4001800b121a18bc20684410782074411f846120c61d6c0e5813704ee330c8b0401b800a006c301841e8037006c016806780061034002911f108901965f681f71629006e00d802d00ca000c48684410eee19cc466840d1fc6002c1c68f9d06f6334c7b340658006006c016800500ca103430f890d0882198c34b841f056207441dc86770b1a019c35589f9014e1f6446680d91b2d019e2ae855f18fa2fb40688b5280cb002c1c6403583ee2c1200dc66300ca000c016890d0eee006c3728441081a0014005806f043a1d243a7886d10e621d43ac900f00ce00d480a87d11a5501be0058bf480cf1d243a788730e6e403c01a84cd1fe50196331800b000a00b430f8003121a1104206806f043a0a041dc8067163e325c0808c92806b32c435589f72056019401a406f80062434220840d047d00b600180e100de00b4039800305c21824206867b039e11041939197180210ec6018bf70be62fca037c00500060c9c5eb402d800600b4002800b08820c9c0e8806f19c501c65f485f917cd019e0e88064805b000c0708003005a1824038802d00e610ec33d81cf00061104005840d121a0c9c30f919704623f8c0338f9c80e7000c005832717e901c601680030c120014001802d001601c421d800308820014005840d121a0c9c30f919704623a0c7ce8fe306ea32146408c871aca08d2016c00301c200b2038c327190500b60388003005a0c9c5fe8003088210341e0832703a20ee48cb844900e631bc62480d118f901ce03982b901e631c2039cbf701a2300a038c003081a0ee40018441005a0014206919706422f6a037c40d20da18bc66181c9023a0632016c00301c20014001840d077232c4220800b121a0c9c118919703a200b40e7806500e2006c86d857100de01cc20f855d18fa31bc63a80d1189101ce317874d097a09b2038cc67188631a4631871d184501be21d80751fc2019e1ba8bf31806) (ReplayFast.packedGroup 6 0x7345c281bf17dd00ee00b803b00a1018e00b800500c6025a028c00b162d00ee002800b00763162022c60104550066039801916fd010e1f18434807311045758b0f02c6168a019c033001b1a4c0e98417001a291c13a403182de3e3a015c03301750046484856f0089002e005802b08e2004414c8cb68023005c008402b8016005c34b804d000a013a010c017016a00b200cc017025e1bd4001400ba27a005c00c88fd120a002c039810f0061002e01080c3006e005c0058003171207dc57a402191fa1194010844106e600ac01c8043038e2dac0fb8aea8087005c00c4039811e01ca015c205077207848fd8a2700fe0dc44458b490552362200cc08f0059005e00c8039002e00ac47981cc805700640158043007323b483980190072005c0618b2a805700ac00c80171ae900ae02882010072030c015801917c101461138019010101160878789020629a4028883d096a034a01ac74b0d0d00ae0ec8019002e2caa00cc8ed00560064035803502fa01140988082808b00d4035802b002e06fc4118064806b07dc00b802b00d60b4200cc02b003223b483980350072030c5ee401980720062015c8ed031235ec039803916e600ac01c81bf1f02320a015c8ed031235ec02281f7005501160fb8039002e3e0459440358072005c01a402b8072005c57a802b16a100e601c801700ea021447a88ef02962d7201cc03900ea0114042c08503fa022c01c8075170623bc5c2408b810a07dc0df803900ea209a042c03900ea005c1684039807201d400b81cd11e623b40428c0b034220f4179878b1a0e1d5c1a184b5102d021600b80391aea02440428075002e00e40e688f3189e0224147843b117232dc59586a90d4223b460f8d4b04fe116c0458693207e30fc1b0850b0ede02543ab840f013a187c04d88b6813b005c65b840f0eae2cac349903f11da026c09988af05fa129204dc01711da20f442384b501a602662ba84a4812b005c683409180ea020401cc441107601d40428073002e23b434b809100be065c0978b7108c6116c5bf83f5174e12345ba85cb16fa0f6c34983610fae00e2048c01711da2da40df8844810b23b40818d7b002e2cac0878141010901463da8050811b0fec19b8252811710ec3dd828501de1dbc5aa40858ce61a4c00684ec8103005c41c8b1680eb23b483986a90d4201ac113801711da01d410085cd23f200dc5958c57183e02a46278c3f04c2302c0568a2706c2114c21d827f0eea02242998d9b0a1501d6113801700ea23d458a407580d6005c584406b806e01aa037c3c100ad01ae4769073002e089c018c44113a228fc1ab4017806223b42a0801700d6300c4778c00802f00c400b80e106bd005e018801700d601bc47685410d8d01be018801701c235ec0398b7e80d700c4304801700d607140b6406b838e00c2019c673020a13dc05c82b4806300cc03588f311ea00c463e406b806600c4021c04511de3162019c033008617340974043806623b4184842110de184c3e180310c3e01ac0b5817500860dfc087857321b61ca445a840f06aa146408a406b861210a404c842110de184c094832b108e2332021c03311da00dc04240338062005c2ee8b4d008500c601983ad11da00c4097813f0c3e1ad42f38177099621dc3aa82a5068d00ce0198031030a04ba019c03311da00c430f8d050442103c3ab84b7108500ce6648031802e089c01888f318ed00c6629801791da005c3ea803111ea23bc0198c58806300c4019804598fa23cc62b40399fea0952019c4c1002d00661118c3a802f006400b8033007223bc01dcb8503e62fbc2318233180500e60188019002e097c0484033802e119411980331ace006600b88ed003200e42d988ef180500e600b88ed0b6600c4600403384be005a00cc1c7002f00640188697009a00cc47a801680672e0c0ff8c56803300c400c88f511e607e45f68b4d18f900664768019006623bc8fc8c5880331aa435086a7006223b401c8c5711de316401b8c3f02b6076417f86910b9a0064618838b109631442c6803b0f2e238c37988590852095439d89e1024e1d9201dc407183e315c189803b015e34f4062813306a900ee22c82728033173400c8045081e2fe200ccc3f06c2307c22c81d90d22056c0e78c5100321e5c471885904aa279c4ad899b08aa0b641d9401985fe10ec61f8361183e315c189827f0b7600ec31785771cce3de415b801923b100ee6288697064a1dd4189827f189a03e44c189e114560b741f282550fde01ac1d2808080732f84019801791de005a019cc57006300c407080390066025a01cc03b006220ec2be88ed006203840d585391ace0d44205875706da207413c873504f609e42098237002a41f2018c0310b761a5c143876b0072025c04e804c807300c44768240806300c4479822711da1aa40ff8b850afa300c1a7840f040500c6018803911da2bb421086970532013201cc06f0b0e00c447680750f1200e203ac07316ed01be2dd8697006218c419681450d52012c2be8f6080972ddc0458c30806323b40468671033e1f1c2dd80db1092189c14280950992161c3aa81331aaa0e44939806f0d4e1aa47758faf1ff601d4018804b198e336c11e85b0812b023431388ed0ce2067c2dd8227050a191c42987bb109214842c8850704420e443be86530f0a2bb421386590bfa)))) (q (q (ReplayFast.packedGroup 6 0x19b448580750fc22f8c0528079077901d6307806a80e307c457e406581ee121c4154035888225a2015cec7001500468fd805b144d003603a807300c201340068d7b013e036c008400d881e003404f804d223e1b8a00ec0db00e1003604f804d003a103c05a85ad121202e4006806503d600e4011875700550076484884b00a60074108873b026a0572015c0570086036c271803b00a20d8405380db0152216c22b88b900560f740418d911e4a09fc01a82fd0dae1dbc3cb8099102902e6207875705ed02d6220834d15a901d60c780750113001c02a4071814e02240384075809a244405a804d088201d4231848f069a018205ac18f03b2001c02f40af91ee00fa056d0dd207e1b8a055c01f028a06ca051c66d000d024e33584f701250226031808900c902860508efd0f9e3c02050c7c90fb63c0a019c09f0142019401980a2811f1f1c04740a78112005a050c09f0142028e006800b21b90286050805108c61104361806081430034280801f03f6027e0038062801b00340b8884e801b05c430f840f001a0cac37e8060801b224430f8171244a003434186bd0c9a14bc676400da442108430f9225111622544488869081e035c6648171070e003439f8cec801b1d74297853f001a00fc40a881d09520d4a024c5af0091027621082c28137183c00340978af6001a04ac64f2091024661d812b18dd022e5d2808b1f8213747e1408b89a613547e5406d8cda1d0200bc06d002e022c5ec86890122020e036860f01062dbc0fd8b008107022c5ec822d00d9005e00b890b00d9005e036808b17b21a242da806d0c2e304400b8c1701060dcc04a8c1900da022c5ec8c13012e2dbc0a2812b04b630240528c0b07c623c47ad83f917e1025e316806c812b01b44838c0b012e2c0404a81fb16dd025e0458b4d17b102560458bd901da01b2045c06d12160254605806d01162dbc3168d4703ea2c0204ac08b16de337c0364091a366302a045c06d03e2302c48c81ef160215045f84083980e003c0364017a0e201b2002c0170676020c24280048107020c23091ba81070cec2438004802f005c1a6808b06960ccc041808f921a00fa045c333011602945ed408b922614d4342834b066646cc58181ef0c5a007a043c989029d00261be8f470369000600482ef0866109c000876f057a028a037c319062201ba042c46902f246aa001c0031641007e001801e807f000c01f408380062d2a040c00319f101fe0018c7280eb000c5f5407380062e02038c0031a1d01be0018d1080db000c60a406b8006316a032c00318c9018e0018b1280c3000c5ff405d8006347a018c3370061008e3c580230eae0d0c4848b2c80af000c623403b800630e2011c0db007648942718a27244e0d0c0228043081e1d5c011803b00a3000c62a40238006289c6238c3910b60f7401188ed08fe3ef43c581a1104a1d6440b40238006008c085814d062a07942368c28809b000c63c4045843e00ec37184031096014c6ac84ac8087000c63d403b921a13d201cc0031851001e0018006806b0c3c8a4402d8a3616aa013c02700061702015c0030f51009e0018b59167e0c3c5a540218006197200ec40f04e100660728ed8802f000c666400d80062cba005c00300d900164d48003802e00340fc81ff00060014016800b08a22dac00c89b1205603743654019801a07fc00181f916d6001400c8b7f05822dc40318b730302010c5ba8017005a14ec00e8b6f062e00845c1400b800600340ff800b1709006600b80050006003423a869700c20132002c003077e0032001c00d002e001400184751ae9000e00c8027018600341008017000a000c37a8b1100561e2c484819f05e60684325883d207e2c1c31084b5006a042a00cc027018600341008017000a000c37a8b1108ea00ac4a78b03162a0c5c00c810b1a1a2c1c31780868057005c002800d04020142013c00d002e001423a8b2a8043161404f878d069205540a88111014202f430240198cee005c09c400d8042006434b800d21ba437c23182ad069a34d2006c019002e000c76380170006009c01080190d2e1b8c06d802b001a313a015c02101b6005c00186f509c600ec34b86e30cf2002c33285590d5627dc349902b207e02fa013c02101b61bd427180190bf20c041504019804200ec013802b21be07ac0fe8b8316e20a5c3b780190ce6356a00cc0db002e006406080ff174e0112015c1bf01b60194015829308c201ba015c1f701b6005c00186f517d20a6c5d387eb00e203fa013c02101b6005c62b8cb7000600ac01380fc805719943d38b23189d009e010803b052e1dbc06d8017196e000c37a84e3088e03fc2fc90e3054100860108017004e35ec4888073005a2bac1358002804f008400b8b0900ba00b2010c03b0042009c12f8017000a1a5c19380c8804f00ac02b81eb0056015c5758b15002e2c0c06182950f3629444c28027160e1cac58886f501c602bc0784027962a2c0c14a8a51130a2934053802b00ae030c57580730ce6118c4a78181162200e43498ad720622c0405780268057005c001802b09c22bfa015c3f5160e005c00186f516222bf40688d84804300ec00b869718ae2c24002802d16ee01340318c3100d630fc3958c530582307c14a8a51130a00846058027015e00aa035c697002e001416f403b807607dc0fe80db0016) (q (ReplayFast.packedGroup 6 0x16c018400180a2008c012808d0092000c0058000800f012c0364003803e34f40018007010206c47ab400b808a01e401380630a4a0cc403f40018136022c0288049004a008c046800b009e0154033802100de016c00080b7066202c4234801d0ba5013e02e800a806300f428a84ab00ee1b7c105402580460144012804901360244454804500d6002e00f800b009e00c2048c051004a01e4048403780fe425401b40918096150a02fc65f2392017c4574081800e02040348f5c804b0ea44ed87e3004a015c2e9877e811f06dc045c04d01160144011874700de129a045c051007a16ac25586df0ba6013404791e10086022a047c1d30117008c0c340739dbe3b740398ee2806f0cc40218036810f009c01b403180623b7a027c1a503623d4a00dc02b00a6335c02085af0a22006c32f86df010e047c027859881131c0c01f84a4806700ac029865f00661c0436f84a4810f01046ab407d804201f401e84ab0dbe1b6c2d38598800f001c75d4081810601cc75d4047808e009c2d54033808e014c2d24031834e3aea014c03101650036025802900650016006800480db01b4002407f8132001203ec093000901ee043800480f30254002407180fa0012037c48b000901ae122800480cf1bb400240658ef60012031c1830009018603d800480bb14d400240598b06001202bc1ed00090156357800480a71ab400240518c460012027c6190009013630b800480971a1400240478cd20012022c9150009010e3448004807f15b4002403b9216001201cc919000900de35d800480671ae4002402f8d660012015c6b1000900a63368004804f19ac00240238c5a0012010c14f000900663148004802f005c029400b80160064586401d90d62cea00cc02900162c5200bc05900b9004e7db8ecd01063eea006c66b0a95002e045806b18cd001e75f80731d71000e0c780030136004a001c003000e16ac0c781a700ca07ec0254007831e05141598709094a1b6c001800b000e007404840078052001c3828ef0800f001c0c98083001a1f6c7be900102be3fc2006cffd1fde057c7bd400b800616ac38490d1056606940054003a1a2003400b818f000600640d48ef30d62019a00cc6b303523bca00bc4a50e1a063c00180170d661c2435888c8802f00342d58709031e000c2bd85790026024400b80190a5a14bc06f87c9005d00660c780ab0b56434402681fb035200ac0258487008d005e47687db014214cc06f400d831e000c01c857b0025002e0478ef8800f06b4038808921a23d8a002c00700c6003400b800b00aa013c002803b006e002c00c803300ad0066021800b00a20084006801700c2008c00c803e801b001c031800d00ae009c00580338d2602b2013c00b0dc50036005805107420034013831d000a001c01d8063008a010c085807f00661b8a01fc10b006601fa005c01d001500d601a8007121a00d4031801d007d01760298cdb07be3342026cef71df601e4774402180421b8a015c0fb01ea3aa2010c22d03d60074037802b0042013418c805c80df0134037831f0101026631186292025023e77685031d550236399924280d71554035408b8ac201aa044c4d900d5020e26a806a80f313440354075899e01aa039c4cd00d501c626e806a80d3136c035400183d20002024c1bb0091017e2f085e8801f003c002405987c60f8466740538ab62e62023c06b21a2022a022c01d015d00e6034806a806b079c00f4031a2a601c4584402f834a06a477a40298aa601aa002c0070009009e3e3801991da00fc04f400580c6001400c819521b9006602f8005804e2514002802703d600e2002c00500c600343e3803f0daa009c22282c7063200a402b88f71096101c021885b005e00c4030805304220e642ed80191e7100c600687c7007e101c447888d00c20b1c7a2402f80c60d64022835a805306fc013c063009e009c1fa804e800b018c2228567000a101c019804f0056009c1b3817708be0f9c157825702ae00d41ab824b0c5609740178029072e175c2e881d709fe230432f4027811e0032002c2c701ae013c1ff80051aa600e2004c37d0336002200ec01d0f8e41c4006401da0e20fd4003804f003a001c02a83fb0efa1e14234816f00621de4164824d00c10076484801d008e243c1cf8079033d007602c801d12120cf400380a30b121dec46788151142009a023c3f51212011c467866d00f1011e023890900ea020c423820f003a01cc40a80590846108422080890af20152044c33707f602341e8824d06a5020e484877b1192362403cc64b015a018a023c0470cda018c32583f50159011e00e8909008e233a039c90900ea01643a8874b0eae083c1fa807280eb20f40cc864d119101ce396835280b3242400e88170eae018400e8909102e1d2c3a8866d0ef6233c41e889f084a083c3b686550d710076838801d0eae0182013c89f110e108c21083d2803b1f1c838800d07ea242400e90710f8e003404c800700f2018a00ec0730f8e41c400687fd16361e143be83370f161e24003808312120fec457883d00ea018c054801d085e04b40138f191e3e3c747898f1b1e2e01642668a1480e71f1c838800d0ffa2c6c044400380e6000c01d407980f22322041c0830133211c32440838ff624243e38d890ef623240038063001a01e632580ac80eb211c23d406b80d6) (ReplayFast.packedGroup 4 0x237c5928353002e004a001c001005e006402882ab009a008c13b827b0006001479b8747215a0092002c02f022e00c4457400385da0162000c0190052000404791fa80030144011804d003200d401480050002010c01b80150556003c013803d0e8e000c00e863500c610a4210846d072a005c035802122fe09da013c0510046013400c80290002005425584a700c601bc01380430a2a182c236917300d5001602182ab0082334c86c84ab20261b7c00282e923c10016013854b00c235640a240018052010c01b80150032008c02881b7000a0104000403780320144452808721a10006002803d008611a431a82ab0002000c13b827b1042093427b854321960082002d013094e021403880048053003c0118028806b008c0e9800f0053026c0144015806a013402880190fc600dc00a901300f900de026805100321f8c01384c7224e1b9436d8057040e1e6201ac04d00a200641c782ab001e008c0e98037215e00d201bc01900a20aac011804d071e074c00780151a6600d613b82e6801f11040078039009a008c24687e708c6061a018c03f04dd003e0288023006a00240078144804b40ec457401d80e600747eb80691fb1007604180751fbd000602680510046000445480370002002e451806480030144012808d000216ac023804b00ce))) (q (ReplayFast.packedGroup 2 0x3c288805e801f14a4019400580320144044400380020064028808900460064000809700a600d400d8051005a1b9c00a82ab001e0134001800500221d1c31a8009013a01ec00f4011800200ac0178019009a008c02884ab2076129c457851105fa0fa48fd8011078d00168188f3714960164214809d0e8e) (q (ReplayFast.packedGroup 1 0x8c02880010036000c002803f0012007a002c02b00a60cc425584a70dbe14441054003800200ac029802f006a00640268051000611a431a8a21000a) (ReplayFast.packedGroup 0 0x3b001a001c02880190dce002c01a8019009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39671 : (runProg 6 (evenMask 217) (s39671,get4 s39671 0) p39671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [12] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h68 h78 h80 h98 h103 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2872,Z7802,(R u1 Z3 1)⟩,⟨(R u16 Z797 16),Z3763,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u124 Z1452 124),(R (R (R Z5084 u14 14) u20 20) u78 78),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2249,Z6366,Z2249,Z2249⟩⟩,⟨⟨Z244,Z3044,Z244,Z244⟩,⟨Z1065,(R (R Z4134 u14 14) u78 78),Z1065,Z1065⟩,⟨Z1628,(R Z5194 u20 20),Z1628,Z1628⟩,⟨(R u45 Z2398 45),Z6638,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u16 Z373 16),(R u124 Z3296 124),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1195,(R (R Z4753 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1924,Z5442,Z1924,Z1924⟩,⟨(R u113 Z2550 113),(R Z6877 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z557,Z3536,Z557,Z557⟩,⟨Z1327,(R (R Z4916 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2070,(R Z6026 u68 68),Z2070,Z2070⟩,⟨(R u126 Z2768 126),Z7390,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2893,Z7850,(R u65 Z26 65)⟩,⟨Z921,Z3822,Z921,Z921⟩,⟨(R u93 Z1484 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2279,Z6434,Z2279,Z2279⟩⟩,⟨⟨Z292,(R u124 Z3093 124),Z292,Z292⟩,⟨Z1118,(R (R Z4171 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u98 Z1755 98),Z5262,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u16 Z2451 16),Z6706,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u65 Z446 65),Z3320,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1221,Z4774,Z1221,Z1221⟩,⟨(R u98 Z1968 98),Z5538,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u49 Z2588 49),Z6981,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z574,Z3585,Z574,Z574⟩,⟨Z1360,(R Z4948 u20 20),Z1360,Z1360⟩,⟨(R Z2158 u34 34),Z6078,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z2810 u39 39),Z7563,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u124 Z2976 124),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z959 u20 20),Z3861,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5128 u14 14) u78 78),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2306 45),Z6498,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u103 Z330 103),(R u126 Z3196 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1145,(R Z4274 u20 20),Z1145,Z1145⟩,⟨Z1800,(R Z5322 u20 20),Z1800,Z1800⟩,⟨(R u49 Z2490 49),(R Z6763 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3375,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1239,Z4809,Z1239,Z1239⟩,⟨(R u103 Z2023 103),Z5738,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7151,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3645,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1396,Z4997,Z1396,Z1396⟩,⟨Z2199,Z6142,Z2199,Z2199⟩,⟨(R u103 Z2832 103),Z7653,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3022 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1019,Z3991,Z1019,Z1019⟩,⟨(R u93 Z1581 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2329,Z6594,Z2329,Z2329⟩⟩,⟨⟨Z356,Z3242,Z356,Z356⟩,⟨Z1172,Z4607,Z1172,Z1172⟩,⟨(R u98 Z1846 98),(R Z5363 u20 20),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2510 113),(R Z6832 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z535,Z3489,Z535,Z535⟩,⟨(R u29 Z1255 29),Z4862,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2049,(R Z5974 u68 68),Z2049,Z2049⟩,⟨(R u49 Z2682 49),Z7265,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z768,Z3718,Z768,Z768⟩,⟨Z1419,(R (R Z5062 u14 14) u78 78),Z1419,Z1419⟩,⟨Z2231,Z6214,Z2231,Z2231⟩,⟨Z2855,Z7711,Z2855,Z2855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2877,Z7816,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3773,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1456,(R (R Z5090 u14 14) u78 78),Z1456,Z1456⟩,⟨(R Z2265 u60 60),Z6382,(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z263,(R u124 Z3081 124),Z263,Z263⟩,⟨(R u93 Z1082 93),(R (R Z4142 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1653 u80 80),Z5211,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2412 109),Z6658,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z395,(R u126 (R u124 Z3301 124) 126),Z395,Z395⟩,⟨Z1199,(R (R Z4757 u14 14) u78 78),Z1199,Z1199⟩,⟨(R Z1947 u34 34),Z5460,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6900,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z562,Z3545,Z562,Z562⟩,⟨Z1344,Z4924,Z1344,Z1344⟩,⟨Z2076,Z6038,Z2076,Z2076⟩,⟨(R u126 Z2774 126),Z7521,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u113 Z2933 113),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z925,Z3826,Z925,Z925⟩,⟨(R u93 Z1489 93),(R (R Z5110 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2285 124),Z6450,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R Z297 u78 78),(R u124 Z3097 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1125,(R (R Z4187 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5280,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u16 Z2455 16),(R Z6724 u68 68),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z469,Z3333,Z469,Z469⟩,⟨(R Z1227 u20 20),(R Z4786 u20 20),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u103 Z2007 103),Z5580,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2602 113),Z7008,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z578 16),Z3593,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1375,Z4957,Z1375,Z1375⟩,⟨(R u98 Z2171 98),Z6090,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2817,Z7587,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 (R u124 Z2984 124) 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z968,Z3880,Z968,Z968⟩,⟨Z1553,(R (R Z5134 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u45 Z2312 45),Z6514,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z334,(R u126 (R Z3205 u125 125) 126),Z334,Z334⟩,⟨Z1152,(R Z4310 u20 20),Z1152,Z1152⟩,⟨Z1818,(R Z5330 u20 20),Z1818,Z1818⟩,⟨(R u49 Z2494 49),(R Z6805 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3413,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1243,Z4816,Z1243,Z1243⟩,⟨(R u103 Z2027 103),Z5757,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7207,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z3671,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1403,Z5008,Z1403,Z1403⟩,⟨Z2212,Z6158,Z2212,Z2212⟩,⟨Z2841,Z7666,Z2841,Z2841⟩⟩⟩,⟨⟨⟨Z159,(R u124 Z3028 124),Z159,Z159⟩,⟨Z1026,Z4011,Z1026,Z1026⟩,⟨(R u93 Z1591 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),Z6605,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z360,(R Z3261 u125 125),Z360,Z360⟩,⟨Z1177,Z4718,Z1177,Z1177⟩,⟨Z1852,(R Z5385 u20 20),Z1852,Z1852⟩,⟨(R u113 Z2515 113),(R Z6855 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z541,Z3496,Z541,Z541⟩,⟨(R u93 Z1286 93),Z4890,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2055 u39 39),(R Z5993 u68 68),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u113 Z2719 113),Z7285,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z773 u80 80),Z3725,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5067 u14 14) u78 78),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2235,Z6242,Z2235,Z2235⟩,⟨Z2859,Z7729,Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2884,Z7823,(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3797,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1460,(R (R Z5095 u14 14) u78 78),Z1460,Z1460⟩,⟨Z2269,Z6398,Z2269,Z2269⟩⟩,⟨⟨Z270,(R u124 Z3085 124),Z270,Z270⟩,⟨Z1101,(R (R Z4147 u14 14) u78 78),Z1101,Z1101⟩,⟨(R Z1657 u80 80),Z5230,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6674,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z403 u80 80),(R u126 Z3305 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1204,(R (R Z4762 u14 14) u78 78),Z1204,Z1204⟩,⟨(R u98 Z1951 98),Z5499,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6958,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3563,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1350,(R Z4937 u20 20),Z1350,Z1350⟩,⟨(R u109 Z2115 109),Z6057,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z2778 126),Z7540,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2946,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,Z3843,Z931,Z931⟩,⟨(R u93 Z1494 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2290,Z6470,Z2290,Z2290⟩⟩,⟨⟨Z308,(R u124 Z3101 124),Z308,Z308⟩,⟨Z1134,Z4234,Z1134,Z1134⟩,⟨Z1774,Z5302,Z1774,Z1774⟩,⟨Z2472,(R Z6743 u68 68),Z2472,Z2472⟩⟩,⟨⟨Z483,Z3352,Z483,Z483⟩,⟨Z1231,(R Z4795 u20 20),Z1231,Z1231⟩,⟨(R u103 Z2012 103),Z5675,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2612 113),Z7029,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3614,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1383,Z4974,Z1383,Z1383⟩,⟨Z2178,Z6102,Z2178,Z2178⟩,⟨(R u103 Z2821 103),Z7611,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z2988 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z979,Z3884,Z979,Z979⟩,⟨(R u29 Z1557 29),(R (R Z5141 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2317 109),Z6570,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u103 Z342 103),(R u126 (R Z3209 u125 125) 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1158,Z4334,Z1158,Z1158⟩,⟨Z1826,(R Z5341 u20 20),Z1826,Z1826⟩,⟨(R u49 Z2498 49),(R Z6821 u68 68),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z516,Z3428,Z516,Z516⟩,⟨Z1247,Z4829,Z1247,Z1247⟩,⟨Z2041,Z5859,Z2041,Z2041⟩,⟨(R u124 Z2665 124),Z7237,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3689,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1408,Z5017,Z1408,Z1408⟩,⟨Z2218,Z6182,Z2218,Z2218⟩,⟨Z2846,Z7671,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u124 Z3032 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1036 u68 68),(R (R Z4051 u14 14) u78 78),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u93 Z1595 93),(R (R Z5177 u14 14) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6618,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z365,Z3273,Z365,Z365⟩,⟨Z1182,Z4736,Z1182,Z1182⟩,⟨Z1861,(R Z5407 u20 20),Z1861,Z1861⟩,⟨Z2522,(R Z6862 u68 68),Z2522,Z2522⟩⟩,⟨⟨Z545,Z3503,Z545,Z545⟩,⟨Z1304,(R (R Z4907 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u103 Z2060 103),(R Z6001 u68 68),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2738,Z7332,Z2738,Z2738⟩⟩,⟨⟨(R u16 Z783 16),Z3735,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1444,(R (R (R Z5073 u14 14) u20 20) u78 78),Z1444,Z1444⟩,⟨Z2239,Z6270,Z2239,Z2239⟩,⟨Z2864,Z7775,Z2864,Z2864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2889,Z7835,(R u65 Z21 65)⟩,⟨(R Z904 u20 20),Z3813,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1475 29),(R (R Z5101 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2275,Z6418,Z2275,Z2275⟩⟩,⟨⟨Z277,(R u124 Z3089 124),Z277,Z277⟩,⟨Z1112,(R (R Z4166 u14 14) u78 78),Z1112,Z1112⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5246,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2442 16),Z6683,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u1 Z408 1),(R u124 Z3309 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1211,(R Z4768 u20 20),Z1211,Z1211⟩,⟨(R u98 Z1962 98),Z5527,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u49 Z2578 49),Z6973,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z570 16),Z3578,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1356,(R Z4941 u20 20),Z1356,Z1356⟩,⟨(R Z2133 u97 97),Z6070,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2792,Z7544,Z2792,Z2792⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2970 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,Z3854,Z936,Z936⟩,⟨(R u29 Z1502 29),(R (R Z5122 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2301 45),Z6486,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z323 u39 39),(R u45 (R u29 Z3121 29) 45),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1140,(R Z4262 u20 20),Z1140,Z1140⟩,⟨(R Z1791 u39 39),(R Z5314 u20 20),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2484 u80 80),(R Z6755 u68 68),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z499,Z3359,Z499,Z499⟩,⟨Z1235,Z4802,Z1235,Z1235⟩,⟨(R u103 Z2019 103),Z5712,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2616 113),Z7116,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z594,Z3619,Z594,Z594⟩,⟨Z1391,Z4984,Z1391,Z1391⟩,⟨Z2185,Z6122,Z2185,Z2185⟩,⟨Z2828,Z7635,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2999,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,(R (R Z3979 u14 14) u78 78),Z986,Z986⟩,⟨(R u29 Z1567 29),(R (R Z5147 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2322 109),Z6578,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z347,Z3233,Z347,Z347⟩,⟨Z1167,Z4534,Z1167,Z1167⟩,⟨Z1836,(R Z5351 u20 20),Z1836,Z1836⟩,⟨(R u49 Z2505 49),(R Z6827 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z525,Z3465,Z525,Z525⟩,⟨Z1251,Z4854,Z1251,Z1251⟩,⟨Z2045,(R Z5954 u68 68),Z2045,Z2045⟩,⟨Z2673,Z7243,Z2673,Z2673⟩⟩,⟨⟨Z724,Z3707,Z724,Z724⟩,⟨Z1412,(R (R Z5058 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2223,Z6198,Z2223,Z2223⟩,⟨Z2850,Z7699,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3037,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1040 u68 68),(R (R Z4123 u14 14) u78 78),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u16 Z1623 16),(R (R Z5183 u14 14) u78 78),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2385 45),Z6629,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z369,(R u126 Z3292 126),Z369,Z369⟩,⟨Z1191,Z4741,Z1191,Z1191⟩,⟨(R u109 Z1905 109),Z5426,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2527 49),(R Z6869 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z550,Z3527,Z550,Z550⟩,⟨Z1316,(R (R Z4911 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u103 Z2064 103),(R Z6014 u68 68),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2756 u62 62),Z7370,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u16 Z787 16),Z3759,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u124 Z1448 124),(R (R (R Z5077 u14 14) u20 20) u78 78),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2243,Z6290,Z2243,Z2243⟩,⟨Z2868,Z7795,Z2868,Z2868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2873,Z7807,(R u1 Z4 1)⟩,⟨(R u16 Z802 16),Z3764,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨Z1453,(R (R (R Z5087 u14 14) u20 20) u78 78),Z1453,Z1453⟩,⟨Z2253,Z6370,Z2253,Z2253⟩⟩,⟨⟨Z247,Z3051,Z247,Z247⟩,⟨(R u93 Z1070 93),(R (R Z4135 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1643,(R Z5195 u20 20),Z1643,Z1643⟩,⟨(R u109 Z2409 109),Z6649,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z382,(R u124 Z3297 124),Z382,Z382⟩,⟨Z1196,(R (R Z4754 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1940,Z5443,Z1940,Z1940⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6880 u68 68),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z559,Z3538,Z559,Z559⟩,⟨Z1328,(R (R Z4917 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2071,(R Z6027 u68 68),Z2071,Z2071⟩,⟨(R u126 Z2769 126),Z7493,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u49 Z2895 49),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,Z3823,Z922,Z922⟩,⟨(R u93 Z1485 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2280 124),Z6438,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R Z294 u78 78),(R u124 Z3094 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1119,(R (R Z4174 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u98 Z1756 98),Z5263,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2452,(R Z6719 u68 68),Z2452,Z2452⟩⟩,⟨⟨(R u65 Z447 65),Z3324,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1222 u20 20),Z4778,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u98 Z1969 98),Z5545,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u49 Z2589 49),Z6984,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z575,Z3586,Z575,Z575⟩,⟨Z1368,(R Z4951 u20 20),Z1368,Z1368⟩,⟨Z2159,Z6081,Z2159,Z2159⟩,⟨(R Z2811 u39 39),Z7567,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u126 Z2978 126),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z960 u20 20),Z3866,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1531 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2308 45),Z6502,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z331,(R u126 Z3197 126),Z331,Z331⟩,⟨Z1146,(R Z4290 u20 20),Z1146,Z1146⟩,⟨(R u103 Z1808 103),(R Z5323 u20 20),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2491 49),(R Z6768 u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3382,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1240,Z4812,Z1240,Z1240⟩,⟨(R u103 Z2024 103),Z5739,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2651 u20 20),Z7157,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z3647,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1400,Z5005,Z1400,Z1400⟩,⟨Z2209,Z6146,Z2209,Z2209⟩,⟨(R u103 Z2833 103),Z7654,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3023 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1020,Z3994,Z1020,Z1020⟩,⟨(R u93 Z1582 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2330 45),Z6597,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z357,(R Z3258 u125 125),Z357,Z357⟩,⟨Z1173,Z4694,Z1173,Z1173⟩,⟨(R u98 Z1847 98),(R Z5375 u20 20),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2511 113),(R Z6833 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z536,Z3491,Z536,Z536⟩,⟨(R u29 Z1261 29),Z4864,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2050,(R Z5978 u68 68),Z2050,Z2050⟩,⟨(R u113 Z2708 113),Z7266,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z769,Z3719,Z769,Z769⟩,⟨Z1425,(R (R Z5063 u14 14) u78 78),Z1425,Z1425⟩,⟨Z2232,Z6218,Z2232,Z2232⟩,⟨Z2856,Z7717,Z2856,Z2856⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2878,Z7818,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3793,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1457 124),(R (R Z5091 u14 14) u78 78),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2266 u60 60),Z6386,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z266,(R u124 Z3082 124),Z266,Z266⟩,⟨(R u93 Z1083 93),(R (R Z4143 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1654,Z5217,Z1654,Z1654⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6662,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R u126 (R u124 Z3302 124) 126),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1200,(R (R Z4758 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1948,Z5469,Z1948,Z1948⟩,⟨(R u113 Z2555 113),Z6916,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z563,Z3546,Z563,Z563⟩,⟨Z1347,Z4931,Z1347,Z1347⟩,⟨Z2082,Z6046,Z2082,Z2082⟩,⟨(R u126 Z2775 126),Z7531,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨Z35,(R u113 Z2934 113),Z35,Z35⟩,⟨Z926,Z3827,Z926,Z926⟩,⟨(R u93 Z1490 93),(R (R Z5111 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2286,Z6458,Z2286,Z2286⟩⟩,⟨⟨(R Z298 u78 78),(R u124 Z3098 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1127,Z4194,Z1127,Z1127⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5281,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2456,(R Z6725 u68 68),Z2456,Z2456⟩⟩,⟨⟨Z475,Z3335,Z475,Z475⟩,⟨Z1228,(R Z4788 u20 20),Z1228,Z1228⟩,⟨(R u103 Z2008 103),Z5613,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2603 113),Z7012,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z579,Z3594,Z579,Z579⟩,⟨Z1380,Z4960,Z1380,Z1380⟩,⟨(R u98 Z2173 98),Z6094,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2818,Z7597,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 (R u124 Z2985 124) 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,Z3881,Z970,Z970⟩,⟨(R u29 Z1554 29),(R (R Z5137 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),Z6518,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u103 Z335 103),(R u126 (R Z3206 u125 125) 126),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1154,(R Z4311 u20 20),Z1154,Z1154⟩,⟨Z1823,(R Z5334 u20 20),Z1823,Z1823⟩,⟨(R u49 Z2495 49),(R Z6817 u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3417,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1244,Z4821,Z1244,Z1244⟩,⟨(R u103 Z2028 103),Z5774,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z2659 124),Z7219,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z3672,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1404,Z5011,Z1404,Z1404⟩,⟨Z2214,Z6162,Z2214,Z2214⟩,⟨Z2843,Z7667,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u124 Z3029 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1028,Z4030,Z1028,Z1028⟩,⟨(R u93 Z1592 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2357 109),Z6606,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u16 Z361 16),(R Z3263 u125 125),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1179,(R (R Z4733 u14 14) u78 78),Z1179,Z1179⟩,⟨(R u98 Z1855 98),(R Z5397 u20 20),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 Z2517 113),(R Z6856 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z542,Z3498,Z542,Z542⟩,⟨(R u93 Z1287 93),(R (R Z4904 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2057 103),(R Z5994 u68 68),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2720 113),Z7291,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z774 u80 80),Z3729,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1440,(R (R Z5068 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2236,Z6246,Z2236,Z2236⟩,⟨Z2860,Z7731,Z2860,Z2860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2885,Z7825,(R u1 Z18 1)⟩,⟨Z883,Z3799,Z883,Z883⟩,⟨(R u29 Z1469 29),(R (R Z5096 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2271 124),Z6402,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R Z272 u14 14),(R u124 Z3086 124),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1107,(R (R Z4151 u14 14) u78 78),Z1107,Z1107⟩,⟨(R Z1658 u80 80),Z5241,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6678,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R u126 Z3306 126),(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1205,(R (R Z4763 u14 14) u78 78),Z1205,Z1205⟩,⟨(R u98 Z1956 98),Z5510,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2575,Z6959,Z2575,Z2575⟩⟩,⟨⟨Z567,Z3572,Z567,Z567⟩,⟨Z1353,(R Z4938 u20 20),Z1353,Z1353⟩,⟨(R u109 Z2116 109),Z6058,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 Z2780 126),Z7541,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z2967 u60 60) u62 62),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,Z3847,Z932,Z932⟩,⟨(R u93 Z1496 93),(R (R Z5118 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z6474,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z314,(R u124 Z3102 124),Z314,Z314⟩,⟨Z1135,Z4238,Z1135,Z1135⟩,⟨(R Z1787 u39 39),Z5306,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2478,(R Z6747 u68 68),Z2478,Z2478⟩⟩,⟨⟨(R Z485 u14 14),Z3353,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1232,Z4799,Z1232,Z1232⟩,⟨(R u103 Z2013 103),Z5694,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2613 113),Z7035,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z583 16),Z3615,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1386,Z4975,Z1386,Z1386⟩,⟨(R u98 Z2179 98),Z6106,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2822,Z7617,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u126 Z2989 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z980,Z3885,Z980,Z980⟩,⟨(R u29 Z1564 29),(R (R Z5142 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),Z6573,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3211,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1160,Z4342,Z1160,Z1160⟩,⟨Z1827,(R Z5342 u20 20),Z1827,Z1827⟩,⟨(R u49 Z2499 49),(R Z6822 u68 68),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z518,Z3430,Z518,Z518⟩,⟨Z1248,Z4845,Z1248,Z1248⟩,⟨Z2042,Z5907,Z2042,Z2042⟩,⟨(R u124 Z2669 124),Z7240,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3691,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1409,Z5050,Z1409,Z1409⟩,⟨Z2219,Z6185,Z2219,Z2219⟩,⟨Z2847,Z7672,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R u124 Z3033 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1037,(R Z4058 u20 20),Z1037,Z1037⟩,⟨Z1604,(R (R Z5178 u14 14) u78 78),Z1604,Z1604⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6625,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z366,Z3274,Z366,Z366⟩,⟨Z1184,Z4737,Z1184,Z1184⟩,⟨(R Z1869 u68 68),Z5418,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u49 Z2523 49),(R Z6863 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z546,Z3505,Z546,Z546⟩,⟨Z1307,(R (R Z4908 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u103 Z2061 103),(R Z6002 u68 68),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2747,Z7336,Z2747,Z2747⟩⟩,⟨⟨(R u16 Z784 16),Z3739,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1445,(R (R (R Z5074 u14 14) u20 20) u78 78),Z1445,Z1445⟩,⟨Z2240,Z6274,Z2240,Z2240⟩,⟨Z2865,Z7781,Z2865,Z2865⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2890,Z7844,(R u65 Z22 65)⟩,⟨(R Z906 u20 20),Z3814,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1477 29),(R (R Z5102 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2276 124),Z6422,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z285,(R u124 Z3090 124),Z285,Z285⟩,⟨Z1114,(R (R Z4167 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u98 Z1749 98),Z5247,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u16 Z2444 16),Z6690,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z429,Z3317,Z429,Z429⟩,⟨Z1215,Z4769,Z1215,Z1215⟩,⟨(R u98 Z1963 98),Z5528,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u49 Z2579 49),Z6974,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z571 16),Z3579,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1357,(R Z4942 u20 20),Z1357,Z1357⟩,⟨Z2136,Z6071,Z2136,Z2136⟩,⟨Z2796,Z7545,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z2972 u60 60) u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z953,Z3855,Z953,Z953⟩,⟨(R u29 Z1505 29),(R (R Z5123 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),Z6490,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z325 u39 39),(R u45 (R u29 Z3124 29) 45),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1142,(R Z4265 u20 20),Z1142,Z1142⟩,⟨(R u103 Z1796 103),(R Z5316 u20 20),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2485 u80 80),(R Z6756 u68 68),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z500,Z3370,Z500,Z500⟩,⟨Z1236,Z4803,Z1236,Z1236⟩,⟨(R u103 Z2020 103),Z5720,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2617 113),Z7117,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z595,Z3620,Z595,Z595⟩,⟨Z1392,Z4985,Z1392,Z1392⟩,⟨Z2189,Z6126,Z2189,Z2189⟩,⟨(R u103 Z2829 103),Z7637,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3018,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z988,Z3982,Z988,Z988⟩,⟨(R u29 Z1568 29),(R (R Z5152 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2324 109),Z6581,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z353,Z3234,Z353,Z353⟩,⟨Z1169,Z4538,Z1169,Z1169⟩,⟨Z1837,(R Z5352 u20 20),Z1837,Z1837⟩,⟨(R u113 Z2506 113),(R Z6828 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z531,Z3467,Z531,Z531⟩,⟨Z1252,Z4855,Z1252,Z1252⟩,⟨Z2046,(R Z5958 u68 68),Z2046,Z2046⟩,⟨(R u124 Z2674 124),Z7247,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u16 Z729 16),Z3708,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1413,(R (R Z5059 u14 14) u78 78),Z1413,Z1413⟩,⟨Z2224,Z6202,Z2224,Z2224⟩,⟨Z2851,Z7704,Z2851,Z2851⟩⟩⟩,⟨⟨⟨Z218,Z3038,Z218,Z218⟩,⟨(R Z1041 u68 68),(R (R (R Z4126 u14 14) u20 20) u78 78),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1624,(R (R Z5186 u14 14) u78 78),Z1624,Z1624⟩,⟨(R u45 Z2386 45),Z6630,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u16 Z370 16),(R u126 Z3293 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1192,Z4747,Z1192,Z1192⟩,⟨(R u109 Z1906 109),Z5427,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2529 49),(R Z6873 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z551,Z3528,Z551,Z551⟩,⟨Z1321,(R (R Z4912 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u103 Z2065 103),(R Z6018 u68 68),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2757,Z7372,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z794 16),Z3760,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u124 Z1449 124),(R (R (R Z5078 u14 14) u20 20) u78 78),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2244,Z6350,Z2244,Z2244⟩,⟨Z2869,Z7797,Z2869,Z2869⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2875,Z7810,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3765,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1454 124),(R (R Z5088 u14 14) u78 78),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2255,Z6374,Z2255,Z2255⟩⟩,⟨⟨Z250,(R u124 Z3079 124),Z250,Z250⟩,⟨(R u93 Z1076 93),(R (R Z4138 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1647,(R Z5204 u20 20),Z1647,Z1647⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6650,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z383,Z3299,Z383,Z383⟩,⟨Z1197,(R (R Z4755 u14 14) u78 78),Z1197,Z1197⟩,⟨(R Z1945 u34 34),Z5450,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2552 113),(R Z6882 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z560,Z3540,Z560,Z560⟩,⟨Z1329,(R (R Z4920 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2072,Z6030,Z2072,Z2072⟩,⟨(R u126 Z2771 126),Z7504,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u113 Z2921 113),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z923,Z3824,Z923,Z923⟩,⟨(R u93 Z1486 93),(R (R Z5108 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2282 124),Z6442,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R Z295 u78 78),(R u124 Z3095 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1121,(R (R Z4175 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5264,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u16 Z2453 16),(R Z6720 u68 68),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z455,Z3325,Z455,Z455⟩,⟨(R Z1224 u20 20),(R Z4784 u20 20),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1974,Z5554,Z1974,Z1974⟩,⟨(R u49 Z2590 49),Z6990,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z576 16),Z3589,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1369,Z4953,Z1369,Z1369⟩,⟨(R u98 Z2164 98),Z6082,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z2812 u39 39),Z7576,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z2979 126),Z88,Z88⟩,⟨Z962,Z3868,Z962,Z962⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5131 u14 14) u78 78),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2309 45),Z6506,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z332,(R u126 Z3199 126),Z332,Z332⟩,⟨Z1147,(R Z4294 u20 20),Z1147,Z1147⟩,⟨(R u103 Z1809 103),(R Z5327 u20 20),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2492 49),(R Z6778 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3385,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1241,Z4813,Z1241,Z1241⟩,⟨(R u103 Z2025 103),Z5742,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7165,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z614 u80 80),Z3649,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1401,Z5006,Z1401,Z1401⟩,⟨Z2210,Z6150,Z2210,Z2210⟩,⟨Z2835,Z7656,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3024 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1022,Z4006,Z1022,Z1022⟩,⟨(R u93 Z1583 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2331 45),Z6602,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u16 Z358 16),(R Z3259 u125 125),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1174,Z4706,Z1174,Z1174⟩,⟨Z1849,(R Z5376 u20 20),Z1849,Z1849⟩,⟨(R u113 Z2512 113),(R Z6834 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z537,Z3493,Z537,Z537⟩,⟨(R u29 Z1266 29),Z4872,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2052 u39 39),(R Z5982 u68 68),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u113 Z2713 113),Z7271,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z771 u80 80),Z3722,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5064 u14 14) u78 78),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2233,Z6230,Z2233,Z2233⟩,⟨Z2857,Z7725,Z2857,Z2857⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2879,Z7819,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3794,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1458 124),(R (R Z5092 u14 14) u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2267 u60 60),Z6390,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R Z268 u14 14),(R u124 Z3083 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1091,(R (R Z4145 u14 14) u78 78),Z1091,Z1091⟩,⟨(R Z1655 u80 80),Z5218,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2420 109),Z6666,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R u126 (R u124 Z3303 124) 126),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1201,(R (R Z4759 u14 14) u78 78),Z1201,Z1201⟩,⟨(R Z1949 u34 34),Z5472,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6931,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z564,Z3547,Z564,Z564⟩,⟨Z1348,Z4933,Z1348,Z1348⟩,⟨(R u45 Z2084 45),Z6050,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2776,Z7538,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 Z2939 113),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,Z3829,Z927,Z927⟩,⟨(R u93 Z1491 93),(R (R Z5114 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2287 124),Z6462,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R Z299 u78 78),(R u124 Z3099 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1132,Z4210,Z1132,Z1132⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5298,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2466,(R Z6726 u68 68),Z2466,Z2466⟩⟩,⟨⟨(R Z481 u14 14),Z3339,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1229,(R Z4789 u20 20),Z1229,Z1229⟩,⟨(R u103 Z2009 103),Z5620,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2604 113),Z7015,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z580,Z3596,Z580,Z580⟩,⟨Z1381,Z4966,Z1381,Z1381⟩,⟨(R u98 Z2176 98),Z6097,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u103 Z2819 103),Z7604,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z2986 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z971,Z3882,Z971,Z971⟩,⟨(R u29 Z1555 29),(R (R Z5138 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),Z6530,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u103 Z336 103),(R u126 (R Z3207 u125 125) 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1155,Z4314,Z1155,Z1155⟩,⟨Z1824,(R Z5335 u20 20),Z1824,Z1824⟩,⟨(R u49 Z2496 49),(R Z6818 u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z512,Z3422,Z512,Z512⟩,⟨Z1245,Z4822,Z1245,Z1245⟩,⟨(R u103 Z2029 103),Z5807,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z2662 124),Z7227,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z618,Z3675,Z618,Z618⟩,⟨Z1406,Z5014,Z1406,Z1406⟩,⟨Z2215,Z6166,Z2215,Z2215⟩,⟨Z2844,Z7668,Z2844,Z2844⟩⟩⟩,⟨⟨⟨Z163,(R u124 Z3030 124),Z163,Z163⟩,⟨Z1030,Z4047,Z1030,Z1030⟩,⟨(R u93 Z1593 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6610,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z363,Z3264,Z363,Z363⟩,⟨Z1180,Z4734,Z1180,Z1180⟩,⟨(R u98 Z1856 98),(R Z5403 u20 20),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2519 113),(R Z6857 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z543,Z3500,Z543,Z543⟩,⟨(R u93 Z1292 93),(R (R (R Z4905 u14 14) u20 20) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2058 103),(R Z5997 u68 68),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2731 u125 125),Z7312,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z776,Z3732,Z776,Z776⟩,⟨Z1442,(R (R Z5069 u14 14) u78 78),Z1442,Z1442⟩,⟨Z2237,Z6258,Z2237,Z2237⟩,⟨Z2862,Z7769,Z2862,Z2862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2887,Z7829,(R u65 Z19 65)⟩,⟨Z900,Z3800,Z900,Z900⟩,⟨(R u29 Z1470 29),(R (R Z5097 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2272,Z6407,Z2272,Z2272⟩⟩,⟨⟨(R Z273 u14 14),(R u124 Z3087 124),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1108,(R (R Z4155 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5242,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2424 109),Z6681,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R u124 Z3307 124),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1209,(R (R Z4764 u14 14) u78 78),Z1209,Z1209⟩,⟨(R u98 Z1957 98),Z5522,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2576 49),Z6970,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z568,Z3574,Z568,Z568⟩,⟨Z1354,(R Z4939 u20 20),Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z6065,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2783,Z7542,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z2968 u60 60) u62 62),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,Z3850,Z933,Z933⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5120 u14 14) u78 78),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2299 45),Z6478,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z321,(R u124 Z3103 124),Z321,Z321⟩,⟨Z1137,(R Z4254 u20 20),Z1137,Z1137⟩,⟨(R Z1788 u39 39),Z5309,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2482,(R Z6748 u68 68),Z2482,Z2482⟩⟩,⟨⟨Z488,Z3355,Z488,Z488⟩,⟨Z1233,Z4800,Z1233,Z1233⟩,⟨(R u103 Z2015 103),Z5701,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2614 113),Z7045,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z584 16),Z3617,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1388,Z4979,Z1388,Z1388⟩,⟨(R u98 Z2180 98),Z6114,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u103 Z2823 103),Z7625,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 Z2990 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z984,Z3886,Z984,Z984⟩,⟨(R u29 Z1565 29),(R (R Z5143 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2319 109),Z6574,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3216,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1161,Z4354,Z1161,Z1161⟩,⟨Z1828,(R Z5347 u20 20),Z1828,Z1828⟩,⟨(R u49 Z2500 49),(R Z6823 u68 68),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z522,Z3460,Z522,Z522⟩,⟨Z1249,Z4849,Z1249,Z1249⟩,⟨Z2043,Z5935,Z2043,Z2043⟩,⟨(R u124 Z2671 124),Z7241,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3694,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1410,Z5053,Z1410,Z1410⟩,⟨Z2220,Z6186,Z2220,Z2220⟩,⟨Z2848,Z7680,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R u124 Z3034 124),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1038 u68 68),Z4082,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1606,(R (R Z5179 u14 14) u78 78),Z1606,Z1606⟩,⟨Z2382,Z6626,Z2382,Z2382⟩⟩,⟨⟨(R u16 Z367 16),Z3284,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1187,Z4738,Z1187,Z1187⟩,⟨(R u45 Z1880 45),Z5419,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2524 49),(R Z6865 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z547,Z3506,Z547,Z547⟩,⟨Z1309,(R (R Z4909 u14 14) u78 78),Z1309,Z1309⟩,⟨(R u103 Z2062 103),(R Z6006 u68 68),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2750,Z7341,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z785 16),Z3756,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u124 Z1446 124),(R (R (R Z5075 u14 14) u20 20) u78 78),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2241,Z6278,Z2241,Z2241⟩,⟨Z2866,Z7789,Z2866,Z2866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2891,Z7846,(R u65 Z24 65)⟩,⟨(R Z907 u20 20),Z3817,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1478 29),(R (R Z5103 u14 14) u78 78),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2277,Z6426,Z2277,Z2277⟩⟩,⟨⟨Z286,(R u124 Z3091 124),Z286,Z286⟩,⟨Z1116,(R (R Z4169 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u98 Z1751 98),Z5253,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u16 Z2448 16),Z6694,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨(R u65 Z434 65),Z3318,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1216,Z4770,Z1216,Z1216⟩,⟨Z1966,Z5533,Z1966,Z1966⟩,⟨(R u49 Z2586 49),Z6976,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 Z572 16),Z3581,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1358,(R Z4946 u20 20),Z1358,Z1358⟩,⟨Z2152,Z6073,Z2152,Z2152⟩,⟨Z2805,Z7551,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u126 (R u124 Z2973 124) 126),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z954,Z3856,Z954,Z954⟩,⟨(R u93 Z1527 93),(R (R Z5126 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2304 45),Z6491,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z328,(R u45 (R u29 Z3125 29) 45),Z328,Z328⟩,⟨Z1143,(R Z4266 u20 20),Z1143,Z1143⟩,⟨(R u103 Z1797 103),(R Z5317 u20 20),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2486 u80 80),(R Z6757 u68 68),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z501,Z3372,Z501,Z501⟩,⟨Z1237,Z4804,Z1237,Z1237⟩,⟨(R u103 Z2021 103),Z5732,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2628,Z7127,Z2628,Z2628⟩⟩,⟨⟨Z601,Z3642,Z601,Z601⟩,⟨Z1394,Z4986,Z1394,Z1394⟩,⟨Z2197,Z6134,Z2197,Z2197⟩,⟨(R u103 Z2830 103),Z7641,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3020 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,(R Z3986 u20 20),Z1016,Z1016⟩,⟨(R u29 Z1569 29),(R (R Z5153 u14 14) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2326 109),Z6582,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z354,Z3235,Z354,Z354⟩,⟨Z1170,Z4550,Z1170,Z1170⟩,⟨Z1838,(R Z5353 u20 20),Z1838,Z1838⟩,⟨(R u113 Z2507 113),(R Z6830 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z533,Z3471,Z533,Z533⟩,⟨Z1253,Z4858,Z1253,Z1253⟩,⟨Z2047,(R Z5962 u68 68),Z2047,Z2047⟩,⟨Z2677,Z7257,Z2677,Z2677⟩⟩,⟨⟨Z750,Z3712,Z750,Z750⟩,⟨Z1414,(R (R Z5060 u14 14) u78 78),Z1414,Z1414⟩,⟨Z2229,Z6206,Z2229,Z2229⟩,⟨Z2852,Z7705,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3042,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,(R (R Z4130 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u16 Z1625 16),(R (R Z5189 u14 14) u78 78),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2394 45),Z6633,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u16 Z371 16),(R u126 Z3294 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1193,(R (R Z4751 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5438,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2531 49),(R Z6874 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z555,Z3531,Z555,Z555⟩,⟨Z1322,(R (R Z4914 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u103 Z2066 103),(R Z6022 u68 68),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u126 Z2762 126),Z7376,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u16 Z795 16),Z3761,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1450,(R (R (R Z5082 u14 14) u20 20) u78 78),Z1450,Z1450⟩,⟨Z2246,Z6354,Z2246,Z2246⟩,⟨Z2870,Z7798,Z2870,Z2870⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2876,Z7814,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3767,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1455 124),(R (R Z5089 u14 14) u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2260,Z6378,Z2260,Z2260⟩⟩,⟨⟨Z257,(R u124 Z3080 124),Z257,Z257⟩,⟨(R u93 Z1077 93),(R (R Z4139 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1650,(R Z5207 u20 20),Z1650,Z1650⟩,⟨(R u109 Z2411 109),Z6654,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z389,Z3300,Z389,Z389⟩,⟨Z1198,(R (R Z4756 u14 14) u78 78),Z1198,Z1198⟩,⟨(R Z1946 u34 34),Z5459,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2553 113),Z6896,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z561,Z3542,Z561,Z561⟩,⟨Z1335,(R Z4921 u20 20),Z1335,Z1335⟩,⟨Z2075,Z6034,Z2075,Z2075⟩,⟨Z2773,Z7514,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u113 Z2927 113),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z3825,Z924,Z924⟩,⟨(R u93 Z1487 93),(R (R Z5109 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2284 124),Z6446,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z296,(R u124 Z3096 124),Z296,Z296⟩,⟨Z1124,(R (R Z4186 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5267,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u16 Z2454 16),(R Z6723 u68 68),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z459,Z3328,Z459,Z459⟩,⟨(R Z1226 u20 20),(R Z4785 u20 20),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u103 Z2004 103),Z5577,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u49 Z2591 49),Z6991,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z577 16),Z3591,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1370,Z4956,Z1370,Z1370⟩,⟨(R u98 Z2170 98),Z6086,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u103 Z2816 103),Z7579,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 (R u124 Z2983 124) 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z967,Z3875,Z967,Z967⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5133 u14 14) u78 78),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2310 45),Z6510,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u103 Z333 103),(R u126 Z3201 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1148,(R Z4298 u20 20),Z1148,Z1148⟩,⟨(R Z1815 u97 97),(R Z5329 u20 20),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2493 49),(R Z6798 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z509,Z3403,Z509,Z509⟩,⟨Z1242,Z4815,Z1242,Z1242⟩,⟨(R u103 Z2026 103),Z5749,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7177,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R Z615 u68 68),Z3651,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1402,Z5007,Z1402,Z1402⟩,⟨Z2211,Z6154,Z2211,Z2211⟩,⟨Z2840,Z7659,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R u124 Z3026 124),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1024,Z4010,Z1024,Z1024⟩,⟨(R u93 Z1590 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),Z6603,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z359,(R Z3260 u125 125),Z359,Z359⟩,⟨Z1175,Z4707,Z1175,Z1175⟩,⟨Z1850,(R Z5377 u20 20),Z1850,Z1850⟩,⟨(R u113 Z2514 113),(R Z6838 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z539,Z3495,Z539,Z539⟩,⟨(R u93 Z1281 93),Z4885,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2053 u39 39),(R Z5986 u68 68),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u113 Z2714 113),Z7277,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z772 u80 80),Z3724,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5066 u14 14) u78 78),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2234,Z6238,Z2234,Z2234⟩,⟨Z2858,Z7726,Z2858,Z2858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2880,Z7822,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3795,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u124 Z1459 124),(R (R Z5093 u14 14) u78 78),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R Z2268 u60 60),Z6394,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R Z269 u14 14),(R u124 Z3084 124),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1095,(R (R Z4146 u14 14) u78 78),Z1095,Z1095⟩,⟨(R Z1656 u80 80),Z5222,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2421 109),Z6670,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z402 u68 68),(R u126 Z3304 126),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1203,(R (R Z4761 u14 14) u78 78),Z1203,Z1203⟩,⟨(R Z1950 u34 34),Z5476,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2557 113),Z6951,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z565,Z3550,Z565,Z565⟩,⟨Z1349,Z4936,Z1349,Z1349⟩,⟨(R u109 Z2110 109),Z6054,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2777 126),Z7539,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2942 u125 125),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z930,Z3830,Z930,Z930⟩,⟨(R u93 Z1493 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2288 124),Z6466,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z300,(R u124 Z3100 124),Z300,Z300⟩,⟨Z1133,Z4219,Z1133,Z1133⟩,⟨Z1765,Z5299,Z1765,Z1765⟩,⟨Z2467,(R Z6730 u68 68),Z2467,Z2467⟩⟩,⟨⟨(R Z482 u14 14),Z3351,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1230,(R Z4794 u20 20),Z1230,Z1230⟩,⟨(R u103 Z2010 103),Z5658,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2605 113),Z7021,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z581,Z3613,Z581,Z581⟩,⟨Z1382,Z4968,Z1382,Z1382⟩,⟨(R u98 Z2177 98),Z6098,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2820,Z7605,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z2987 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z972,Z3883,Z972,Z972⟩,⟨(R u29 Z1556 29),(R (R Z5139 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2315 109),Z6531,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u103 Z341 103),(R u126 (R Z3208 u125 125) 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1157,Z4319,Z1157,Z1157⟩,⟨Z1825,(R Z5340 u20 20),Z1825,Z1825⟩,⟨(R u49 Z2497 49),(R Z6820 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z513,Z3427,Z513,Z513⟩,⟨Z1246,Z4828,Z1246,Z1246⟩,⟨Z2030,Z5810,Z2030,Z2030⟩,⟨(R u124 Z2663 124),Z7230,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3677,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1407,Z5015,Z1407,Z1407⟩,⟨Z2217,Z6178,Z2217,Z2217⟩,⟨Z2845,Z7669,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u124 Z3031 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1033,(R (R Z4050 u14 14) u78 78),Z1033,Z1033⟩,⟨(R u93 Z1594 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2360 109),Z6614,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u16 Z364 16),Z3272,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1181,(R Z4735 u20 20),Z1181,Z1181⟩,⟨(R u98 Z1858 98),(R Z5404 u20 20),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6858 u68 68),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z544,Z3501,Z544,Z544⟩,⟨(R u93 Z1293 93),(R (R Z4906 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2059 103),(R Z5998 u68 68),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2734,Z7320,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z782 16),Z3733,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u124 Z1443 124),(R (R Z5072 u14 14) u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2238,Z6262,Z2238,Z2238⟩,⟨Z2863,Z7771,Z2863,Z2863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2888,Z7831,(R u65 Z20 65)⟩,⟨Z901,Z3811,Z901,Z901⟩,⟨(R u29 Z1474 29),(R (R Z5098 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2274 124),Z6414,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z276,(R u124 Z3088 124),Z276,Z276⟩,⟨Z1111,(R (R Z4163 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5243,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6682,Z2435,Z2435⟩⟩,⟨⟨Z406,(R u124 Z3308 124),Z406,Z406⟩,⟨Z1210,(R (R Z4767 u14 14) u78 78),Z1210,Z1210⟩,⟨(R u98 Z1961 98),Z5526,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u49 Z2577 49),Z6971,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z569,Z3575,Z569,Z569⟩,⟨Z1355,(R Z4940 u20 20),Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z6066,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z7543,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z2969 u60 60) u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z3852,Z934,Z934⟩,⟨(R u29 Z1501 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2300 45),Z6482,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z322 u39 39),(R u124 Z3104 124),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1138,(R Z4258 u20 20),Z1138,Z1138⟩,⟨Z1789,(R Z5313 u20 20),Z1789,Z1789⟩,⟨(R Z2483 u80 80),(R Z6753 u68 68),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z489,Z3357,Z489,Z489⟩,⟨Z1234,Z4801,Z1234,Z1234⟩,⟨(R u103 Z2016 103),Z5711,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2615 113),Z7087,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z585,Z3618,Z585,Z585⟩,⟨Z1389,Z4981,Z1389,Z1389⟩,⟨(R u98 Z2182 98),Z6118,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u103 Z2827 103),Z7634,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u126 Z2991 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z985,(R (R Z3978 u14 14) u78 78),Z985,Z985⟩,⟨(R u29 Z1566 29),(R (R Z5144 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2321 109),Z6577,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3232,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1165,Z4422,Z1165,Z1165⟩,⟨Z1835,(R Z5348 u20 20),Z1835,Z1835⟩,⟨(R u49 Z2502 49),(R Z6825 u68 68),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z524,Z3462,Z524,Z524⟩,⟨Z1250,Z4850,Z1250,Z1250⟩,⟨Z2044,Z5939,Z2044,Z2044⟩,⟨(R u124 Z2672 124),Z7242,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3696,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1411,(R (R (R Z5057 u14 14) u20 20) u78 78),Z1411,Z1411⟩,⟨Z2221,Z6187,Z2221,Z2221⟩,⟨Z2849,Z7697,Z2849,Z2849⟩⟩⟩,⟨⟨⟨Z194,(R u124 Z3035 124),Z194,Z194⟩,⟨(R Z1039 u68 68),(R (R Z4122 u14 14) u78 78),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1617,(R (R Z5182 u14 14) u78 78),Z1617,Z1617⟩,⟨(R u45 Z2383 45),Z6627,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u16 Z368 16),(R u126 (R u124 Z3291 124) 126),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1190,Z4740,Z1190,Z1190⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5420,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2526 49),(R Z6868 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z548,Z3517,Z548,Z548⟩,⟨Z1315,(R (R Z4910 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u103 Z2063 103),(R Z6010 u68 68),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2755 u62 62),Z7352,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u16 Z786 16),Z3758,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1447,(R (R (R Z5076 u14 14) u20 20) u78 78),Z1447,Z1447⟩,⟨Z2242,Z6289,Z2242,Z2242⟩,⟨Z2867,Z7793,Z2867,Z2867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2892,Z7848,(R u65 Z25 65)⟩,⟨Z920,Z3818,Z920,Z920⟩,⟨(R u29 Z1483 29),(R (R Z5104 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2278 124),Z6430,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z289,(R u124 Z3092 124),Z289,Z289⟩,⟨Z1117,(R (R Z4170 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u98 Z1753 98),Z5261,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u16 Z2450 16),Z6698,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R u65 Z441 65),Z3319,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1217,Z4771,Z1217,Z1217⟩,⟨(R u98 Z1967 98),Z5537,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u49 Z2587 49),Z6980,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z573,Z3582,Z573,Z573⟩,⟨Z1359,(R Z4947 u20 20),Z1359,Z1359⟩,⟨(R Z2157 u34 34),Z6074,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z2808 u39 39),Z7559,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z2975 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z957 u20 20),Z3857,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1528 93),(R (R Z5127 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2305 45),Z6497,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z329,(R u126 Z3195 126),Z329,Z329⟩,⟨Z1144,(R Z4270 u20 20),Z1144,Z1144⟩,⟨(R u103 Z1798 103),(R Z5318 u20 20),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2487 u80 80),(R Z6758 u68 68),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z505,Z3373,Z505,Z505⟩,⟨Z1238,Z4808,Z1238,Z1238⟩,⟨(R u103 Z2022 103),Z5733,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2649 u60 60),Z7144,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z607,Z3644,Z607,Z607⟩,⟨Z1395,Z4987,Z1395,Z1395⟩,⟨Z2198,Z6138,Z2198,Z2198⟩,⟨Z2831,Z7642,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3021 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1017,Z3990,Z1017,Z1017⟩,⟨(R u93 Z1580 93),(R (R Z5156 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6586,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u16 Z355 16),Z3237,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1171,Z4551,Z1171,Z1171⟩,⟨(R u98 Z1845 98),(R Z5359 u20 20),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2508 113),(R Z6831 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z534,Z3488,Z534,Z534⟩,⟨Z1254,Z4859,Z1254,Z1254⟩,⟨Z2048,(R Z5966 u68 68),Z2048,Z2048⟩,⟨Z2681,Z7264,Z2681,Z2681⟩⟩,⟨⟨Z767,Z3716,Z767,Z767⟩,⟨Z1416,(R (R Z5061 u14 14) u78 78),Z1416,Z1416⟩,⟨Z2230,Z6210,Z2230,Z2230⟩,⟨Z2853,Z7706,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3043,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),(R (R Z4131 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u16 Z1626 16),(R Z5193 u20 20),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u45 Z2395 45),Z6634,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z372,(R u124 Z3295 124),Z372,Z372⟩,⟨Z1194,(R (R (R Z4752 u14 14) u20 20) u78 78),Z1194,Z1194⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5439,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2549 113),(R Z6876 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z556,Z3533,Z556,Z556⟩,⟨Z1323,(R (R Z4915 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2069,(R Z6025 u68 68),Z2069,Z2069⟩,⟨Z2764,Z7382,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z796 16),Z3762,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1451,(R (R (R Z5083 u14 14) u20 20) u78 78),Z1451,Z1451⟩,⟨Z2247,Z6358,Z2247,Z2247⟩,⟨Z2871,Z7800,Z2871,Z2871⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39671 ok39671)
