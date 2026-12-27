import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s21745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335342) (lf 57349) (lf 57349)) (node (lf 1044936279761125512) (lf 86865713938462) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16577650887) (lf 1008922872280514644) (lf 16577650887) (lf 16577650887)) (lf 9335178535360133824700)) (node (node (lf 1122439) (lf 1335408) (lf 1122439) (lf 1122439)) (node (lf 35737953558581) (lf 139646432968748) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523603999) (lf 1130504672680280102) (lf 8523603999) (lf 8523603999)) (lf 3277089)) (node (node (lf 86321931657349) (lf 1008889885857513496) (lf 86321931657349) (lf 86321931657349)) (node (lf 139650796011678) (lf 8264961099116549947444) (lf 139650796011678) (lf 139650796011678)) (node (lf 16577847527) (lf 9445363544462503018504) (lf 16577847527) (lf 16577847527)) (lf 3359063)) (node (node (lf 1946329101) (lf 7526983236581629083676) (lf 1946329101) (lf 1946329101)) (node (lf 1679437) (lf 963882476215304256) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 8707800033984021921814) (lf 16577896691) (lf 16577896691)) (lf 10939990040))) (node (node (node (lf 1335443) (lf 1008906378532118582) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594852390) (lf 10603724830) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1843353) (lf 1130511267736879112) (lf 1843353) (lf 1843353)) (lf 70927023841377)) (node (node (lf 42334217805837) (lf 1144031961552699459) (lf 42334217805837) (lf 42334217805837)) (node (lf 499763) (lf 963886874261880876) (lf 499763) (lf 499763)) (node (lf 942183) (lf 1130533261190987832) (lf 942183) (lf 942183)) (lf 3506477)) (node (node (lf 47830836387863) (lf 7379508360984463310872) (lf 47830836387863) (lf 47830836387863)) (node (lf 46734412128261) (lf 8265060178308352278580) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908937) (lf 8560181037701221892104) (lf 1908937) (lf 1908937)) (lf 3195235)) (node (node (lf 8191210140077751713934) (lf 810733699129049116) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 130306155323589) (lf 1008923970718318656) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023543) (lf 8707800052675719594040) (lf 2023543) (lf 2023543)) (lf 900827138327379996))) (node (node (node (lf 11074117765) (lf 123151745310784) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864357) (lf 123155906297886) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827019) (lf 1130485979774369812) (lf 1827019) (lf 1827019)) (lf 3195139)) (node (node (lf 10671480971) (lf 702645107840745496) (lf 10671480971) (lf 10671480971)) (node (lf 2056371) (lf 1008906378532012078) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 1130533262130511942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803)) (node (node (lf 100615985488007) (lf 954846689523925016) (lf 100615985488007) (lf 100615985488007)) (node (lf 8486466154191170060422) (lf 12214337590) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127639757) (lf 9076861011850404134926) (lf 139104127639757) (lf 139104127639757)) (lf 3277173)) (node (node (lf 417827) (lf 9371846795140289593372) (lf 417827) (lf 417827)) (node (lf 15101206733) (lf 138551887888456) (lf 15101206733) (lf 15101206733)) (node (lf 17249001705) (lf 9076861041537218084932) (lf 17249001705) (lf 17249001705)) (lf 10603749406))) (node (node (node (lf 4765048839) (lf 954875282128011340) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508531) (lf 98960341893164) (lf 65424767508531) (lf 65424767508531)) (node (lf 8389369885) (lf 1130511268676403222) (lf 8389369885) (lf 8389369885)) (lf 3260685)) (node (node (lf 12013723795) (lf 711652308303462424) (lf 12013723795) (lf 12013723795)) (node (lf 16980091037) (lf 14362001454) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 1130534364192292972) (lf 15906676901) (lf 15906676901)) (lf 3342663)) (node (node (lf 31337759285257) (lf 117657945423896) (lf 31337759285257) (lf 31337759285257)) (node (lf 128106595147973) (lf 123157516910646) (lf 128106595147973) (lf 128106595147973)) (node (lf 17047609574) (lf 8781541973183208931348) (lf 17047609574) (lf 17047609574)) (lf 3539325)) (node (node (lf 10847144912192639614982) (lf 9298167905236374257692) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14295916693) (lf 1135019264605814860) (lf 14295916693) (lf 14295916693)) (node (lf 1007723) (lf 8781713156148537688168) (lf 1007723) (lf 1007723)) (lf 98960543219756)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432993326) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 1144001175226794014) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798001593970114710) (lf 1144031961552912470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 115457138711704186634616894)) (node (node (lf 13490135177) (lf 16912449603) (lf 13490135177) (lf 13490135177)) (node (lf 1405154423445291032) (lf 1135017065582231596) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14967038111) (lf 1130531060959739942) (lf 14967038111) (lf 14967038111)) (lf 3260709)) (node (node (lf 117108257235077) (lf 810731499300438040) (lf 117108257235077) (lf 117108257235077)) (node (lf 11806492703664705601592) (lf 918833285130879028) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 8707529810309797806088) (lf 16577781927) (lf 16577781927)) (lf 3359067)) (node (node (lf 846763051944411276) (lf 9297870667660967264284) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535388872717) (lf 1144026463994478656) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056519836713138) (lf 8781713111068560949270) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212585173016))) (node (node (node (lf 872488965) (lf 1144021519950659638) (lf 872488965) (lf 872488965)) (node (lf 3691405331) (lf 86868935311390) (lf 3691405331) (lf 3691405331)) (node (lf 761931) (lf 1130533257969762312) (lf 761931) (lf 761931)) (lf 70927023611969)) (node (node (lf 13758472331) (lf 1135030262339436640) (lf 13758472331) (lf 13758472331)) (node (lf 516123) (lf 123152819290156) (lf 516123) (lf 516123)) (node (lf 1892581) (lf 1153059505665212472) (lf 1892581) (lf 1892581)) (lf 3506479)) (node (node (lf 84023517438318590189256710) (lf 9371756720948718764056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 117111747289221) (lf 123157382692916) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726091) (lf 8781587002582412951560) (lf 15906726091) (lf 15906726091)) (lf 3228009)) (node (node (lf 4362330137) (lf 7527091322972686172188) (lf 4362330137) (lf 4362330137)) (node (lf 8707800064226900869260) (lf 1135030259721961536) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13798732086116386390070) (lf 9076861034940148318264) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 1008895937198424092))) (node (node (node (lf 13221798021) (lf 138549404860480) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573477) (lf 8265096195010743402526) (lf 134702322573477) (lf 134702322573477)) (node (lf 1663131) (lf 882790749048438804) (lf 1663131) (lf 1663131)) (lf 3449251)) (node (node (lf 1171597) (lf 7526974227183351070744) (lf 1171597) (lf 1171597)) (node (lf 4362575925) (lf 112155286831150) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 1153059506604736582) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 1134990677303099416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 57729259987013) (lf 1144014369366474806) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233612) (lf 7674521155976508391444) (lf 130307833233612) (lf 130307833233612)) (lf 3252619)) (node (node (lf 1466531) (lf 918820093407363100) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 123158993305676) (lf 14430150867) (lf 14430150867)) (node (lf 2023609) (lf 8707800060372300988486) (lf 2023609) (lf 2023609)) (lf 963859941058854942))) (node (node (node (lf 11208351879) (lf 1008918473160097859) (lf 11208351879) (lf 11208351879)) (node (lf 65424633258023) (lf 1135006070465789996) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832804045) (lf 1130534358420930582) (lf 14832804045) (lf 14832804045)) (lf 3195157)) (node (node (lf 29139004497941) (lf 7895918115857467949080) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362592303) (lf 963886874261880878) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 1108015258960576620) (lf 1892455) (lf 1892455)) (lf 3391821)) (node (node (lf 10268893321) (lf 139648178307096) (lf 10268893321) (lf 10268893321)) (node (lf 15638012103) (lf 7896161326730020814902) (lf 15638012103) (lf 15638012103)) (node (lf 62129856913489) (lf 8781695095570539806740) (lf 62129856913489) (lf 62129856913489)) (lf 3441023)) (node (node (lf 1035927981061849222) (lf 9372080982320913285148) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295802005) (lf 139652204838996) (lf 14295802005) (lf 14295802005)) (node (lf 2056427) (lf 9445804950002544263272) (lf 2056427) (lf 2056427)) (lf 112161125400620)))) (node (node (node (node (lf 1335429) (lf 918833285130903604) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059428) (lf 8264952079822667284510) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101255833) (lf 1144052852273938544) (lf 15101255833) (lf 15101255833)) (lf 141304358887615)) (node (node (lf 11476770955) (lf 963886874261880899) (lf 11476770955) (lf 11476770955)) (node (lf 101717107974297) (lf 1135019264605519916) (lf 101717107974297) (lf 101717107974297)) (node (lf 12987084341976450695248) (lf 1130538757541249062) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3227943)) (node (node (lf 6641530511650192507012) (lf 10200924184) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 680003) (lf 98963563216948) (lf 680003) (lf 680003)) (node (lf 13282160193960349040712) (lf 7305658325498614562824) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490139)) (node (node (lf 8117414155484147122316) (lf 10469343260) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 100344237589254090412032012) (lf 917568) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727329169461) (lf 9076861023945032040484) (lf 68727329169461) (lf 68727329169461)) (lf 1144021517937393688))) (node (node (node (lf 2483134469) (lf 112163272884288) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 112160789856286) (lf 12282388627) (lf 12282388627)) (node (lf 778267) (lf 1153059502443986952) (lf 778267) (lf 778267)) (lf 70926084087873)) (node (node (lf 13758603405) (lf 138549404860528) (lf 13758603405) (lf 13758603405)) (node (lf 1548467) (lf 1144052852273938476) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 1130531062973005892) (lf 1925351) (lf 1925351)) (lf 3522869)) (node (node (lf 100615582834835) (lf 100065759117336) (lf 100615582834835) (lf 100615582834835)) (node (lf 8412670170696942895236) (lf 954862084565925940) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 9003074032256896827400) (lf 1941613) (lf 1941613)) (lf 3457387)) (node (node (lf 6509797401) (lf 10469507100) (lf 6509797401) (lf 6509797401)) (node (lf 1712209) (lf 1144052852273938496) (lf 1712209) (lf 1712209)) (node (lf 17114783959) (lf 8560181070686570725444) (lf 17114783959) (lf 17114783959)) (lf 810734798842003486))) (node (node (node (lf 1543577607) (lf 139646432993344) (lf 1543577607) (lf 1543577607)) (node (lf 9002857885867424759972) (lf 9371909846634584522782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510321741) (lf 1130533258775068692) (lf 6510321741) (lf 6510321741)) (lf 3178761)) (node (node (lf 1155209) (lf 8264843990133075312664) (lf 1155209) (lf 1155209)) (node (lf 4094074925) (lf 139646432968750) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 1130537660848177232) (lf 7852564549) (lf 7852564549)) (lf 3506497)) (node (node (lf 1253401) (lf 7896107267041817853976) (lf 1253401) (lf 1253401)) (node (lf 57729259986953) (lf 900819988549009462) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 7305739396888977145876) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 10773348927598900822020) (lf 117658213859356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1744981) (lf 7896161338824648720460) (lf 1744981) (lf 1744981)) (node (lf 2007273) (lf 9445804931310846591046) (lf 2007273) (lf 2007273)) (lf 1008893184392585246))) (node (node (node (lf 13356032135) (lf 1135019264605519939) (lf 13356032135) (lf 13356032135)) (node (lf 105015642742935) (lf 1008906378532012076) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 1130504672546062372) (lf 14832738461) (lf 14832738461)) (lf 3375389)) (node (node (lf 83418980840614172431630340) (lf 9371657641756916432920) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228309023) (lf 1144031961552699438) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 1153059509154873452) (lf 7047274535) (lf 7047274535)) (lf 3178833)) (node (node (lf 253979) (lf 9298122867041077215256) (lf 253979) (lf 253979)) (node (lf 13490495625) (lf 9371954895824997842998) (lf 13490495625) (lf 13490495625)) (node (lf 70926084186193) (lf 9445804903823055896596) (lf 70926084186193) (lf 70926084186193)) (lf 878288798956634136)) (node (node (lf 1908903) (lf 10603560990) (lf 1908903) (lf 1908903)) (node (lf 9003002017000365523092) (lf 139652339056726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658419772) (lf 9445840980998586548332) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 116559171977260)))) (node (node (node (node (lf 1335431) (lf 1008905279020490804) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 8264961087021922041886) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843413) (lf 1130485978969063432) (lf 1843413) (lf 1843413)) (lf 9445881521099197104318)) (node (node (lf 7453250302387237781643) (lf 1144030862041055299) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416639129) (lf 15033172012) (lf 12416639129) (lf 12416639129)) (node (lf 17248821469) (lf 1130517868027969592) (lf 17248821469) (lf 17248821469)) (lf 3375405)) (node (node (lf 7822230220957683957892) (lf 1134990677302951960) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1728707) (lf 7822320306140008218676) (lf 1728707) (lf 1728707)) (node (lf 1621357445551800392) (lf 8560172030501967134728) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3490145)) (node (node (lf 855771350710796430) (lf 918820090991198236) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 100344827939109294114897932) (lf 1008922871206674496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980549845) (lf 9076861025044543668262) (lf 16980549845) (lf 16980549845)) (lf 89620667170844))) (node (node (node (lf 4630814725) (lf 116553870237760) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579221) (lf 918821192918990878) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810643) (lf 882783600545136654) (lf 1810643) (lf 1810643)) (lf 17249050849)) (node (node (lf 25840603750407) (lf 1144052852273938499) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564851) (lf 900819985864507438) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 1130538759554515012) (lf 1990891) (lf 1990891)) (lf 3211577)) (node (node (lf 100615582834823) (lf 9371765728147973521432) (lf 100615582834823) (lf 100615582834823)) (node (lf 98531217821732469624815622) (lf 9371954894725486215220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722466349) (lf 8707691942095406694412) (lf 62129722466349) (lf 62129722466349)) (lf 3375473)) (node (node (lf 1297089473536049176) (lf 1134992876326354972) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 62128917192777) (lf 9371864833728054919240) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372058511608756486326) (lf 8560226106682844512324) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 918823944785068062))) (node (node (node (lf 2617368583) (lf 1144024264971190339) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424645268) (lf 1134993975838375966) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389369941) (lf 1153002877058244628) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 1543675923) (lf 711652306961285144) (lf 1543675923) (lf 1543675923)) (node (lf 8389107757) (lf 1008918473160097838) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 1130537662458789992) (lf 15638241477) (lf 15638241477)) (lf 3293509)) (node (node (lf 3825410071) (lf 7896125281440327368728) (lf 3825410071) (lf 3825410071)) (node (lf 57729796874249) (lf 9298077847537477845046) (lf 57729796874249) (lf 57729796874249)) (node (lf 139654017663206) (lf 7674728321559367811092) (lf 139654017663206) (lf 139654017663206)) (lf 3416479)) (node (node (lf 1026919682161262724) (lf 139648446742556) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12544308438262509879316) (lf 9298122895628379537484) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1908921) (lf 9076861048134287851600) (lf 1908921) (lf 1908921)) (lf 1134996726899245086))) (node (node (node (lf 9740205143286557491204) (lf 14362001475) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653869361651925142) (lf 117653516058668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 1130531060825522212) (lf 8523620447) (lf 8523620447)) (lf 3490077)) (node (node (lf 117108257235091) (lf 918817891967926296) (lf 117108257235091) (lf 117108257235091)) (node (lf 8523341855) (lf 139646433361966) (lf 8523341855) (lf 8523341855)) (node (lf 7986798631) (lf 1153059509289091182) (lf 7986798631) (lf 7986798631)) (lf 3424597)) (node (node (lf 1302683) (lf 9372080980121890029592) (lf 1302683) (lf 1302683)) (node (lf 5167996939) (lf 13422362688) (lf 5167996939) (lf 5167996939)) (node (lf 13577380161132188991568) (lf 9445561710542689075222) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 107212584779800)) (node (node (lf 1515657) (lf 86868935147550) (lf 1515657) (lf 1515657)) (node (lf 12617996332616565440534) (lf 16912449648) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 9445872513900345131228) (lf 10939662380))))) (node (node (node (node (node (lf 90117) (lf 548910) (lf 90117) (lf 90117)) (node (lf 3154485291) (lf 10603577374) (lf 3154485291) (lf 3154485291)) (node (lf 14430036119) (lf 9298167936022699835476) (lf 14430036119) (lf 14430036119)) (lf 2089087)) (node (node (lf 10268778629) (lf 917571) (lf 10268778629) (lf 10268778629)) (node (lf 31339772813337) (lf 13422362668) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114603743) (lf 1130511269750145062) (lf 17114603743) (lf 17114603743)) (lf 3178789)) (node (node (lf 99516339658901) (lf 83570400264216) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362592313) (lf 819754095744565300) (lf 4362592313) (lf 4362592313)) (node (lf 16040911047) (lf 7231790284410349322248) (lf 16040911047) (lf 16040911047)) (lf 3408215)) (node (node (lf 85837127663780156267462668) (lf 86871887822876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535388921925) (lf 1008918473160097856) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443662547) (lf 8781587010278994346006) (lf 16443662547) (lf 16443662547)) (lf 10201096216))) (node (node (node (lf 1597587) (lf 107214598438966) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852366) (lf 954849988058808350) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1646745) (lf 1130512367248523272) (lf 1646745) (lf 1646745)) (lf 70927023841345)) (node (node (lf 9887797112474035109892) (lf 1144031966183538774) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 499755) (lf 1008922871206674476) (lf 499755) (lf 499755)) (node (lf 843843) (lf 1130534360702631992) (lf 843843) (lf 843843)) (lf 3359023)) (node (node (lf 47832447000599) (lf 7527082313574408159256) (lf 47832447000599) (lf 47832447000599)) (node (lf 97926681079912863791333380) (lf 9298077846437966217268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 9445624753240890982408) (lf 7449976939) (lf 7449976939)) (lf 3309923)) (node (node (lf 2080612377) (lf 7379508363183486566428) (lf 2080612377) (lf 2080612377)) (node (lf 114912724033677) (lf 117655261069376) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975031351) (lf 8781587028970692018232) (lf 69826975031351) (lf 69826975031351)) (lf 10940022812))) (node (node (node (lf 13221601413) (lf 123158389325888) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864341) (lf 10604118046) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056415) (lf 1130493676355878932) (lf 2056415) (lf 2056415)) (lf 3219847)) (node (node (lf 10671480967) (lf 6715317487938654404632) (lf 10671480967) (lf 10671480967)) (node (lf 2056347) (lf 100063074762798) (lf 2056347) (lf 2056347)) (node (lf 1876069) (lf 1130534361642156102) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 118208171532423) (lf 963853888912883736) (lf 118208171532423) (lf 118208171532423)) (node (lf 1035945575395639430) (lf 954863182198341686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590605) (lf 9445804900524521013262) (lf 139104127590605) (lf 139104127590605)) (lf 3309941)) (node (node (lf 1351843) (lf 112160655638556) (lf 1351843) (lf 1351843)) (node (lf 15101206729) (lf 139651399532616) (lf 15101206729) (lf 15101206729)) (node (lf 2105591) (lf 9445795923012080205892) (lf 2105591) (lf 2105591)) (lf 954852741804097566))) (node (node (node (lf 10134560903) (lf 954875276826345539) (lf 10134560903) (lf 10134560903)) (node (lf 31339772698647) (lf 12080021548) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305037) (lf 1130512368188047382) (lf 15101305037) (lf 15101305037)) (lf 3162383)) (node (node (lf 14161207443) (lf 7526983234382605828120) (lf 14161207443) (lf 14161207443)) (node (lf 138551150149788) (lf 15033172014) (lf 138551150149788) (lf 138551150149788)) (node (lf 16443547845) (lf 1130537662727225452) (lf 16443547845) (lf 16443547845)) (lf 3375433)) (node (node (lf 3825410057) (lf 123155503644696) (lf 3825410057) (lf 3825410057)) (node (lf 110514274869385) (lf 12214730806) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856946281) (lf 8560226080294565445652) (lf 62129856946281) (lf 62129856946281)) (lf 3359103)) (node (node (lf 12282290311) (lf 9371954881531346681884) (lf 12282290311) (lf 12282290311)) (node (lf 117112149942421) (lf 9372081008709192351820) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072827) (lf 9003074085033454960744) (lf 2072827) (lf 2072827)) (lf 4295327779)))) (node (node (node (node (lf 1106053) (lf 98960543318068) (lf 1106053) (lf 1106053)) (node (lf 33538124849165) (lf 6715425577628246376478) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761493) (lf 1135030259722092640) (lf 1761493) (lf 1761493)) (lf 115457138711704186097745982)) (node (node (lf 1646729) (lf 17046986878) (lf 1646729) (lf 1646729)) (node (lf 1405158271937331224) (lf 1144024264971190316) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 17114587295) (lf 1130533259983028262) (lf 17114587295) (lf 17114587295)) (lf 3309861)) (node (node (lf 99516339626117) (lf 819738698689396760) (lf 99516339626117) (lf 99516339626117)) (node (lf 565315) (lf 12080119860) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 6124994647185017716744) (lf 15503777959) (lf 15503777959)) (lf 3391835)) (node (node (lf 990878240020267148) (lf 9371657643955939688476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 59928820162573) (lf 14227767360) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 9076861016248450646038) (lf 2007157) (lf 2007157)) (lf 1134990677303123992))) (node (node (node (lf 1409359877) (lf 109962102112320) (lf 1409359877) (lf 1409359877)) (node (lf 7717969971) (lf 1134993975837982750) (lf 7717969971) (lf 7717969971)) (node (lf 761883) (lf 1130534357481406472) (lf 761883) (lf 761883)) (lf 70926889525345)) (node (node (lf 112710479093899) (lf 1135030259721961539) (lf 112710479093899) (lf 112710479093899)) (node (lf 417835) (lf 1135030259721961516) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 891820486613844036) (lf 1925349) (lf 1925349)) (lf 3391797)) (node (node (lf 84023517546404981246148614) (lf 819738699360550936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8412670172896167502018) (lf 12080513076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726059) (lf 8707908112678497615880) (lf 15906726059) (lf 15906726059)) (lf 3309929)) (node (node (lf 6509813785) (lf 100066027552796) (lf 6509813785) (lf 6509813785)) (node (lf 8707854109071898132620) (lf 1144037459110920256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13798700558169410289718) (lf 9445795916415010439224) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 1008913529384468508))) (node (node (node (lf 7231862348606289805445) (lf 138546787147840) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702859460773) (lf 954849989938020382) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956932425629850) (lf 891797948303196180) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3482023)) (node (node (lf 14026924173) (lf 85772107743256) (lf 14026924173) (lf 14026924173)) (node (lf 4362575917) (lf 524334) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 1130531063778312272) (lf 7047258149) (lf 7047258149)) (lf 3375425)) (node (node (lf 7896026205551489900690) (lf 1143997876692058136) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 40136939708425) (lf 109963377180726) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554371817676) (lf 8707601874500905631764) (lf 138554371817676) (lf 138554371817676)) (lf 3277175)) (node (node (lf 1351717) (lf 9298077833243826683932) (lf 1351717) (lf 1351717)) (node (lf 14295916691) (lf 13691125836) (lf 14295916691) (lf 14295916691)) (node (lf 17248985321) (lf 8781587036667273412678) (lf 17248985321) (lf 17248985321)) (lf 963857187447791646))) (node (node (node (lf 13355835527) (lf 112161125695564) (lf 13355835527) (lf 13355835527)) (node (lf 65424633159703) (lf 100059853537324) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353237) (lf 1130537656955863062) (lf 16980353237) (lf 16980353237)) (lf 3277077)) (node (node (lf 46731190542357) (lf 8264852997332330070040) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592287) (lf 1008922871206674478) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 1130538762238869612) (lf 7449944167) (lf 7449944167)) (lf 3440973)) (node (node (lf 10268876937) (lf 954846691403137048) (lf 10268876937) (lf 10268876937)) (node (lf 13490512009) (lf 9298122883533751631926) (lf 13490512009) (lf 13490512009)) (node (lf 70926084202577) (lf 8781713109969049321492) (lf 70926084202577) (lf 70926084202577)) (lf 3473791)) (node (node (lf 1368229) (lf 810734797835304990) (lf 1368229) (lf 1368229)) (node (lf 16443416725) (lf 123159664394326) (lf 16443416725) (lf 16443416725)) (node (lf 2072701) (lf 9076870070726705397868) (lf 2072701) (lf 2072701)) (lf 112155286855724)))) (node (node (node (node (lf 1597573) (lf 12080144436) (lf 1597573) (lf 1597573)) (node (lf 11068532857727317475340) (lf 810734801861902366) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1761481) (lf 1130480481410842632) (lf 1761481) (lf 1761481)) (lf 9445881521099734106334)) (node (node (lf 13624254603) (lf 1008922871206674499) (lf 13624254603) (lf 13624254603)) (node (lf 12416639157) (lf 1144026463994478636) (lf 12416639157) (lf 12416639157)) (node (lf 15101321425) (lf 1153059504457252902) (lf 15101321425) (lf 15101321425)) (lf 3260711)) (node (node (lf 7822122132367603810436) (lf 954846689523777560) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1614019) (lf 1135006070465888308) (lf 1614019) (lf 1614019)) (node (lf 1621357445551800420) (lf 8707691939896383438856) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3318163)) (node (node (lf 1302559) (lf 1008892084880769052) (lf 1302559) (lf 1302559)) (node (lf 100344827885064449117683724) (lf 16912449600) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13724904574675183108148) (lf 9445804912619148918820) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 734173611149213724))) (node (node (node (lf 4630618117) (lf 1335360) (lf 4630618117) (lf 4630618117)) (node (lf 8929043885775664726162) (lf 7822338308443889827870) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 680011) (lf 1130531059214909452) (lf 680011) (lf 680011)) (lf 17249067261)) (node (node (lf 112710479093893) (lf 139648916504688) (lf 112710479093893) (lf 112710479093893)) (node (lf 1548459) (lf 12080021550) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 1130533261996294212) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 87421443301511) (lf 7896026202248525037592) (lf 87421443301511) (lf 87421443301511)) (node (lf 8412670172895966150788) (lf 963869283820683316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129722712141) (lf 9076861008551869251592) (lf 62129722712141) (lf 62129722712141)) (lf 3195245)) (node (node (lf 6510092317) (lf 954848888547180572) (lf 6510092317) (lf 6510092317)) (node (lf 53331750395977) (lf 112163608428616) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783927) (lf 8707755023276515573828) (lf 17114783927) (lf 17114783927)) (lf 89620801388574))) (node (node (node (lf 2617319431) (lf 139651063988288) (lf 2617319431) (lf 2617319431)) (node (lf 9002857885867424759956) (lf 1008893185466564638) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389402717) (lf 1130534358286712852) (lf 8389402717) (lf 8389402717)) (lf 3211529)) (node (node (lf 1712269) (lf 702645112269930520) (lf 1712269) (lf 1712269)) (node (lf 4094074909) (lf 13422362670) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 1153059507275825232) (lf 7852564517) (lf 7852564517)) (lf 3522881)) (node (node (lf 13745439023113) (lf 9371846792941266337816) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729796874309) (lf 9298059833138968330294) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856929839) (lf 7674674278363839266836) (lf 62129856929839) (lf 62129856929839)) (lf 3219847)) (node (node (lf 12148056197) (lf 123155772080156) (lf 12148056197) (lf 12148056197)) (node (lf 64327135043605) (lf 8265096220299510841420) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007225) (lf 8781695128555888640080) (lf 2007225) (lf 2007225)) (lf 1008913529518686238))) (node (node (node (lf 1122313) (lf 1144026463994478659) (lf 1122313) (lf 1122313)) (node (lf 135801968320663) (lf 112155286831148) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353181) (lf 1130511269615927332) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 83418980840616371656237060) (lf 83565971079192) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8523341879) (lf 123152819290158) (lf 8523341879) (lf 8523341879)) (node (lf 7449927751) (lf 1130537662861443182) (lf 7449927751) (lf 7449927751)) (lf 3244369)) (node (node (lf 221203) (lf 1008889886931681304) (lf 221203) (lf 221203)) (node (lf 8560226109437932765320) (lf 1135007169977909302) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 70926084153425) (lf 9076897043945958047764) (lf 70926084153425) (lf 70926084153425)) (lf 107212584615960)) (node (node (lf 1515685) (lf 954849988058644510) (lf 1515685) (lf 1515685)) (node (lf 1761367) (lf 15033303136) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700) (lf 116553870237740)))) (node (node (node (node (lf 1597575) (lf 98966986162228) (lf 1597575) (lf 1597575)) (node (lf 34637770711055) (lf 9297978755151535980574) (lf 34637770711055) (lf 34637770711055)) (node (lf 1745097) (lf 1130493675550572552) (lf 1745097) (lf 1745097)) (lf 9408965512754617893054)) (node (node (lf 1155085) (lf 1008923970718318659) (lf 1155085) (lf 1155085)) (node (lf 1515701) (lf 917548) (lf 1515701) (lf 1515701)) (node (lf 17248821457) (lf 1130531062167699512) (lf 17248821457) (lf 17248821457)) (lf 3391789)) (node (node (lf 7822230220957885309060) (lf 1143997876691910680) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1613893) (lf 9371846808334429126708) (lf 1613893) (lf 1613893)) (node (lf 1621357445551784008) (lf 8707745983091911983112) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3514795)) (node (node (lf 999886538786652302) (lf 10469359644) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 114912724082885) (lf 116555749425216) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980549813) (lf 9445795906519405789222) (lf 16980549813) (lf 16980549813)) (lf 85766403784732))) (node (node (node (lf 10000343173) (lf 116561319460928) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864371) (lf 9298077834343338311710) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810635) (lf 1130517865209397262) (lf 1810635) (lf 1810635)) (lf 141304291885280)) (node (node (lf 9961448981879698046982) (lf 1144052856904466556) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564843) (lf 918834384642424878) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 1153059506470518852) (lf 1925315) (lf 1925315)) (lf 3227961)) (node (node (lf 118209782161559) (lf 900803493190172696) (lf 118209782161559) (lf 118209782161559)) (node (lf 1035945575462789314) (lf 1135006070466281524) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792233005) (lf 8781713105571002810380) (lf 68726792233005) (lf 68726792233005)) (lf 3408241)) (node (node (lf 303139) (lf 1144000075715313692) (lf 303139) (lf 303139)) (node (lf 1513262256791060552) (lf 117661166649416) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17249001717) (lf 8707800059272789360708) (lf 17249001717) (lf 17249001717)) (lf 918821190502998046))) (node (node (node (lf 4764852231) (lf 13691543628) (lf 4764852231) (lf 4764852231)) (node (lf 1499191) (lf 1144001175227334686) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 1153059503249293332) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 82814444134824463330082835) (lf 711652307095502872) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8389107741) (lf 1135019264605519918) (lf 8389107741) (lf 8389107741)) (node (lf 15638241445) (lf 1130538761970434152) (lf 15638241445) (lf 15638241445)) (lf 3162439)) (node (node (lf 31337759301641) (lf 9298077831044803428376) (lf 31337759301641) (lf 31337759301641)) (node (lf 12101532526851584983048) (lf 9371864823832450269238) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 139654017663206) (lf 8560172037099036901396) (lf 139654017663206) (lf 139654017663206)) (lf 3441021)) (node (node (lf 1368103) (lf 8265096193911231774748) (lf 1368103) (lf 1368103)) (node (lf 102762974726246480931749908) (lf 9371909871923351961676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153056760913526968) (lf 9445795929609149972560) (lf 1153056760913526968) (lf 1153056760913526968)) (lf 1134993975838007326))) (node (node (node (lf 1188989885655097350) (lf 15033720928) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 9076626847213796245654) (lf 123151745286188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338079) (lf 1130537657895387172) (lf 6510338079) (lf 6510338079)) (lf 3359007)) (node (node (lf 99516339626131) (lf 10200907800) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819292319) (lf 819754092523339828) (lf 12819292319) (lf 12819292319)) (node (lf 6912794663) (lf 1130538762775740532) (lf 6912794663) (lf 6912794663)) (lf 3473749)) (node (node (lf 1269907) (lf 711654505984540700) (lf 1269907) (lf 1269907)) (node (lf 15772262603) (lf 1144024264971190336) (lf 15772262603) (lf 15772262603)) (node (lf 7986913395) (lf 8707745990788493377558) (lf 7986913395) (lf 7986913395)) (lf 900809545872900120)) (node (node (lf 1908921) (lf 1134993975837818910) (lf 1908921) (lf 1908921)) (node (lf 12618104422856248672278) (lf 17046683760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445872513900345131196) (lf 138549404860460))))) (node (node (node (node (node (lf 155653) (lf 1597486) (lf 155653) (lf 155653)) (node (lf 7181033515) (lf 1008893184392413214) (lf 7181033515) (lf 7181033515)) (node (lf 16577650839) (lf 9372081013107238862932) (lf 16577650839) (lf 16577650839)) (lf 115457138711704186634747998)) (node (node (lf 1122437) (lf 1597552) (lf 1122437) (lf 1122437)) (node (lf 35737953558553) (lf 963880277192015916) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101321375) (lf 1130512369261789222) (lf 15101321375) (lf 15101321375)) (lf 3195173)) (node (node (lf 117108525703317) (lf 1134990677302935576) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362575929) (lf 9297978767246163886132) (lf 4362575929) (lf 4362575929)) (node (lf 16040911015) (lf 7305577260705321746440) (lf 16040911015) (lf 16040911015)) (lf 3424599)) (node (node (lf 121506572181645) (lf 8264852999531353325596) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535388921869) (lf 112157702848576) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443662515) (lf 8707908120375079010326) (lf 16443662515) (lf 16443662515)) (lf 13087473688))) (node (node (node (lf 7158066364012550996100) (lf 1135007169977540662) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 963857187447767070) (lf 1466419) (lf 1466419)) (node (lf 1008923978503880856) (lf 1130517864806744072) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023743073)) (node (node (lf 9887797121270128132100) (lf 123156241973344) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 516147) (lf 116555749425196) (lf 516147) (lf 516147)) (node (lf 942147) (lf 1130537659237564472) (lf 942147) (lf 942147)) (lf 3408175)) (node (node (lf 47832447049751) (lf 98966247473176) (lf 47832447049751) (lf 47832447049751)) (node (lf 97926681115941660810297348) (lf 9371864822732938641460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 109412288176133265261412394) (lf 8560226073697495678984) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3178857)) (node (node (lf 4362330141) (lf 98966515908636) (lf 4362330141) (lf 4362330141)) (node (lf 130305886822541) (lf 1144031961552699456) (lf 130305886822541) (lf 130305886822541)) (node (lf 65427854778423) (lf 8707908139066776682552) (lf 65427854778423) (lf 65427854778423)) (lf 10469531676))) (node (node (node (lf 11074183301) (lf 10939662400) (lf 11074183301) (lf 11074183301)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403)) (lf 3293443)) (node (node (lf 86871016292486) (lf 702645109048705048) (lf 86871016292486) (lf 86871016292486)) (node (lf 9224227824150015983770) (lf 1135007169977434158) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315726437) (lf 1130537660177088582) (lf 7315726437) (lf 7315726437)) (lf 3506491)) (node (node (lf 118209782210711) (lf 1008889885857677336) (lf 118209782210711) (lf 118209782210711)) (node (lf 1646665) (lf 1008906378532094006) (lf 1646665) (lf 1646665)) (node (lf 1135037413930598604) (lf 7231799298206673846292) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342709)) (node (node (lf 1368227) (lf 7822338307344378200092) (lf 1368227) (lf 1368227)) (node (lf 123159329734856) (lf 9372081006510169096264) (lf 123159329734856) (lf 123159329734856)) (node (lf 17249001657) (lf 9445804930211334963268) (lf 17249001657) (lf 17249001657)) (lf 954849988058832926))) (node (node (node (lf 13355786375) (lf 954875284275494988) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508519) (lf 1008905279020367916) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980386013) (lf 1130531059885998102) (lf 16980386013) (lf 16980386013)) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 86871619387416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 16912449582) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 1108015258624950299) (lf 16443547813) (lf 16443547813)) (lf 3408201)) (node (node (lf 84122774184073) (lf 10201464856) (lf 84122774184073) (lf 84122774184073)) (node (lf 14027399367) (lf 138550679928886) (lf 14027399367) (lf 14027399367)) (node (lf 62129856946257) (lf 8707800032884510294036) (lf 62129856946257) (lf 62129856946257)) (lf 3383707)) (node (node (lf 15503646887) (lf 1134992876326748188) (lf 15503646887) (lf 15503646887)) (node (lf 14832804037) (lf 123159530176596) (lf 14832804037) (lf 14832804037)) (node (lf 2089211) (lf 9076861061328427384936) (lf 2089211) (lf 2089211)) (lf 4496818220)))) (node (node (node (node (lf 1138821) (lf 900818892459933748) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 810734798640676894) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150809) (lf 1144037459111051360) (lf 14430150809) (lf 14430150809)) (lf 115457101795695841518534718)) (node (node (lf 1006739467) (lf 17046683715) (lf 1006739467) (lf 1006739467)) (node (lf 1405158271937314840) (lf 13690830892) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1144037465621446814) (lf 1130534359494672422) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3162407)) (node (node (lf 117108525670533) (lf 83567179055128) (lf 117108525670533) (lf 117108525670533)) (node (lf 581699) (lf 954862082686713908) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 7305586267904576503816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440987)) (node (node (lf 990895282651873428) (lf 85766202294300) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 59928551661581) (lf 14362001472) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329415253) (lf 9445795897723312766998) (lf 68727329415253) (lf 68727329415253)) (lf 1135014318682636312))) (node (node (node (lf 2483101701) (lf 109964249595968) (lf 2483101701) (lf 2483101701)) (node (lf 12282405043) (lf 1144001175226941470) (lf 12282405043) (lf 12282405043)) (node (lf 778323) (lf 1130537656016338952) (lf 778323) (lf 778323)) (lf 70926889525313)) (node (node (lf 10537246853) (lf 1144037461594194016) (lf 10537246853) (lf 10537246853)) (node (lf 94905178124558540946620442) (lf 1144037459110920236) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876163) (lf 1130512371275055172) (lf 1876163) (lf 1876163)) (lf 3424565)) (node (node (lf 84023517546408279848181766) (lf 7379517368183718068248) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7822338331541218279556) (lf 138550545711156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040943819) (lf 9445777875628221857800) (lf 16040943819) (lf 16040943819)) (lf 3342697)) (node (node (lf 6510092319) (lf 8264961085922410414108) (lf 6510092319) (lf 6510092319)) (node (lf 8707854107422429315212) (lf 138546787516480) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783987) (lf 9445804923614265196600) (lf 17114783987) (lf 17114783987)) (lf 86865915248670))) (node (node (node (lf 1105927) (lf 138551552344128) (lf 1105927) (lf 1105927)) (node (lf 134702322458773) (lf 9298113863140357341214) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 1130512368053829652) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 1171593) (lf 7822122132363240767512) (lf 1171593) (lf 1171593)) (node (lf 4362575901) (lf 123151745286190) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 1130533262801600592) (lf 7315693637) (lf 7315693637)) (lf 3408193)) (node (node (lf 7896026202252887867526) (lf 109961363914776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 57729796874311) (lf 7822320307239519846454) (lf 57729796874311) (lf 57729796874311)) (node (lf 1135037413930598604) (lf 9002758786880050085908) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342711)) (node (node (lf 29140078338053) (lf 9371864809538799108124) (lf 29140078338053) (lf 29140078338053)) (node (lf 14430134419) (lf 138552156323916) (lf 14430134419) (lf 14430134419)) (node (lf 2105589) (lf 9445777909713082318918) (lf 2105589) (lf 2105589)) (lf 963877533244899358))) (node (node (node (lf 11208417415) (lf 112157702848579) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 900819985864507436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832803997) (lf 1130538756467507222) (lf 14832803997) (lf 14832803997)) (lf 3162391)) (node (node (lf 46732801155093) (lf 711652311524687896) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523358271) (lf 1144030862041055278) (lf 8523358271) (lf 8523358271)) (node (lf 7986815079) (lf 1153051255569743899) (lf 7986815079) (lf 7986815079)) (lf 3457357)) (node (node (lf 828746454143238280) (lf 9371900836136794882072) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14027399365) (lf 1008906379606097974) (lf 14027399365) (lf 14027399365)) (node (lf 70926084186217) (lf 9003074038853966594068) (lf 70926084186217) (lf 70926084186217)) (lf 3506559)) (node (node (lf 1515687) (lf 86865713922078) (lf 1515687) (lf 1515687)) (node (lf 121510330671253) (lf 14362214486) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926889558125) (lf 9445804952201567518828) (lf 70926889558125) (lf 70926889558125)) (lf 1335340)))) (node (node (node (node (lf 1138823) (lf 954862087988478004) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059404) (lf 9371756724247253647390) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430052505) (lf 1130481580922486792) (lf 14430052505) (lf 14430052505)) (lf 9445881521099734106302)) (node (node (lf 11476787339) (lf 1135023662652096579) (lf 11476787339) (lf 11476787339)) (node (lf 12416639129) (lf 14227767340) (lf 12416639129) (lf 12416639129)) (node (lf 17248821471) (lf 1130511270958104632) (lf 17248821471) (lf 17248821471)) (lf 3309863)) (node (node (lf 7822230220957885309074) (lf 963853888912736280) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1630403) (lf 1144013269854847028) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040712) (lf 7305793433487435923464) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375457)) (node (node (lf 2080563215) (lf 85769423519772) (lf 2080563215) (lf 2080563215)) (node (lf 100344827939109294114947084) (lf 17046683712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980549875) (lf 8707691956389057855526) (lf 16980549875) (lf 16980549875)) (lf 878288799225069596))) (node (node (node (lf 2483200005) (lf 548928) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 7896125284738862252062) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 1130537656284774412) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304359002337)) (node (node (lf 1171471) (lf 139646433361987) (lf 1171471) (lf 1171471)) (node (lf 1548443) (lf 1008905279020367918) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 1130534361507938372) (lf 1892547) (lf 1892547)) (lf 3424567)) (node (node (lf 100615985504407) (lf 819738702581776408) (lf 100615985504407) (lf 100615985504407)) (node (lf 1630279) (lf 1008905280094470196) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 9445795890026731372552) (lf 68727060930637) (lf 68727060930637)) (lf 3244397)) (node (node (lf 6510092313) (lf 1008892084880932892) (lf 6510092313) (lf 6510092313)) (node (lf 62127843418185) (lf 918844282663174216) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577650871) (lf 9076689904751377694788) (lf 16577650871) (lf 16577650871)) (lf 86865915412510))) (node (node (node (lf 4764803079) (lf 13422362691) (lf 4764803079) (lf 4764803079)) (node (lf 9002839869819446395028) (lf 9298167906335885885470) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321693) (lf 1130537656821645332) (lf 6510321693) (lf 6510321693)) (lf 3227913)) (node (node (lf 1712265) (lf 9297861658262689251352) (lf 1712265) (lf 1712265)) (node (lf 8389107765) (lf 109958679560238) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 1130533264412213352) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 31337759301653) (lf 112160387203096) (lf 31337759301653) (lf 31337759301653)) (node (lf 44535120437257) (lf 9371846809433940754486) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897071) (lf 8707691946493453205524) (lf 62129856897071) (lf 62129856897071)) (lf 3375485)) (node (node (lf 15369412773) (lf 10469900316) (lf 15369412773) (lf 15369412773)) (node (lf 12544308438262509879364) (lf 9298113888429124780108) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105577) (lf 9445777915210640457808) (lf 2105577) (lf 2105577)) (lf 86868935335966))) (node (node (node (lf 1188963496369373188) (lf 14228414548) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7010591510958326464662) (lf 524332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 891802896575283236) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 86321931657363) (lf 819738698689380376) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243487) (lf 1135030259721961518) (lf 4228243487) (lf 4228243487)) (node (lf 7449927719) (lf 1130538762373087342) (lf 7449927719) (lf 7449927719)) (lf 3375445)) (node (node (lf 221195) (lf 1134990677303492632) (lf 221195) (lf 221195)) (node (lf 1663051) (lf 1144014369366868022) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 7305658333195195957270) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 107212584632344)) (node (node (lf 1351817) (lf 963857187447603230) (lf 1351817) (lf 1351817)) (node (lf 65426780905495) (lf 138553498501216) (lf 65426780905495) (lf 65426780905495)) (lf 114852675792889672121417788) (lf 117658683621420)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 9371765731446508404766) (lf 61026049777679) (lf 61026049777679)) (node (lf 1745049) (lf 1130494775062216712) (lf 1745049) (lf 1745049)) (lf 2105473)) (node (node (lf 42334217674763) (lf 117655261069379) (lf 42334217674763) (lf 42334217674763)) (node (lf 12416622745) (lf 16912449580) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564942032) (lf 1062950674377408539) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440941)) (node (node (lf 1237015) (lf 6715425574329711493144) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 112162266251316) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908967) (lf 9445615746041636225032) (lf 1908967) (lf 1908967)) (lf 3539297)) (node (node (lf 999903581552459926) (lf 1008892084880785436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 130305886871693) (lf 1135023662652096576) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664330421) (lf 7305793459875714990136) (lf 139104664330421) (lf 139104664330421)) (lf 107212853215260))) (node (node (node (lf 13221568645) (lf 117660831105088) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 116558836432926) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056413) (lf 1130531059349127182) (lf 2056413) (lf 2056413)) (lf 3162371)) (node (node (lf 1215988393071165446) (lf 5829873772398985314328) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 2056383) (lf 12214255662) (lf 2056383) (lf 2056383)) (node (lf 1925283) (lf 1130517868967493702) (lf 1925283) (lf 1925283)) (lf 3277113)) (node (node (lf 100615985488019) (lf 918817891968090136) (lf 100615985488019) (lf 100615985488019)) (node (lf 963880284776317062) (lf 1144013269855240244) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 110016824881924623630630988) (lf 9076861010750892507148) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3457393)) (node (node (lf 319523) (lf 109961632350236) (lf 319523) (lf 319523)) (node (lf 1513271052884082760) (lf 123158724870216) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16577896681) (lf 9445777908613570691140) (lf 16577896681) (lf 16577896681)) (lf 918841536971112478))) (node (node (node (lf 2617434119) (lf 13690830915) (lf 2617434119) (lf 2617434119)) (node (lf 31339772796967) (lf 376876) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369933) (lf 1130494776001740822) (lf 8389369933) (lf 8389369933)) (lf 3195149)) (node (node (lf 10134659219) (lf 6641539518842936737816) (lf 10134659219) (lf 10134659219)) (node (lf 12685058205) (lf 1144026463994478638) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 1153059508886437992) (lf 16443613413) (lf 16443613413)) (lf 3227975)) (node (node (lf 1677893641) (lf 9371864807339775852568) (lf 1677893641) (lf 1677893641)) (node (lf 114912455614661) (lf 116560447045686) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040935654) (lf 7674737328758622568468) (lf 16040935654) (lf 16040935654)) (lf 3473789)) (node (node (lf 10846928735012479320070) (lf 8265105201110486532124) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12544308438262509764628) (lf 1008918474234003532) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1024123) (lf 9076870055333542608976) (lf 1024123) (lf 1024123)) (lf 1135014319085289502))) (node (node (node (lf 1188989885655097348) (lf 15033172035) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 9076653869361651826838) (lf 7516717100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604055) (lf 1130538757407031332) (lf 8523604055) (lf 8523604055)) (lf 3211553)) (node (node (lf 117108525670547) (lf 954846689523761176) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325175) (lf 7379517383576880857140) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 1153059509691744372) (lf 16040927463) (lf 16040927463)) (lf 3490133)) (node (node (lf 1269899) (lf 6715326497336932417564) (lf 1269899) (lf 1269899)) (node (lf 13758980235) (lf 13690830912) (lf 13758980235) (lf 13758980235)) (node (lf 7852679219) (lf 8707754997987748134934) (lf 7852679219) (lf 7852679219)) (lf 900827138058944536)) (node (node (lf 1908873) (lf 1144001175226777630) (lf 1908873) (lf 1908873)) (node (lf 14430134471) (lf 139654889193596) (lf 14430134471) (lf 14430134471)) (lf 9445872513900345000124) (lf 139646432993324))))) (node (node (node (node (node (lf 548871) (lf 123151745310766) (lf 548871) (lf 548871)) (node (lf 128654337392778) (lf 86868935163934) (lf 128654337392778) (lf 128654337392778)) (node (lf 135804116066455) (lf 1008923971792142422) (lf 135804116066455) (lf 135804116066455)) (lf 115457138711704186634747966)) (node (node (lf 1253513) (lf 16912769148) (lf 1253513) (lf 1253513)) (node (lf 35737953542169) (lf 1008916274136809516) (lf 35737953542169) (lf 35737953542169)) (node (lf 17114587351) (lf 1130517866820010022) (lf 17114587351) (lf 17114587351)) (lf 3227941)) (node (node (lf 99516071190661) (lf 1143997876691894296) (lf 99516071190661) (lf 99516071190661)) (node (lf 8657575993) (lf 9371765743541136310324) (lf 8657575993) (lf 8657575993)) (node (lf 16577781959) (lf 7674512142180183867400) (lf 16577781959) (lf 16577781959)) (lf 3490135)) (node (node (lf 121508719730837) (lf 711654510547943452) (lf 121508719730837) (lf 121508719730837)) (node (lf 59928820162629) (lf 1135019264605519936) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880275) (lf 8781695096670051434518) (lf 16577880275) (lf 16577880275)) (lf 954870333587488792))) (node (node (node (lf 1089541) (lf 1135014320695902262) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 1008893184392560670) (lf 3691421747) (lf 3691421747)) (node (lf 778333) (lf 1130531058946473992) (lf 778333) (lf 778333)) (lf 70927023743041)) (node (node (lf 10537246859) (lf 123158389456992) (lf 10537246859) (lf 10537246859)) (node (lf 516139) (lf 1008923970718318636) (lf 516139) (lf 516139)) (node (lf 106994141370981130044981282) (lf 1130538758749208632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457327)) (node (node (lf 84022336846697872777953286) (lf 9297969744653746339864) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 112713432342661) (lf 117659824472116) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040960235) (lf 8707800026287440527368) (lf 16040960235) (lf 16040960235)) (lf 3211625)) (node (node (lf 6509813789) (lf 7379517370382741323804) (lf 6509813789) (lf 6509813789)) (node (lf 8117504253868195217548) (lf 123152819290176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13798732086116386390102) (lf 8781713129760258621496) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 13087506460))) (node (node (node (lf 13221666949) (lf 13087146048) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337364) (lf 139648580960286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056395) (lf 1130504671472320532) (lf 2056395) (lf 2056395)) (lf 3318163)) (node (node (lf 9597722761) (lf 7379400274593406222360) (lf 9597722761) (lf 9597722761)) (node (lf 1548349) (lf 1144014369366392878) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 1130538759688732742) (lf 7852597349) (lf 7852597349)) (lf 3522875)) (node (node (lf 6715326495144419672198) (lf 83570400428056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 44535120453701) (lf 100063074844726) (lf 44535120453701) (lf 44535120453701)) (node (lf 138554371817700) (lf 7305586274501646270484) (lf 138554371817700) (lf 138554371817700)) (lf 3162487)) (node (node (lf 1400995) (lf 8265060165114212745244) (lf 1400995) (lf 1400995)) (node (lf 5839167571) (lf 116561923440716) (lf 5839167571) (lf 5839167571)) (node (lf 2023657) (lf 8560226107782356140102) (lf 2023657) (lf 2023657)) (lf 954870333990141982))) (node (node (node (lf 10134610055) (lf 963882476215304259) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508503) (lf 98963563118636) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101304989) (lf 1130533258909286422) (lf 15101304989) (lf 15101304989)) (lf 3391763)) (node (node (lf 1220629) (lf 7822131139562495524888) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 17046683694) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 1108015261108060268) (lf 15369543845) (lf 15369543845)) (lf 3375437)) (node (node (lf 10268893333) (lf 138548666662936) (lf 10268893333) (lf 10268893333)) (node (lf 128107132035271) (lf 139650191573046) (lf 128107132035271) (lf 128107132035271)) (node (lf 70926084202601) (lf 8781587009179482718228) (lf 70926084202601) (lf 70926084202601)) (lf 3408255)) (node (node (lf 15503515783) (lf 1144000075715706908) (lf 15503515783) (lf 15503515783)) (node (lf 16443416773) (lf 138552693194836) (lf 16443416773) (lf 16443416773)) (node (lf 2056435) (lf 9445795942803289505896) (lf 2056435) (lf 2056435)) (lf 13086752812)))) (node (node (node (node (lf 1204357) (lf 918833290969448500) (lf 1204357) (lf 1204357)) (node (lf 11068316684945203691532) (lf 98966650126366) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1843415) (lf 9372081019704308629600) (lf 1843415) (lf 1843415)) (lf 141304358887647)) (node (node (lf 9597722763) (lf 17047249022) (lf 9597722763) (lf 9597722763)) (node (lf 12416639157) (lf 1008918473160097836) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 1130537658029604902) (lf 1843297) (lf 1843297)) (lf 3211559)) (node (node (lf 117110136348821) (lf 918817891967942680) (lf 117110136348821) (lf 117110136348821)) (node (lf 614467) (lf 1008905279020466228) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 8707538817509052563464) (lf 1908841) (lf 1908841)) (lf 3473755)) (node (node (lf 990895282651873420) (lf 918820090991181852) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 100344827939109294114947140) (lf 15033172032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727329415221) (lf 9445804904922567524374) (lf 68727329415221) (lf 68727329415221)) (lf 1143997876692082712))) (node (node (node (lf 4630585349) (lf 112155286855744) (lf 4630585349) (lf 4630585349)) (node (lf 12148170899) (lf 109961766567966) (lf 12148170899) (lf 12148170899)) (node (lf 778315) (lf 1130538755527983112) (lf 778315) (lf 778315)) (lf 70926889394241)) (node (node (lf 13758472325) (lf 1144037459110920259) (lf 13758472325) (lf 13758472325)) (node (lf 1564861) (lf 139646433361964) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 1130517868833275972) (lf 1876131) (lf 1876131)) (lf 3473717)) (node (node (lf 87421443301523) (lf 7527091320773662916632) (lf 87421443301523) (lf 87421443301523)) (node (lf 8412634141899923931268) (lf 139650057355316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943787) (lf 8781713103371979554824) (lf 16040943787) (lf 16040943787)) (lf 3359083)) (node (node (lf 4362313753) (lf 918820090991345692) (lf 4362313753) (lf 4362313753)) (node (lf 8707854109071898083468) (lf 139646433361984) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114783975) (lf 7674737355146901635140) (lf 17114783975) (lf 17114783975)) (lf 107212987269150))) (node (node (node (lf 1006706695) (lf 139648916504640) (lf 1006706695) (lf 1006706695)) (node (lf 6936804533563976614036) (lf 8265105202209998159902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321749) (lf 1130531059751780372) (lf 6510321749) (lf 6510321749)) (lf 3547567)) (node (node (lf 1712271) (lf 7895909108658213191704) (lf 1712271) (lf 1712271)) (node (lf 8389140541) (lf 7516717102) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 1130534362313244752) (lf 7315693605) (lf 7315693605)) (lf 3473729)) (node (node (lf 7896026205551489900678) (lf 7822320290746845429784) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 44535120453641) (lf 7896107283534492270646) (lf 44535120453641) (lf 44535120453641)) (node (lf 138554371768524) (lf 7231952420594004721684) (lf 138554371768524) (lf 138554371768524)) (lf 3449251)) (node (node (lf 10773348923200854310916) (lf 116558702215196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8929188018558074372242) (lf 139651667968076) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248985273) (lf 9076861042636729712710) (lf 17248985273) (lf 17248985273)) (lf 1008895937332641822))) (node (node (node (lf 13355901063) (lf 1135019267223158860) (lf 13355901063) (lf 13355901063)) (node (lf 100617327796375) (lf 12214255660) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353229) (lf 1153059503383511062) (lf 16980353229) (lf 16980353229)) (lf 3277079)) (node (node (lf 46732801187861) (lf 9297870665461944008728) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309039) (lf 1008923970718318638) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 1153051255569866860) (lf 7047274567) (lf 7047274567)) (lf 3490125)) (node (node (lf 237595) (lf 963853890657894424) (lf 237595) (lf 237595)) (node (lf 15638012101) (lf 9298167919530025418806) (lf 15638012101) (lf 15638012101)) (node (lf 62129722695761) (lf 9076861015148939018260) (lf 62129722695761) (lf 62129722695761)) (lf 3539327)) (node (node (lf 1368201) (lf 918821190502809630) (lf 1368201) (lf 1368201)) (node (lf 134704470204565) (lf 138552827412566) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672658419804) (lf 9076897092324469669996) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 548908)))) (node (node (node (node (lf 1204359) (lf 963869282075697204) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856010252) (lf 7527091324072197799966) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1761433) (lf 1130484879457419272) (lf 1761433) (lf 1761433)) (lf 9445881521099733975230)) (node (node (lf 13624270987) (lf 1135023667417153620) (lf 13624270987) (lf 13624270987)) (node (lf 1515703) (lf 14362001452) (lf 1515703) (lf 1515703)) (node (lf 15101305041) (lf 1130512370469748792) (lf 15101305041) (lf 15101305041)) (lf 3326247)) (node (node (lf 7822230218758660702340) (lf 1008889885857529880) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1663171) (lf 109963242962996) (lf 1663171) (lf 1663171)) (node (lf 1621353597059760200) (lf 7674728314962298044424) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408225)) (node (node (lf 86441664369572064459407374) (lf 1134992876326191132) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100344827939107644646129676) (lf 963886874261880896) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980549861) (lf 7305793449980110340134) (lf 16980549861) (lf 16980549861)) (lf 810737553593761820))) (node (node (node (lf 4630683653) (lf 1597504) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579237) (lf 8265060166213724373022) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827037) (lf 1153059502712422412) (lf 1827037) (lf 1827037)) (lf 17249067233)) (node (node (lf 25840603750411) (lf 139651063988336) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056381) (lf 100059853537326) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 1130537660042870852) (lf 1892515) (lf 1892515)) (lf 3178809)) (node (node (lf 118208171548823) (lf 9297978751853001097240) (lf 118208171548823) (lf 118208171548823)) (node (lf 12027736542807803314182) (lf 9298167918430513791028) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68727060930605) (lf 9445804897225986129928) (lf 68727060930605) (lf 68727060930605)) (lf 3285391)) (node (node (lf 1297089471254331416) (lf 85769423683612) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 62128917192781) (lf 9298077857433082495048) (lf 62128917192781) (lf 62128917192781)) (node (lf 140204310421687) (lf 9445624786226239815748) (lf 140204310421687) (lf 140204310421687)) (lf 107212987432990))) (node (node (node (lf 1543626759) (lf 13423370312) (lf 1543626759) (lf 1543626759)) (node (lf 9002857884217955877012) (lf 9371954882630858309662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241820749) (lf 1130538756333289492) (lf 6241820749) (lf 6241820749)) (lf 3260681)) (node (node (lf 114358739894408) (lf 9371648634557661675544) (lf 114358739894408) (lf 114358739894408)) (node (lf 4094009373) (lf 13690830894) (lf 4094009373) (lf 4094009373)) (node (lf 15906709733) (lf 1130534363923857512) (lf 15906709733) (lf 15906709733)) (lf 3195205)) (node (node (lf 1677910025) (lf 7822338305145354944536) (lf 1677910025) (lf 1677910025)) (node (lf 57729259970569) (lf 112162400469046) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574767) (lf 7305793440084505690132) (lf 69826572574767) (lf 69826572574767)) (lf 3391869)) (node (node (lf 15369281669) (lf 138548935098396) (lf 15369281669) (lf 15369281669)) (node (lf 12544200348022960848916) (lf 9371900864724097204300) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2105529) (lf 8781713142954398154832) (lf 2105529) (lf 2105529)) (lf 107212987826206))) (node (node (node (lf 1188989884648439812) (lf 14227767363) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9076653869361651925158) (lf 116553870213164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 1130512369127571492) (lf 6510338135) (lf 6510338135)) (lf 3473693)) (node (node (lf 99516071190675) (lf 83567179038744) (lf 99516071190675) (lf 99516071190675)) (node (lf 8523341871) (lf 1144037459110920238) (lf 8523341871) (lf 8523341871)) (node (lf 7986798663) (lf 1153052355081388059) (lf 7986798663) (lf 7986798663)) (lf 3391829)) (node (node (lf 1286299) (lf 1143997876692451352) (lf 1286299) (lf 1286299)) (node (lf 7181279307) (lf 9372080996614564446262) (lf 7181279307) (lf 7181279307)) (node (lf 13577380161132323242064) (lf 8707691947592964833302) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 83567380529176)) (node (node (lf 1908901) (lf 1008893184392396830) (lf 1908901) (lf 1908901)) (node (lf 12618104422856248672326) (lf 139653010145376) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 114852565098911132447113276) (lf 123151745310764)))) (node (node (node (node (lf 1335435) (lf 954863182198366262) (lf 1335435) (lf 1335435)) (node (lf 11142112669538808283150) (lf 918821190502973470) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1843401) (lf 1130504670667014152) (lf 1843401) (lf 1843401)) (lf 70927023841393)) (node (node (lf 42334217674757) (lf 1135024762163740739) (lf 42334217674757) (lf 42334217674757)) (node (lf 1515673) (lf 17046683692) (lf 1515673) (lf 1515673)) (node (lf 843877) (lf 1062950675384467512) (lf 843877) (lf 843877)) (lf 3457325)) (node (node (lf 30238650343447) (lf 810731500105793560) (lf 30238650343447) (lf 30238650343447)) (node (lf 55531042086981) (lf 7822338320538517733428) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908965) (lf 7674737322161552801800) (lf 1908965) (lf 1908965)) (lf 3162467)) (node (node (lf 999903581552459918) (lf 6715425576528734748700) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 121510062301381) (lf 1144030862041055296) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298262528114529304756) (lf 8707746009480191049784) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 900809546141335580))) (node (node (node (lf 10000375941) (lf 123156241842240) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 117658348077086) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827027) (lf 1153059502846640142) (lf 1827027) (lf 1827027)) (lf 3187075)) (node (node (lf 1215997189164187654) (lf 702645107706527768) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1466539) (lf 954863182198259758) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 1130531063107223622) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 118208171532435) (lf 10201071640) (lf 118208171532435) (lf 118208171532435)) (node (lf 1035937878814244998) (lf 918834384642506806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110016382146554406048989228) (lf 9445804899425009385484) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3482023)) (node (node (lf 352291) (lf 7822320292945868685340) (lf 352291) (lf 352291)) (node (lf 14027432137) (lf 13422690376) (lf 14027432137) (lf 14027432137)) (node (lf 2023669) (lf 8781713136357328388164) (lf 2023669) (lf 2023669)) (lf 10940039198))) (node (node (node (lf 4764917767) (lf 13691805772) (lf 4764917767) (lf 4764917767)) (node (lf 31339772796951) (lf 123151745138732) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241755165) (lf 1130504671606538262) (lf 6241755165) (lf 6241755165)) (lf 3244301)) (node (node (lf 14161191059) (lf 6715326495137909162008) (lf 14161191059) (lf 14161191059)) (node (lf 16980091061) (lf 14227767342) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 1071986461069115419) (lf 15906676933) (lf 15906676933)) (lf 3293511)) (node (node (lf 3825410069) (lf 116558433779736) (lf 3825410069) (lf 3825410069)) (node (lf 13490512069) (lf 117659958689846) (lf 13490512069) (lf 13490512069)) (node (lf 17047609578) (lf 8560181044298291658772) (lf 17047609578) (lf 17047609578)) (lf 3506557)) (node (node (lf 10847144907794593103878) (lf 1008892085954936860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16443416787) (lf 9298167931624653324364) (lf 16443416787) (lf 16443416787)) (node (lf 1040507) (lf 9445804936808404729936) (lf 1040507) (lf 1040507)) (lf 98966985670700))) (node (node (node (lf 10268778631) (lf 15033983072) (lf 10268778631) (lf 10268778631)) (node (lf 1515577) (lf 138546787123244) (lf 1515577) (lf 1515577)) (node (lf 6376054815) (lf 1153059504323035172) (lf 6376054815) (lf 6376054815)) (lf 3244321)) (node (node (lf 117110136283283) (lf 963853888912719896) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325151) (lf 7896026217641687826484) (lf 17114325151) (lf 17114325151)) (node (lf 15638257863) (lf 1153059509825962102) (lf 15638257863) (lf 15638257863)) (lf 3539285)) (node (node (lf 1286173) (lf 711654507326717980) (lf 1286173) (lf 1286173)) (node (lf 1053954476615417994) (lf 954875276826345536) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986896947) (lf 8781541974282720559126) (lf 7986896947) (lf 7986896947)) (lf 918841536568459288)) (node (node (lf 15637880969) (lf 810734797835321374) (lf 15637880969) (lf 15637880969)) (node (lf 14967038151) (lf 9298122900026426048596) (lf 14967038151) (lf 14967038151)) (lf 9445872513899808129212) (lf 112155286855726))))))
set_option maxRecDepth 524288 in
private def p21745 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38ca071c5830896038c1e742b587da0ad2192c30b06493bf60de81e09dc306f42788ee09db314ac76c4ed1837a3b6c10e8ed09d33058c000427380da07141398e989df7024c2254ef98e561966389865900ed3bde74380749deb0d1471e4eb380de3aca779c31500de101c1a04ead80ba3ab219fc31500ca0cfa390c05309f21c82778c31500e20cfa777c1610486398a399c7530e653bb626883d30b25398e1328e6300f9198e3a8866286df13641b747458d2e164c364874486df0fa41b746bf8eca1afc1564eeb8d1a1d4432880009dd312e42ae4ee784c63b4a390c07d0af616ac39086969dcb16d4094433186260cc2771c46d031512ae255855c8cdb1d443364ee184c6078203ec1bd00f93b7e0b180789d6713fc18a83691d653b76186826b09ee3b4c763cec70dbd3b6e2798e8e9db302541034ed78b5a1302390c6c90e991b663a98721094d191e32386d88e8f1d443a34e95837a014c03ec4f91d2901ee2938548800301ec000807c9dab0c2c01783249d07149c2ae436f86260dba36bce830dad0dbe023836e9da706f427d81e086df0dbc1984e89837a056c1318e8900f53b4636f8ec703bd3b3e17f8ecd89160672765c72b0a2d1cb639686969d5f098c1218e631d5d3b26005801b09c60f9c1984ec78e261a52762c4c50a2d3b0e73587249ceb0c541b18e749d8301c471b4e0589c60f9c1b8412b86263812002c0510256001403c4ebf82ae01e275ec26b1d5d1cb6364872d0a2513de27b83f506713aee75280551d731cac75bc07904fb1c4c32c427b8a0e01941a0412984f60ae413e405780ae06540944e6583763992757c1bd1d5d3ad60de826503c23a0428c46918d2219963a486649d67100c1a04eb180160522757c4f100ba078219dc31506753ab60de80d902aa098c0f0812b0d2619be39b866e84b301ac19f425584b20ac412a4eab88020cea534c2cf05920b2c534414f887a10dc17e86168297053c00b814a8c2b16cc30a454f81ba0442055c01d0156382a2a5c54f0956152a754c2b7055e18d430c4ea78eba1a7e39f869e9d4b13bc28b4ea38406088a1f1c4e703b10ad61f1844a833f0ad41578485033d07a617d81e89d3703740a44337861a0cda700c2230bbe380234dce9b0d350cde19b851a9d43145c74fc7250ea21b6c74741cf837600c410681ce9d3b037408b4e73855a39cc3aa4e9b8eb21d9a70bc1791c2e112a74cc50903d11b563b786c7855a1b5436346b584da1da43a786b4866f1c947358336831f05dc0c74e9780aa39fa74ac26503c13a4e00c84c09d2313ec747c30d066d3a36189832f001a0dfa3a0c6890e6e1d02745c1c50a0a1302744c1e11d0f1584328460f8c1e157a742c0770d0b1a14741c7530ca53a062b087248de339ac3784e7f861a0cdc03b86db0ea2194273ec359069a308a73dcca5047e315273cc3d51cef1d6c37cc74f0df137e62ee8df886e30c4c1b88e75807a0cc22c3c4c10bce161c2254e738eca1afa738c2e9061139be16785f09cdb114c2f7432386160c8a735c7510db539a60dd81ce8be317742f845ef8bba17ba2c1c5e70b05399e18584c906a60c8a2c1c5830895399611f84cb006a0742731c2890d1a1d4435b459d8b3a17f2730c0dd0225397e24582ff0c31381e17d8e0687330b6429d85f4833b05e40ce4393872610a41cc4e5d889e124272dc5e308d6166430045ff8bfe2eac5d3861f175117fe2ff8c0d0c46302a2ffc6270c5a303a2c0c46f0bfd046e2f185fd0bfe160426e84c0822b0454007811a8c87011c19646418012190c3204e598a5a0dfa1a1c06f0685395e6fa871486870c5420385070685395626581ce9c830c54720461585fa1852729c4eb0ace1462728c047022d092e271804904960762727ce450d7139363a887248c37179430d46bd8e6e1af2721c3151c85392e18981c3009200923a1ce490a2d19a63a986688c8f191c3a14e499c8a1c9a723c4e700920cba722c7530d09390e2018365067939062018365068105f6012809982fa026271fc315067938f618a833e9c6f0c5471b4e3b89c2152271cc5e503d21414284861a9c6f142c19f410d838a07a207ec10d01fa0092084c0f9021200920c6c46d031938d618a83429c670c5428583428cbf1d2432f466b8e6e19aa39ac7490e691ac623183a68c9f193c3584e318bc617fa717c7530dad1c063b287009c5b1d6434d47078e021d943aa47058e361c1a324c6490e09389e0bb8e269c571b64389868a9c4f11cc71346158bca1852714c6d70ea61c9a713c2e1031d389629385468ec71d8c2bb4e238d5a1d3c3ad47638ec61d9439c473d9c2214dc3ae85770c97192c39e4e1185ae3842710cdf50ea9387e059818e9c3b071c0e482c48ce71d643394e1b9c1e0c2270cc2cf05962a2270bc0e303391aae3ac86aa9c2b0c5c18c844a9bef0f1c1fd45799bee15e2709c5370429384623085370be9383e3ab86cc9c1b0b740818df29c17063c0c582dd022d382611182ab04d9381e0bc81350339381627183309c071a0c2b0c7510d19157e2af84b10ac11c7e3b783090da7193c369463f8c7e1c7c2534e018c161dac353c73f0d4d1a8e3b286a29bff03740124dfd82f2067a6fdc1d3040137e62bb85f51bef1cec3abc7590ead19ee3b2867a9beb1d943b1464d8c9a19e20c6c177020a06326f9c1770319) (ReplayFast.packedGroup 6 0x35021b3c34506e234cc7988dcf00d61d641b383f31bb20d546e0836f1d663c9c6b74f3186e234cc1a780cf1bb10d866f581f11b320dc46998ef71a7a00a479a83611bb23a1c6a083671b9e37ac27a8e7f86e239fc699436789fe0d9a743c4f500523a1a1b0cdeb03e2366427a81f71b220dc46998ef71a7a00a41b08f311e7a3ce279fc4d303a10d861a283711a663bdc69e80291e6a37ac03b86531c5e3b441b08dc09da31354768436186c2373c279c4f31e7b00a474b4f3b845a09e279ccdcf1a8213fc12c4f3783a2393e72782889e6b0dc469980530cd707c46cc40f18cd603c277bc1fb1b523ccc6f581f11b3213d41b88d3300a607dc6c88ef703be08740648d409def0dc4699802d1ded3cce1b881631a653cc627a80531d0f087403b8e8703bd0d9e1b382589e5b16246e745118a220c8a794c037047e0742792c05d04c63bf2791c4031db93a8603084f109920d247504f018df210d256ac0390692074472287271d491d0e1d18dd886e33c8c0fc8da915aa0dc46b781fd03ea37946c884f11cca132c3a14ad595aa03546ec4ad586e235bc0668d4103fa07e40fa8de51b52364427884cb1cca00d43438e450cbe1c9c0688d3d0a26060404683b501450dc60668d41007605ac7968dcf062a01941b580d501a207f40f781f903ea376469e8de51b3236a46c88059099600c456a83531b8204ac1f48def06e20cb412084af1e0207447928d8a95ab3cb46e7806506d607e46d481ef1b3207f46f280d51bb203346a08ad51bd6399c2018d8b02b23ca2796cf2d1e453cbe1b78dc09e5b03346a080d51bb2016c0b581fd03f207d40408de51b5236441a684cb1cc6362c06e868c9e5707c46f24f29823a07bc0fc8087011636640948da904c624b2793cead1b153c967018ee08cd719ac3444f2383de3662726c2631c993c8608182dd08e237ca1d7c34506be0d946e08dd90ad23ad21d4c3a908760eba763c505021900ce76380329e3f13bc74f412781b205540934f1d8836045a048c52b01213c6e34f82ac9e3303747284e29845a093a1f7c3ef06651bc629780918122071a288ce290a210eee72c86f107753c5e23285f88a8b137c2a24f158566063a789c05d1dc13c462818e348d8b13243624f0f8a361c94786ce6b1cb13c2e17f8f09891637f2783c4c90a2d3c1612d81e081ff03fc0724e55898e145a019c0331ca9134626883249dff0fa41984eef88821272773c19511bd398e1318e62887f08bc072417d833610fc0be451b8a36127c28c4ee3890a066a095c3ef02553b760328e3e82fb06640cd82b905761104072817c9db7122c0d04c7786fa026263acc7518ee112a768c38906453b1e7148eb49d7713c40ef4eb589921452733c50306812b562b4821d15a9398e72c8ec7099d39561c48e66840f147c2e385d1040e130271cc0a70049387e17d8681890a37f2330c6810cc1384e23382dd031d3846233818a8d23120c31b8463093902fe046821d017e1a440ef4945928a23ac0d288d09c17234c0d989468ecb142c1a0475989fe0d0205bc0b70c81038e70a80e28ea713c475a475186a23aea3a7c1771c151cf62ee873c8e9713c477f474989e63b4239fc0531cc51cde0e28e388e630b64709472f86263c12390c2650e411c8e0298eee8e37018476e44f7861a13da38cc0611dcd1c4e0dd8e54873317741cc459d8bc61672388c4711c3d17de2ee85f683a306ec0e8418382de060a0cbc171032d07760de81dc86730c3419c41df837a077a303c5df0c0d18362ef860c8c13177c30446058bbe1812387c5dd1c2117ce2ee85f28beb17742fa460b8bbe182a360c71b0d811bf638d87188ddf1c6c37e46c98e361bba32dc6c90cb5191638986448dbf1c4c36f470b8e7e1c2a376c73f0dd91ab63a786ac8ccf1d64333463d8eb218f206dc75901b51ba63ac86e88a4b1d9429246c38eca1b0a359c7650d651c3639b874a8d031cdc34046f38e921bca33fc7490cfd19763a9865c80131d4400445258e5e1492385c7310a49129e39184a6886b1c3421a47098e1e10d2361c70908691b0638884348ccf1c2c21a42ad8d860ab231ec6c10559036e33380da801318f400446458c8a0022769c1771dc53aa6281833a9d23016c76d44cf80c23b4a12cc31504b107a60e281e887c7070c1f141cf899e073a72cc0611d21390e2418ea89c830c5c72c45818bc61602321c3130c85092e0e1824a8b1301bc721417b80de3902072c17b01c9081e2f38588838f071c10346138bca184a30bc5e50c2d18662f2861886ff0c5c1bf418982ee06220c5c177031506460bb819083b3070c0ec432d86260cb2199c313066517f62f185fc8bf7178c2fd45f98bc617e21a0c315068108ce0e48232879f0c641e7419b82f2066a0d0c179034106660bc81988c03178c300432f86260cba195c31306553bce2838ef29db3071c76c4e5f8bca397a723c3131c8d3c161d1832e9d0304bc0124e4d8992078627881bd1d02078219ec31507e60cf236dc5031c791b162768e811d7909ee1b58315080209ea346c4ef0d1a393475246798cf20ab438d86c48d2f1b2434b468d837a0c3434686db03c20ce412d8f0387e60532780c0dd1cc20094058847106fa0eaa77fc07d1d033a0428b4eab899213bc75040ab88e202aa719c5071d551bde3ac86f68b07071410043ed80de)) (q (ReplayFast.packedGroup 6 0xd5c6f284fd0696373c1a2833b07e63acc6c5839b1b32350402780b70ca219b40ab8195025a098c2ec8da8816f000c6e083711a660d2c6e783571bca3acc6c5802f1a82013c1fe400380ae0e6c6cc83711a6635040278ce519d202dc69e836f07d237940018d91005a077403b834506b21d0c32141dd899600b4278804f0ca6194472285610e26074475d8efd044e0b4410c821b017b1afc34c821480070e6c6cc8057008e0dbc6f284f107d202dc69e83711a66350402784e707fe13ac19883810746373c1a28dd91cb21b743708e970776199432d8003017a06ac00040b780ae011c05b80bf07d20cc4093c4a9095502de1b88d33016e37946a0834507da09f4395812682f712cc7744127873636642788057008e145c26184cb098e3644079cf271bdd02de1b78057873636641b88d331a82013c6b7802b00ae36a40b08075016e362c09383711a66015c6d48d6f00563504027816100ea03cc6f286531c8a07dc6c883611bde0ef42e583071be103ce02b8da906e234cc6a0804f1ade00ac0b080750cae1af43298e451cca36440ee8dc10092139c079828d046a0762079c3711a6635046b780571b520e6c6cc804f0056058403a86510ac23bf43298e451cca36440ee8dc101e637641ac84e7009209740ef821b043209f439580bf0aa233946758ce719d2146c28b8573098e37c46f781d9049609240bd809b0de20b141828611055a1afc31e869f0eaa1d9c10785f10c0e166c558417b9a8235bc02b8da9073636641b88d33009e00ac0b080750ca2158477e86531c8a39946c881dd1b82035c079c4e700920dc4699802b009e058403a86570d7a194c334865d01a634f40c0808d01460e040bd8333050203ca0eec3711a66015c6d48d6f00563504027816100ea09f43958728824f13ec06cc4f11b9e3acc6f240b78ca219b42b08653037a3c9413180d90946077405b81268e530d5c783417b809205ec1f143bd8cae1af41b88d3302c208fc14640f387a203ca0bdc2350519015e6b785d91bca0e6c6cc84f106e234cc0158d41009e015c03b827d0e56145c26581f31b21054e27383bc80af0dc4699802b009e02fc1a2835906a237646e7850302f60cec6c583f301b2054c03a86510cda015a379ce591b9d16162c282328a331c0c1fb450580860cb2275c35f1dfd0ffe273804906650ebe29781c687373cac05f85051a820dc4699839b075e0d141a88ef11b9d0ebe1b88d33009e07ac6c8802d00ed0e7e017807887370e6c0f58d90873702fc28284cb01e2373c03883659c6a104c71e40f184fa1cac1b88d3306a23a9205fc3af06ca362c1cd80f11a7a37ac05f8de509d60dc4699872b04fa0fb46a0806707fe0dc469980f11a7a0e6c1cf43af9bd60e6c05f8de5075e364426584eb0a2d0fb6014804f00ed0ebe1cd8deb017e379427583ed04fa1cac1d78f071b810ebe6f580bf1bca0ebc2b48dd907da09f4395839b09d6139c024836d06620f9c72a8dee875f0fb413e872b073603c469e8deb017e379427583711a663ad428a8dc10986131c0248def1e7a0f9c6e783af06610fb61b28d8b073603c469e8deb017e379427583711a660fb402683ff80a601546cc8dcf07fe37642b480331b82100c1af876487ff142c0bd43ed87360dc469980f11a7a0f96014807686cb0e6c1b88d3301e234f401480511d7e0e6c6f580bf1bca13ac13e872b06ca37642b48518877b012419843658ca239ac2b083711a6601441cd80f11a7a37ac0678d411d223a1c6e78d9907da0d9471b439f80523be21cdc0bf1bca0ffc6c5839b1b22132c1f2439b86e234cc1ff8d8b00a203c469e8345017e37941ac8dd906a2373c1ab8dc1005233ac67384e71c8e01241cd839f06620ef41f48d6f02a601d471f86510ac20fb21ffc0bf1bca0dc469983591bb20d4479643e581e234f41b88d33005201441f283fd82ae01d21f2c3711a6602fc6f283571b820d446e783591bb20d140788d3d005233ac67386530ca239142b081d107da0ff41f283bd073638f425484b11d190f961cf83e50656190c2718d6f048a37ba1f6c0bf1bca37ac038806b07d90ff61b88d33017e37941a88dcf068a38fa1f6cd990e5235021dec3ff07fa112a078c0bf1bca0dc469983bd068a0d641a883571bb2373c6e0804307461bcc723832d098612a42718d9107a20fa40bd8def005a35bc6c5824502a6036407881d0877b02fc6f2872f1b22132c6f584eb07da0ef413e8eca87db3a3c6e783711a6601440298d8b1b32100c1f643bd877a0dc403b8d328e5f0ef41b88d33019235040278077019235041b88d33009e02fc6f28deb0ca215840f58d990e53087475d43bd9d1e373c1b88d33005e37040168d9109ce1bcc1de8dd88de70d7439743bd817e379401383711a6600b46c8802f1b8200ac6b78f331bde131c7478dcf1bd613ac2b485150e521bcc1de838106be391a799c4e71e4f09340ec4e8f9bd602fc6f284eb06e234cc02a8e8f1d2e1b74013802d005e00ac3798d911b8235bc79384e71bb215a43ac83bd098e0e041f78dee9e63054c03c4f2786e234cc016802f1b223704273836d0e5d3bde0f98f331b511d662758569066d04ae023812a8e5f010c3974709872a1bb43844367805e00ac6e0836f1add0d861208f3e817f37ac79a8ef71a7a07ec0f88da91b3213d41b08367017e) (q (ReplayFast.packedGroup 6 0x3b2e26285149d8f118416d85f49d7f1efc41981ad10f53aee34f86ce89e70d3c2794eb3853204ec2dac5b504f117de07685f69d37058411f89209d1f0db47474e9794f626340d389ec9c4701147114e918ca601d2747c3e706553a3602a83389d17149c7454e8989da145a197c4df06da0e8419747cf8f9e069441f4e8789621532742c5630a251a1634280749cff0234052407786461b5c03b459d88d60b7c2ce4e4f8bd214b42254e3d9c4e00fc6a04e37827e050c0124e23849a35d26ffc2fb091205140ce4df185f604d40cc4dc7891204dc0cd4db9891204dc0ce42a385f605040cc421789c604ac19880b30321084e10b82a3042534966dc8d250696371a3b8c1ad0ee137be23686390b3237aa6ecc2dd01360612517ca2f16f206a46ec894c9b2317743168d908bef11642c885f71cee37926f5c2e10bf937961e383d89bb328bc2108dd891bf11cc46f4d4188e635026eccb79035a2ef26e7c2cb156135d627281d8886711cc6ba438388660e0c1eb4dc18b62121c30b4da9820a3b4a685c2dd1a150e6622884fd0731366604d80d69b2319942fa4d8b816a035a3b4c4671c1918263b486089aeb040c6a04d6f8162389a6a0c2e11be534f6058818a9a67080c29c80a104291b86370875a9a23155c17cc2f90902182a686c2370d7d342e081818889a30edc2684ceb88ba17d205ec203017933a635f86990421339e1e28dda872b0e5421784908c9b1a84326818299cb1a7c558c2030429279629d845d0bed237e1708e308ec711741cc474385c2063234ec6ad0d391cbe2c883fc8e270c2415282468de7039c1eb46f18c720eea03dc4dd00f51b8637c83d88dbb0bb430446db8782082a344c2d50b2217ca1fdc24b07f519b62ab860a8cd711041d5466989be0cc2332c6c10ebd196e32786fe8cb30c2470785f48c2309241c743fd85aa0ff42f945ef879603922bcc5790bdd183e2ab84d089fb1d7c37e849089a31d8c30544b39d4e0842255c50706750ff6711824687db043c6f943bd8a7627921ddc59b0bf90e6e360876c86e31be41ea428d81420a321b4c5990bf90d9e2d18608851b0c741b2828d07250d96168845701420c160778182851b1bb433b424b8e0a1db2124c6c90ebd082e1bf844a830b119c0c7411980de38fa079c0f30232018402f8d0a823303cc688805d1a1903ce028805300aa35d2078c1651d3502fe1b082411c9d009e01f811902ee06142254003817e000c01380f3025a373c07884fb0cd503c6124820b017e000c079812d1b9e03c473f4249849235bc05f800301e604b46e7802706e234cc1a58f2e84930924105802706e234cc2ea85d90ba237c46d48def047e05841b086890d7a0c1c1464249804e07dc6c8421b81ba059c0a6420b804e0dc41b38d3283bf019c6ff41dd89f6077a079c521004d03c679a802786e234cc0788d91004e014c0ee402781e236440138dcf1bca02fc281800300d63bd41b88d3301e635bc01582490ca2158471a81f303d636a46cc8ee1043503ce0138dcf017e140c001806b1dea0dc4699824b1a7a00a4079827d049103ce6f280f31b8213240138dcf017e140c001806b1dea03c46c8872b0a2e13c40eec1eb1b3103ce1b88d33004e373c1258d3d005203cc0788d91008a379405f8503000601ac77a812d19d6339c1ae8dd900ee194413e85610e56146c2b98df103e607ac2ae860f1b5236642968ee1056a362c1ff8e6108e20eaa079c0271b9e02fc281800300d638d420a812c804f37941b88d3309de0d441058027005e00ac6e08d6f01e637941b88d3306a21cac13e81dd000103ce0788d9109ce379472a80f2855b01a4763420b9bca13bc1b88d3306a239fa0eec0f11dee3642078c3711a6637941058dcf06a20154016824b1a7a03c46cc8e8503b903c61b88d3306a207b46d48e99099603c2125c0c900050926001806b017e140c71a821b06e234cc02880768437100c6c5420b800602fc035850306c907766f283711a6600b438982090416132c0e880bf000602d42a88ce519d2014c0ee86590d29077627880531d763bf411382ef028f088c35382ac825b01ac36d40d987a6134205bc02f0ea1015e2788516800702dc1b88d331a82013c0018dc1005e01dc13e872b01b2015c7838de480af176402b40d980ae0e6c6cc84f10bb2379202bc0b706e234cc6a0804f0006370401780770ca215841cd8d9900ae096c0948efd099e036202bc1dd025a086c0a38dfd028e015c06e80b706e234cc6a0804f0006370401780770ca239ac1cd8d990912053403786f28437015c0b3812d9b5202dc1b88d331a82013c0018dc1005e01dc328866d0ac20e6c6cc8d8b0e32098c7448ee11b9e13a46f2812d1b520e6c6cc8d8b04c60dc4699815b03ba35040cc8ee683bb36a41b88d331a820e6c6cc80bf03ba058c10d82491b16098c0ca88df05fe157a124c0b706e234cc6a0804f0006370401780770ca239ac1cd8d990de6077410d805701ba01bc201814c843702fc17e855e83bb36a405b83711a66350402780031b8200bc03b86510cda15841cd8d9903ba362c38c82631d123b846e784e91bca04b60a88195025a0da410cc3f3067507760b38056828f015c06e80b706e234cc6a0804f0006370401780770ca239ac1cd8d99028e052c03783f31b9e13ec19c40b7817e0dc469980031b82) (ReplayFast.packedGroup 6 0xe947a54fd78d9a0c227eac2df0c0129fe15c82af04a10f2e239860085b70b6c53f40ff879603fa797c1791e5d3f4e228844f16fd225e229844f112d3c9e793832c973b114c2278b9c9eb3074c0238254938b1154228844f13892196228844f10c93c9e16e810b008606222c1c1c30b0508be28482731e4d012e0e9804a815f02bc01240ff845e03fa743c4a91d0d1ece7a282ff1de606723ccc7b3034e1e623c9c1ad03661e4a776c03f1eb127d623b89f49dc33bb477089ae9ddb06b40d989809c8f3bb47238eed11c206c44bf4eed836a3bb2723c1ab1c8d0cae26f832a9e97137c7a54997859a0b2c16789969fa30ecc1cc4fcf88a611445c34f5385ba05dc70e8f5305893b5e0588ed69f9b114c228844f17a93d2623b83f6802b00547a4419788fe04940cb445b85fe116a34dcab10d3619b27d2c46b1f493f2e17484810c4e177c16482030cda1d9c3b78e2d1f621b4c7ce8237061101ee6f5807b11bd3f263368e2119d53f1e71085f49f8b089c7d8468b805e1a2a7e1c4e103b13f062a58dda82370bfc0bb85e505c2387408d454185fe3de46e0814c88b705e42f28e1d0a810c16169845b06093efe0b7817113093e7e2118a2e816711c408080b28e3f1c7c1b34677859e0a0406c820f9c1e39c20c1c16f0cee083c0c1460d85e61832104c2d10412090411b8f9e9f7b026c71342478592091a27ac4f109ea15d27ddcfad165102ce059818a9f732ad41408ac09f6f0b3c2fa4fb5880a16e22c3c5070b0d3ece0768de49f63080c168863c9f4f350471e81169eaf1d5c2f8823d9c5a18f411e8210981738942938fa697bb2f745ef8aab0a72302a5eecbdd0a6a3d5a5eecbdd15513ebe2d9861a9f5b0a045b04fab896e12f42ac43fd8b22116407683fc8c1b11f43064fa39bfe2e821b4c46b06d10aae15582251f453ea65fb8ae30aae2fca7d3c4a90ab52dc609186b4846308c413c459785ce0bb45b8454388de150c2cb85f889ff13fc2604fa58b3217e278dc5510c66397a11cc6331ef1083e11f82391e36083a33bc2d10ced3e8604a82c48cef19c433b86bf0d3e3e827d1c27703b608827d0c2ab046e083a35ac2f30b461ad41b34f9f8d8e1d842f8472f88c203bc39743bb85be0eea7cec2cb04213a4e74982569db7050476d4f9b899607427ccc2cb04293e5e005811284930e4c124876297bb14ec5ee4f959d4e17c27c9c4e10a8d18362d1860c9ea312c42a343af828204f40124095812a0eba08dc47302ee237c08d85271cbd16062cd86331bd5150623785810a82046a388c3ed05ba05dc2388f210e2202ac7a88eb69f2311f45f54f8f80de0532797c22d1e5d3e360738d40838f071c1624f8b9f1617d27b3c2f70d463d9a111c2f70aae088a7c5c4270c153e2628782008237178c7968e5f0916140408d4d1f8692347a7c3c19d00ce37f27c2cdf506cd3e0e3b383669f0314841004f7f879e393a7bec06302993dee1a285169ef316cc796474188fa19b21c5c45d071617d22c9c7410b2501a624582ff00d13dde11780dd049d38262458e5f1e5a06746fe85510b42047405a8e089eeb076c0944f73859a0b2c4c94f718a62085208dce1502353dbe05a821e9edb0c741c94f6b83923d4a335c4370cd53da636483929ecf09a41104e8182663a027b2c537040608427b1c12f0bdd3d863ab85f49ebf08940e5824e9ebb122c7034f0981f6042c012473785d20bac50240698e6e01a47844f5b857e0acc1284f5981ee0092453c19d1c2e0532323c647006d229645288a709813d5e29b8a8e9eab117423089c69ea708bc0124f5181f600920e3c37b06fa071a7a7c2eb05ce28627a6c2e905ce2b027a5c04306653d2600e814c9e8f3cb47788e5e9e8b122c17f861a9e8718b45f94f4188da3d02797c2fb05893b4634f8dce87db0b741f64ceb8a6a33aa765c6c90d413ade16e8df28c1f0bdc3074eaf8c4e3cba3acc34d0eb13aae2788eca870710a41c14ad589aa2b52744c3491d5502ae00680aa842f138c10b466d85ee19b2719c4771bed1c2e2638e888d13134c75b45f785aa17da2f0c0311da114962f0852482e7178438540db82e6036a0aac1551d5d0d9e179836683bb01840ee40d988b21a2201bc03701b103c603180f093cb0b644f243ed88da0fb2275c04709d513de18a8e3280bf017c27b471182ee1c42794c4e11e510fbe27183ee9bd711cc6f5476580e21d921f1c04907c53d066f9818f011e03f21b3c47d06cd3cfe24182fd0c2d085e1958471042d3ce60588da89e6b16cc13c42699bea182c303843104d21afa799c2dd03193cbe176860e9e5b122c17f86169e5737f451742b5808e0ad43344ed788e2063a2d7c5af1dad3b6e17f8eda9e5301040ec4e8b89ba3a2a793c1e903393bfe01684cb0ea10fbe02383ee9def018c06e816502993bd628185589d6f09140e8475980c21d62749c1f304a539a613181e09c5706945c1432389aa00e4191474980c21d22421c01b1d250c8e1918e2b1cd11a2e42181611d6e1a2a776c1b3035a22f2723c1a71189210e26a8f288fa70d741d08e468f57174c2eb85fc8c8f191c776479d8f3a06940d687aa8f3b1e740d388428f2b1edc3ca81b30fa53bc6280855c9d1f138c74743ff9c8e106c1ff403386a600ca774cee91442068c49f4ee9835e06944724ee780160312770c1a7143d)))) (q (q (ReplayFast.packedGroup 6 0x179c0e1831500be326c26d84fe80bf32040e1800503ea307c029805f194e13e418a835702aa140c65181bd1d6a158c2ac8ca0837b0d5c01780531df1055626484f903ea307c18581bd0bd2179c2f281c3098213842728ca1194a1ca42bd87270db2148c2ad8ca280bf0c542f484470bce0b0c221843d0bca3bcc20385070b0e0d142dc84c30a3e096c0f08c9a800b07d42f382bd0bca0b0413a81f7000a307c6408c9b18be13c402f8ca702aa086464a8f07051602dc64b428b89e2014c392872b0ac239ac13e84cf0672048c1cf421983ea307c0fb8c9b02aa014c2f484470586110c21e81c30626139c2c38c971e3e3fc42808ca30886070c189843d0bd2111c16184e70b0e325c02481f5183e07dc64d8155043216fc652421989e2131c3ac85151932158c1978ca082ab0d5c1a88c95192e141c7f8405f83ea001460f8c8100a6317c0fb8c9b056e0b0475e86950ac209f4392805f068a0d5c1a88c95192e391c1f18fdd02a5017e3858ca51c46311c0158f30800b07dc0fa80050516017c6448c6500a613e474a815b0d2a09f40aa8cb1005e01e41a28fed0e7e08d419e8d7503b2336425482190e410cf60058045189e0cf4756415583ee32240ad83e3046a1cfa02fc00505160b0415e827500be15642d58c5d1916099c0ad84c50ac6055449a834506ae320c20e81528b571564276828b00a63a5434a856104fa1c945618c6702b61cfc11a83e3073e32ca2c7cc87190632143e98c8a80bf001414582c1057a09d402f415582aa014c3a5415598ba099c0ad8b51084624d202fc4ed0ab205546458c5d191a13142d585170e4a39ac02f858e8b570d442c7c567190905562ac84ed00a601f42b0872502aa31a46338ec506a2159c63145598bd2178c7c9415580a601f434a827d02b600040ad873f046a014c03e869504fa0e7c1a283510ab2159c65a81531c8e0f9c629815519e5159e2f485e51de915662d08443088a1024656815307a20fa41f3858e851707dc0fa8c27183a3064278828b0ab21004615850318461c6c1fa8ab88ab33af42b0872500ba13c40fa87530a260d1426484c7184230b41f38152880317a42f185631f2630a2145cebd0ac21c9427881f50bd2179c2f281c31fe230842648feb0a26308c18a84c109c230a42b18559185500160fb82c1057a09d40fa85e70bca001414580b7185d0a2e2f385e50516324405bc507016d0a2e029828b0a0e336c6368f1302b61a5413e839f197200041a2815307d20f9c2d5439f86ae0e7a145c053062a17a42f385e503863fc426084c30516100405b8e6918d910062f385e508010a2e2f385e50516100605b8cda8517179c2f28357197202de20085b8800b07dc16082bd04ea07d42f385e505163fc40028aff0e8a3fb42dc8fef07e602dc079c35106ae32b205bc1f51572308a002c0f30ace00146138c1d1c9a3082002c567000a02da2b3c5e70bca31946368c6318c23fbc2dc83f306723b0c7f5400584c6056c00287191e2632fa002c5e70bca1a4c34a866f04fa001403c83f3005e16e465c40b7991231746428c8302b6132405b428b83ea07dc274828b1912307462e8c8519220d442b3827d0e5639542df8c8e8acf056c1a88000851707d40fb828b0a02336c6178c6d198e0d44789815b1dd50a2e27481f501e607dc16082bd04ea143414582631832319463183511e3e159a55cc34503ea309c60c83491d5a308460b83e902a50a2e2748efd0ac21c9434986bd03ee0a2c55c4ac3898a3a1255cc4e903ea32fc6318c231986056c14482351572394c72a8cc90b76331255ccc2306ae0f8c656428b89d23bf42b087250d261af40fb81f50516159e60c8c6518d20d447298e5518de16ec635428b85160d14731428b88860af455c828b1856335c1a88fe6851717942f18ac316ee2dd45aa85c31882159c3168c2702b60a2a561c5e30aae2dcc5a885c31882188c5a34ab98bca178c55c8ac3158a2b1c30f85c3188333741a88c3096d732ec1a58c3095ff30bc663834b197109ae132826b18bd1d1660e8c850696320a386c26318d916ae62b815519f5163e7f7858f18ba32146228c8f04ce0fd41218afe8b1f09942c78c6b1882318c26382430af61d14267458f9e261a4c386858f07ea33140aa8c4c8b1f09942f18ead16d62bfc2d5858f18a9391e27384ea928b391c4a28ff99ff206a40d189b49ff3289c0d789849fef3fdc1a6835319593fde65e8349195d3fd628384070b713fce0d789c09f6b100c08c4f2384b63ed21b5c36b1e453fc62f485e703860c4c27384c09fdf13bc2788c849fdb32fc658834b184d1b7631486dc9fd713241a48ea49fd3090c3234fe7833a28ba378c2df08ca1bc2266c02f099a0c927f2c0b10751380e70187189fab187c5ca4f9788d20eb259ec62916793e4600b8f969ec718e46f54b71844e2dc2370c59b1fa91b562ef82030daa19b2178c0d90b221b82055c17701550b6e16682da832f0bc40cb4f5588f23e4207cc0f91ec51a362298f548d1300d434442f380c21a32134c2f304d136461678d90840f14741034ab785e62ada7f1c831109a3f443f34fdb88063f6a7f0c2ed05d20b9c563479983561eda16dc2d705b51e4e3c987989ec30b3c7b04fdf8846105c1a04a5188f211ec23b8a509fbb0f9c129430186020b127edc06f06813f6628584c09e97) (q (ReplayFast.packedGroup 6 0x12ec2568317062611c405885470759101e29883ac8807152446f419185c20642200c2ff1b710ffe2388d3c87cf33ac29a875d0dda0e4a1e9c22d05fa3cd21d2c5c704010e7e16a8e1b01b10e3620f8a2e86db11e436e43639cae1242145c17708ce0a2a1afc7a7106e06bc3c2435d90620c7441d43439dd21e9a19ec33d108e18a445b433d8c62189442943399ec21c5a19bc4670f4d0cbe1ab8d1e864b11843088ec6860f1bb41c742c38932125470a428b8bca120c70a424d895212c42a442199e960fbc0c841f385b214dc22985f483d70edc5d941e187660ee45e541d98f3a1e520ebc039064907561b18edc80c301843a541bd805e058c3a840f39786155c5df40b7816e0d3c1a58cae816f30941a38c2080bf03cc61183491841016673e8c2506a232f202bccbf19620d1c66540498a46158c29f40458bce179405b40378bd2179c18a8fd8800b07ac002403386a213bc02a8e9e80570d5c657400583e60af4160800500be00ac01981f7191200dc13b8045197e00dc0378cdb0bce178c02b8c4f0e46012466c800f03a6075c2cf841d0816053202bc0dd0806059c7c7404982c21c8c39f8cd9046a35d2022c05f005607dc6448033000a07d401b8cdb1d2a1a5413e8053066a01146588fed005e3b7a022c1f7005600cc002805f191200dc66d83e3046a058c39f40378092011465882b70bc60b0401b834502a610741f383e90b8633646278e9319ba058412185ed124d00de0228cb11fe2140466b8443006e070c21e85e9088e0b0c1898587197e0adc16085bf04321d2461e80671fe213a406e8e4b011e3cf461940458b7e0114024c55919a9011666c8037056e178c160804504a6059c2e18cdd02c60c1c2f68948808b14c466c831b088e10f422281d9008a010462783f118660eb412183d3071a2c7a01bc05303ea179c2f284a909c213940eb84e703aa335466c8cb1009232fc7f684fb006e3c8c77e40499962336402985e70bca3bcc20383450b72096c01b8efd09423fa462780dd08463c7201bc02f0d1e1a54717827d006e133403c8c4f07a2054474e40338056017c0fa81c3184e136c28e85e90bce130401985c7185d00ce60e82bd0582168413282770bca20a42f188270baa208c30f8c308057017c00281f50056012460e8c211d42308c02b8059182a13c4201806f03ea38d42818c2b080200cc2c48c24806707d401980c91825015e0fa8ea1184613c42f385e500ae1c942b0807d1dfa30bc12d8ff480af07d47508c2300de1324278840300ae30bc3a58513068a10047338c2a80af3dec77940498056017c02480551d120d4427781bd06a21cac13e8e98809300ac02f80050386015c6418cad00a6012474a85610e4a07841ac8589195d078627881bd9d8a15646594049995a179c2f28cb90092101c2838ef3098616e41a28f0480af017c00284c906ae093414581bd1c5e1c9c28b80571fde0d0c64841bd800a017c126828b06ae132476a83d1037a09f4395851700ae1284647832f1fd231120dec00500be09341458357066e06f40f08c8f006e31120f0c3570992179c2f2805303c20e7c12d81611fea313219bc4c906ae3b541e8800500be0934145832f00a6058c1cf432f81ba01142f484470586110c21e81c3190a324418a8ef30b0e108c0ea811685170d5c26482bd0582168427682770a2e1c9c3928e2f0ac23a546428c8f00de00dc6228403043509361ab84c90bce178c272828b09da145c39387250e5638bc2b0827d1daa3a541e8859f049a31140b08000851713941ab84c90bd2111c2f382c3088610f42f181c305160c54260858709d2145c393872b1c5e09f476a81bd07a209342cf428b8b7e331a0decc9118ae014c0b0839e809317a422382c3088610f465c8cad062a161a015c1bd05160d4402a84e700be179c2f18049065e323c1f381530b3e0db42e6824d190e324c0158c44865f3fc42748e9f1ca9012614581bd1fe2001419785010b7e0adc160821906a23fc427484e7009203740b383e90666054c1b68337199e33443a484c71876019c179433786a23c343928e5519e615a42798eab186a0e94671432f837a0cd47f8850f065e1432015c5730056058475c851a865f17942af428b837a07d402f8c1d00c20a2c1f38153068a0db42df85cd184a30bc61885730ea50a2e7f881f5056e0b0461684c70516054c1f48218851701841a2836d0e96309461787590a0230aa0dec1f5037a0a2c61141bd837a0a2c2ac8cc085170adc1608e4706be054c1f382199d260f8a0dec0050432131402f81bd1fe213a4642828b198e0cbc39387331fe2140466185230b7e170c6628cc90bda14f41c083fe865f3fc427484c50516331c2808ac319850a2e3968e94837b3fc42ac81bd190a330402984c50ac6330c2808cc70e960d140a983e907ce31343918cc4837b3fc427383130bd2111c1618443087a070c2c38503037a33d42b18002837b3fc428181bd19c2323426280530e960d140a98e4707ce314c3918cf2837b0c6c2b185690b1e33341ae81531c8e0f9c628872319c5017e002805f192a06f464b821980de100c1af8e3e837b017c64a8ff1037a147464d41bd83ea307c6408351037a3c3a02fcc8100be325c0fb8c9b099207d460f834b09f6014c19b81bd8bc617942ac8ca10ada15bc6548c9902ab126c31d405f8bd2) (ReplayFast.packedGroup 6 0x122033c00518fe077427583e90952137c3218cf10702019c61b8031041a073c12c8687187e197c73f406783ba0fa432184eb095207b41d18cd306b2019a0f6c443057a07b47f341f1800a31fc34485d319f907b60ee806119fe01340028c7f1fb612a42e984eb19fa316c3858e490d1107760ee81ed03e2162463741f188860af408e8fe680e301c466e41ed99a607740028c7f1976135401c806119fe01340f681fb1926337427c81f1070214442b4856719f107c60308cff009a07b464984f903f633740ee8cbb0bc607c41c38cf11d0e3f6c3628c6e83e3001463f84d50072178c1918bb70a2214dc2a58cf083cf07e402641dd997601340388cdd06ae05860fc8c3080e317640264067867e30c2030c5c9009b32a40308c3100ce01c466e804d03ba001463f84cb005a0d4475287271c8a079a026c00518fe01c466e84cb00ce01346548061186233fc27681f11d8233241a88eff1d4a05440ad81610e4a31bc62d8e6b01ba3c0c74641f180e20014030820080e30afc0098ca9000a31fc0308c31005a17a416084450ba233f41b086830ac23a5464981c5040d019e033807119921d9428582bd05823f6c2da407180ce01c40f88cdc83cf0b0c0e84071800a31fc0308c311952058c77f406784b632a40028c7f00c230c401682bd0582324c13b82751de6079a026cca9000a31fc0308c31005a0af4160804d04b6019c0388c9304ea01bc0f3ccc9099e1a3c722836119fa16f41618f9b19b901c60f1804c80cf0af4160827700da09e2026cca900c230c42f485e708861114026807100da3324637815b00ce33fc204826707ea2d3c0f38b6b06a2210c26c8cdc80cf01c46648c31000a31fc2f485e70a12210c28f8eff19b901360268cff00ce07760228cc880cf324c27d804d19fe32a40028c7f00c230c401685e70bca16fc67e83610d0615840ee8f2518de019c2028c3f0b7208742808cf8809b324c0268ca9000a31fc0308c31005a01f434786951c8a1b7c1b08cfd04fa01bc66482f31cb109f6654800518fe0184618802d1926013403e869504fa31bc0ad807485e73b245b542c3800a31fc12085bf19f90a2e2858fda82cb0fa408b406181aa32a40028c7f051607f466e84cb02ca33fc27685170e4a15840f78c9300c23af4664836b18dd05960b281ef192505960028c7f099613c428b87270e4a39142b08e651e26316c63780dd00c63bcc0b282f319910afe2e38cfe8517334c0fe8cdd069a0d4c6648cbb04f638142ed40df81be385c1578df2815f0afc159824e8037006c74b8993034a27da054c013015202ba0f5c013015a38e20f0c00f1d6107660f081eb176904461c083b303d62efa05bcee1146e38ac4e34023932614e44ef401b8036069c0d6898c803725ec0d989ec8027008c43f883703b2136c00981d909e6223c28d880480271db437e801b0846004a00dc1d909e6044405b83ad10ca006c2484111906e008c258887e81971bcc6a040c78df21baa05bc41d0025008e210801280370ec418b84e080270c54009887f03b2006c05b88370046225c0da87910f121dd423c83b906c619b2011c35f0036008c7138fa708e602c419b40b783b20cf200dc01310fe076405b861d06720fac00d40b7802621fc0ec8315081613fc25d84ad06be02dc1f580c70162151c24a40b786be11b4009887f03b202da063c0c7036a3f8a063c77f0766143205bc63b1c4e02c4201401b83b21874088833880270d7c00d848502f20c5420c80230026119c3a78e15057a1a0406580c7016d006e1a1828b0ef20c54207883d0f6e0484011801b029210641a284bb095a004c18984670e9e1f9c058883106ba14742a68d7b0a762132145c315083212ec256802300260c4c1a1817708ce1d3c058851d0a9a14fc145853d03521f1c3de82c30f5d14f6189877f0f0e1dcc161c31d0a7632cc1618dc2851710641a184670046004c3a780b10a3a14fc145853c8a7f1f740d4878c8a7b188c44745238906184a28ec023066e3e9a18ac3150a3a21fa19bc4bb095a152437043158046004c20f8419105a1df451781af02f212143d083370e9e385415e80c90d0102de18a8313016d14763c281b5106d146e33688848a2b11e433645138c421d8a286c77f0ee60e643c6450785ee1b5227fc47908ee228a279c479111d13be1a683591a2902de05b8cbd18460d5465644e98832045a273c459078e03b4178435d86ba20b2272c3b31f3d138642f83b310ad136e314888e896b347425a8d22899b3f1c17c4339867222ec3178852867318a4310884c862f0c5c1898338871b0ed41c644c58c6e127225ac3491a59125618b83131f2d0fae6f583eb1a81100e25d84ad05c2152430085cd1c61017e02f8fec867311c424a41d9896a076419c87710ef10ce60da879883b3131425a8423083a105c51781d909b6100c26683390fae06b44234403897612b4319840286730ee4228862b0a6a13843e687c70f6e11dc19c8e5c89c311ec0d683990fcd136e41881ad0f7913363ee81ad1099076625a848f03b1131625a848f03b20eb60588e27075912d625d84b50aba130e72f85c31e8911ae1a88d16863317542e38f2c8223008c0098313063211ac2cc8110896306cc3d344a185fe370224dc5a105f604d479d43f19dae100a088c59d02220fc2119c2331f41125605883a6875b))) (q (ReplayFast.packedGroup 6 0xffc29b862d03da0a1c0f780d919d621820f7c75d0ec21a7c3698f99054e0c220f6c815101a203c1da831d07cd079e0ef87a3035e20ca0efc4210f01075e2e785cb0b05073e25e84b70aba184a039c1cf00e6221a0e7c849108a187c42741c58aba397a0dec637094101ce311862d11650066210878108421064207841f037a075c00c84b7068212bc0088331097e00841e781170c7211942f181df00e63e9c0f381c5039e312c0ee41df83ae12bc0088331097e00841e7811708ca178c7d381df03cf03ac076879683bf006425b83410042077c6258d051aae077424e8d5d090a0d4c0a48d5f1a8e07fc0ac8d5083bb12f400f81dc83bf12f400f81df1892340c0ee8019004212746ac8485069a05246ad8d4503fe05646a741df803212dc1a08021063a0d1c1a4885b078205940e28d63029207fc6a481591aa5077624986da83af1dec0108fa70f3e06bc41541cf86a20d2c6ad81630bb2353a0e2c1c5039e35741aa8d56839f0d2c1a78d58838b341468183471a0d06f620c8874827704ec77241a182ee178c1708e1c82fb25941db895482cb1214049407789061312009c0c1002501d6242868100260672029c04f02c601d2017c02f06aa014c03b4161811e00fc009415b9bfa0556157818e8257119424282e11be6061471e8681033a023c00941098b663cfa07ec5270a0600b2079c3c708ee0fe2049c46307821272021c0431e960ccc271860080fb14a4049837e8027004c0ef407980263daa038c0131ea501960098eec80c3004c784405d80260eba02cc0131d01015e009871080ab004c7a04049802616ba022c0131d1500f60098e368073004c0844037802603f2019c01302f900b600984c0804b004c012402b890e16c43094005806601840168037007200ac06a800500c200b401b8f88806b0fa40b38f18805700f47da85cd007a0af41608275008a00ac6408c91190e31741ac8267006a3072015c03d057a0b0413a8045009200ac01a826b0e1a329a01ac087000a0b0415b825108860af40ce8275087a016401a80d100a9012600282c1056e094415e8275008a110c0ce804900ae09ac02c803507d2190c76b811480b3247450581a915f5015e00282c1056e09446538c6d00ae0582024c04902da13ac25484170675015e0028ca718fa090467d404980ca10747ef84a91ce900f602c850f00ae00f4223843d0bc61794068863b083219a41d5832c807300dc016850f00c200cc0028443057a178c2f282c11fce08040b4805c806f018401b80790066173400282c1056e093c01a8b16806f00cc0308005056e0b040f780370b9a094201bc07900fa00cc030802d00f203cc2e68ec100e200142238443087a111401b8c7118e631d40de8c1a806f110c15e8a2f1f0e08bc038812b007200dc0aa8ca5194e1c2c024872682ab01c412081bd185904ae490812b192e2b5464a412b82c6308c56a8c2081e70af4160804707d20cc4254807d1ca2005c06e810d0b8609e203ec443057a059c7f34079806600b476085e30bca07bc0aa805880cf0f1c02fc45905e101560c7811508322512028ced7128900e66628241192d00de64a8241196d00b601685d5006500d6002803518e231ec1218c42806b39ec1208245188d00b60028061006600d41008443057a00e47f38c270072178c2f28067005a32c41aa8155199500b60e28037193631940ad8051000a31e401684e319b21a141b04039851601b40e2800518f2309c0168c9b197e0154033803902a201e43298e4506c2173466c40399936019c613805f0071019e2f185e502aa019a02fc005056e0b0403e805f02560944023816480bf001463c8c9b056e0b04127805e80fb001463c8c9b056e3ddc06e805f9d36313a01cc013184e32fc02a800518f2110c15e8cb100be1a2c62780dd007230cc01f8025011e3caa01cc00518f203cc01c80cf199500e62f086d707c900d60308033006a00e40f78443057a178c2f282c100bb03346fe863b081e052c2e182768073001463c8061193600cc15b82c118ca068411a8251049e04ac65881ef09aa00e4644805d03a21a0c2b0807d0b76336a0d0cc65000a31e40308c9b088e110c15e843d0582073c120823f19b2313c0958cb103de09d4644826301aa03340688ccb187a068461983a7032a0e2450b41cf806a01840f78c6519360af41608275191205861318159123900d60b4806101aa110c15e819d1fce05846588c651996001463c8c9b056e10f4160816b1c0a093c6278df319b200d411f81cf197e001463c81ef1912380c1b041cf98ca01cc64d82bd0bc61794160833504f60d6c66d82790dc61b941338df50eae282c5838b03160a267c17c85651d8d0586632800518f2326c15b82bd05820c6c02b827b02d6336c13c824f189e099c11f8a0b032a033461e40f388860af4795402b80560d641a98c20805700ac6124071800a132c2638c7a80af3fdc02b406780b2332c613834f197d01262f18049178101862eb8032809b03cc5694033806601c2024c0391c5e39140eb859103a100ce0248cc903ce30c41a8800518fe132c0198ea48093013402485d919b9012602681ed0092334c1ac8160809301340ee806718b607c472287270d0e1cd40308cff0ace33e40e783a3009230da0e7c4ed0bd2178c561854519e101260028c7f09960e041d08cf1041a) (q (ReplayFast.packedGroup 6 0xf0442e433d818e120c31b809310b90ce61578184866b0c2c18880d90b2239e2121c2430a310c5e767827d002a3902178c78b03521f6a063c0c7110509662338485083210842f18e271a8238f431c86f1022e237c03e80de842f3c041eb40c7818e09640b88481042e222418b845708be06a419a82f11a810c5e12c8171018e120410b88890bbe0c2c188830f0d861b9c18b83910136389c19a431784b2064c1c6421786220c3c18b40c7867a0cb4444834906720b8419e841f06160c3431c8def1ec6165446f82170b1613742988db701fa031c291802b0955031e063889886930ce430e88df0a6237ac2c5833d06160c441878def10ee115c1c786eb0df23e341ed40c786160c441878457071e031c1ea432d86160c3c1964339866a096612c87a50672389c04d87c102560bec17f841f06160d2442c88090ffa0ed429c82cb15623da435043498c4e200c40e87ef0406155c29c82cb15620d0e13b869886730ce444443418c6e397a19cc41f06160c3c29a862d08ba0b3c675875d0dda0ce41c742598f820d040d7845f02de09641a186351cbe3cb42808ef11d060d221a1c485111a1e0c703881d0686104443c43438bbe0c44187834284b30d0419e825911110d0630e862d0682397c79685010aba3a0c44483499cbe14b425c82ff1d9e1794796848502f2119472785f91c2e10141ef83ce868711f41cd83668683189c21081af0f1d0cf620f8339876a215212cc30b061e096219bc53915610cd60d287a4865f06bc3d2432d859e117429a862d0c2233aa195c7630a761d743768396864b1214233849c86471ddc41c87430f350c5e22e85351b210bc63c18877020a1e9212cc535064909561b88434848b09146de834b1b9909161ab83511b6d090e18783110ccd09060e18f150131088e07a81c2843b121402e819c83e30e8419541eb85960c2201cc1351be205b406080c30071037e0bb80df0895079e298861d11bd07766b7824d11bd073e31b852283931ce439d8df50eae3e2a0e2c1c50392231c077894e839303a407689be838b268c49080eb163100b62c981d080271374294802c8023004400941618022058207ec01101f901d60088074838700440f540a9802202a2032c01100c90186008806080bb004402e40598022016202bc01100ad0156008805480930044024403d802200f201cc011007100de008803680670044019402d802200b2012c0110049062e0c4818b055e10dc0ce41138b623d12010c2f71c01007e16e8ed680232204008883280330b8412c40118022072400880191d7e12f425b81c50aba3d142e0811280231e040da887b0032090c31b846702ee120c2f280110042127406981dd1c220f843a740199f56222c0e7883303e2079c00f84bd095e004401087810fda06d443d82450032119c443854707da1d3c29b8ded01a2070a0f8c5571001079e4198241039f20cc0e787a30366072443d41cf839221ec0e4801f097a12bc0d687bf022614840e785470c76079c1ff80b102ce05541b780cf1fc9079e25784bd0a8e079c1e281111bb5073e12a85cb0439072600c87690485044e04381c880e7080c111401f803e07c41228072803f007c30e8021097e0bc424181cf0b6210641e783170bca125c089817703b90c5e241849d08ce044a0f8c4bd096e12bc25f81f1107e22b431388a485e312f425b84af097e0bc441f88a90c5a229212ac2e104a9075e34f875d1f6d072614f8582838707240e1831705ba0a6c0eb8250862f006431d431585b21d8c29d84b2862734041068d3485e714dc6fc42f185e22114315884885e318bc31888b08587114c27e80d885831d6c3b086ad0da61c4a15fc6391e2d09c6138826f0589092629d8248856f0b841e541558336066421b815483b3003c005814c8227044c00c411182220762155c353065d0a9e1418b708343189428a413b853204ea095c1a102550a9614983d2821318dc084407d873a01f20f9c62b03e50a2e1778e08847b0b4411e4209841a08220c1c2d7030509f67c388a684f70a9415542778bbe3d9a13ac1711f9509a62ef826884d70b647b2426789161eca131c3ed1e4d0966319836880273b340098f0a84af11747b086cc843b11cc10e401f84b2123c30e8263038a095c170801e84af187412c848f038a095a131c1f104b30964122883e84b3096444041c5897a12dc0e242598c3a12f425b86310c4e091445681c504b2068400f4259855e095e00f8255897a12bc1f842478502089c12341f184aa07c442242558c62189442742458de20062089c4210c6e120c00880210392070c20c8113048a185c15782570ba6093a122c5c90b7e0952121c42104831e8c0d78780845f12140ce421d897a12bc17086011dae1522105c22707f9081e23c860a83ff177c10185571ecd07c631488b2832311cc0c841ef840639ca0f6c67906c9079e0f387fb0ff214d43f441e783ce22c429c886e83cf14ec29b886a83bf35546b682411a95007e3c987cf0f5100662108019097a004401084bf003e077c0f3817708ce20cc0d48419081e045c1e78df3056e07b43ec83ff03e107b623380110042108420c81171be60b1c3a7809b083e103c0f687f91036119c6f982b7097e00841e78177097a007c1ff81ef03e3121410541ef8f861ee43e4853b0bed07b631681ed0fbe1fc427387f483db) (ReplayFast.packedGroup 6 0x12241e4846d02ee066c6fe815b007a0af477d40ab84060082003c0f30f4a001c13380cb10f202ac082405789120e1c0cd805702b5041620b8782815718840d588790c06041419781b50f6a202c24482dd008a3b5c4178137031e062421d810b015504de229809b066a1f92082c105036a20e2082c40b10f1032e154800704ce1e940798879019604dc08280e708f2177c0b8821710ed04de6a08888819703f43ed87431ade1f143dd80cb0766105451740fd826e36e46e382b9055e03f40c58df3015a10e4072838681fb040407a838681570e1c0aa8dfd007a0aec04c407591be173415b4057814e00f2003c7a501e6001c4468835111201d443e805711060edc1964057835a18bc22980ab0f8221743178ecf067a050c02b8813065e21da055c8670f960cf4055889081f3083c3b14045879a04fc07d843e800f001c319888c800f01140038d6f10e5001e03a811b106a03f46f588df05c20da423980071e96389a022c2e108e601d41858311061e0e040c6819511be37ac1b485310b16086412a80f9000e226c4488045113906563198850831b01d40c68633115e22d445083b70196102c44c40cb88a20c2c18780cb1f7a0e42065c30b06221bac37c80ca831b0e04170847300ea237c6f583690a62162c10c80f90236001c07ec7cb035a226a07cc38104aa01d41858311061e22bc44c88b5008b0f541db83070df5001e2ca84dd094a0c2c00384a3061a16c401580fd008a36d46cb85a70f561d346ce869704ca3bf2079c7a504f20aa403a80f30e8606346d482b1055e02b405380f9032a090c43884511155090e03a845308ba21a20cac09b00ea0c2c188830f032a22ac43487d10fee17740b8847f0a761b0c3738396832b026c188830f08ee06540b8836b0bba06b436186e706e104e6098808702d904c609881390385065619587da81f303e41c38059033103ce1548279032a03cc6a08e3d01ea095419183490f8a05841c68899103e177c41c85a30c52090a1a4cd4101ce0c2c188830d07ae1bd43808f490f82350407a8e3d02c20e3444685a310390c8e6a080f501ce38f403a830b06220c3444987d107ae05841c686f5115e2084380847d0b460fda12ac0750646224c22b886881e701d4079844d084e10ac7e68e0d04aa22aa079c07506160c44186834901ce040407a80f30fb622ac44a8387071a0f5c78588250dea22e438085a31e9103ce1a480f50202039c18583110bba0d741eb86f50df61bfc38086ed0c9e03cc04d807506560dc41cd886881e7040c07a810101ce01d407987d110320e342c88821048e2102079c10301ea0404073830d01e604741af8155870e05521aec07511261f141c3838d1e16207c1ae88990b46090a1a4c07506220c341a48893112a1f1443184770656062c41c811d0c5e1fcc1fc87070ec50d2603a8349115621a41d1839b10810e8e03a830b0622342c40c85910fee0e761ea8e7713c90e6e03a830b061e026c3fb853b100e0e5c7658dce8693222423b8311061a0cac68583490e060fe408e818b0f6a1ec4317832e86930c2c18886f70eae0f542c8881110161f8431787628657026c05680a706560164767885d0fde0cd6185830f0a760e5c376875d0ec6144c317885086570c2c18787b50f5a1eec317832a832b09e41548349032a0c8e227845110c50656154827906920cd40a881950dea222418583111a82039c1eb81ad064506561a4833508fe05c4188830d061e1c0436183f9032a389c1b54195832a35041b54195844606540218888832b0c2c186819486930cd423f817100ea0c2c188830d061e22ac44988691c4e350402184570446039c1eb86f50e021b0c1fc8195995606540358c38866b11fc0b8807506160c4418785dd066a3834685844d01361b0c3738371035a1fdc1a4886886e30c2c18787e5069220ba19ac47f02e20cd412ac0751126095440c4279855211c479c80b11c1a063c71383ff01660ac415780f505e2099c073837104f20d7e3da862f06bd0bc60c782af070e06640ad813305e201621c3c0c3070d0e366f882a3070f0304012435f86221f1402f87b084f311dc073830b06220c343ed88951096004422783d711720d7c37a85df04861c042d085a307f2209408e829904f10dc623b833506d706b4425433582e206b441c825510150cbe22c833484ab17741858311061e11642c88254842f0c2c188830f089e085a154c32f0f05090615182fb08da06646fe813d0882070c12083328547030c151424388ee0c441868f4904861924154860886bf18bc31488b886bb22543108898869314ec1cb433d83223c2a199c0371da50bc622082408323030c178404385c211cc0218191008e0fbc19984df056d0cbe13381b51069099e03a887c82c33b3c7138d4102c23c2a121c311061a090a0f8c1f11d1e17e203ac075106904b6785812d04cd0bc6060803707fd01d621080750f05031e31b816480eb0cbc3c1841910ee031c03a82f103521eea178c0751ade3b5c17882dd08b206a43ea87b10c5a0cd203ac33d0692103c063832504b218742eb8075113e219c22c80ab9dae0cd416e881680eb0d24192861d090a119c063841f06160c341f9835d01620ffc76b80ab02b60abc03a80c3008e00ec71f8d9d02c634521aec86d0fd621cc3ff887106b71d041abc4590a6e3d843b34349818e))))) (q (q (q (ReplayFast.packedGroup 6 0x259468887671c5a24fc7748dcf1f7a232a259c53904e912c675d8098895f25a44b382bf8c6e120c25782af1c86185c28085bf1d060afa257c4650c6e38c42fe824d0b7e3a0c0e744ad9216168c48a44a79262168c4b041c385ba3adc07d81c3031d129638286a888db0a04378892287ab0c5c48843d39282189c4b643cd918a2504077891e872f24ec3138952862f155c4b440718c6e397c0de846700e1025604a861f0c4e252204ac9470c4625d203cc45d063d01c624582ff0bca0c5a030c3cd094e043c06f8045054e0f4c00ac2dd0bca0bfc2458ecf1f0e3c2c00a81d900f201c403080951cbe0e5c7a243cd821e037c23683d502c20f32236c4a7021e179406f804507aa0bfc24582a71e1606d4252846d04fa025c26144a7821e0a9c1ea8495021e0f541538161036a037c0228037094b2e045c38b0909ce2dfa24acecf05463c2c09e81c30217042c1c343d581be0f4e0da83d48647168413d42a781be0f32087c0df179e037c022847906460f4c24a81b503622e0459f89af054e09046a08b09078e043c5bf449581be0f4c1918479036a06c40d58b85135e287c7138e3d05f600dc053832114e63f4c02e849103321c5405a8ac90d4601ca1e9c62907a50c8e06f8323036a3f3c5c284790642124438a8df503422b221e6c1b113850c8e31283cc84830d9c09184a481bf06d406f861d08a2011403e81ed0482046c23982e111be37ac19183bb06d214c42c58d411c4e039c04d8b910c4a2c545cf83c707b21bec5408ad10d3e0b44558424181be09045c843838ce21c0471942418c562e4a02ac1230b4637da01bc2a30482030402a8333006e0ac405681c300ba17ba118c6710cea08c436140df836a037a178c0c91c4d037e17881b101be0e0c0b089b0870701145c6847708a20c841c1849085e306d4178429388e6178c16e859b0dc23cbc149852b1c763d6a1c1c7170eae1252118c6f90705045e74e8231022d12962d183fa85e312945ca40db81b60bc2252c47908a20c845c884910e2a37d40d08aca89472cbc2738be8892f0d9c4d5449597261d8c53a449388ee2fc2244c2cb059a263a243c4870c6218944a5448792ee18a44a3446b8a722eb2225c479172910fe225843f11c9112e0d680de888b06b449f444388862a043188aae888718a43128a7c886b10d431789e8888327e429d8a58887f06d403e443d8c5218c45fd4435937218844dd4415876e290a209c53908230edc1ca86a1156110261d88490872b114437e86c9072910161d9849086c711e41b18604877b14e41de4403876e27521fec2f70bbe3f121fbc5350a7224121fac5350a7227ea1f8c2cb059e2a42195c61f1f9106163168184863f18b418f404180820caa10ec2fb04390f2e1e585fe85a70b2416943ad85d60eb2145c2ff051508262ee820887df02d401043eb85d20b9c55d405785d20bb41758a08808b015c02283e9836a06b44724057808a015c0da895487c30ba41768adc80af011402b81b3036a232c1f483e112210fa630e86290c5e12845fe4057808a06cc0da8057119501165be80450766104c5bc432197220edc5be431f8a6a3eda178c321063e0bc21f3c47b14410f96228844f12ad06261018188866b03ac586420b8a723aba022c045035a06d44728045036a244402281b512aa01140da820b00ae0cd41f0c967007a37fc1f08931050224921f0c07511f50cd630e86290c5e12844bc40578912178c02b420b808a05560da80f98366232a04cc2cb1ce101d616780f8808b037c1ef8075008a187449f840b1bfe00f404c40cb88da122406580ad02b502665c98b8b1682082c585404580ea0f7c250804509422e54205803d08f22e4c5c582c31615011603a8334807b12240228099015a029c1c3803d0335026624480450216055401e8387013101d603a80df927e01f60d58a2080eb178c24483df00af11cc7138e3d00ae037c03e807487bf24fc0f6c1b11361062616b816f044e07b2085c2dd021606221eac1ab143d0f4e5c2862517110aee2ab8b90813337f415d809902b50f363108be085a70b5416989b887970cd431886290c5e30421e4c62f17f10ebe5c8862517290cd619a8baf0c562ec21d6c2ed05ce28721d1c455089e273a1cdc63309410dfe6ea85631bb5025e296809706fd0ad61d382b50755094e2e685d704a50e5e2dd85c504a50e4669282ab08d636ba1b8c2ed05ee2ada1b5c36b12720a04494436b850a0a1c5834245848a12d204cc43b01310d7e227845114650d761d98e5c869306844b2420b8506082a19ac62117250cbe0d083b706c50cb600b800b022d0cae6ba8f29056d0c8e1918ba30c4a2e92193c63117d90c8e318862918110c462ab820304ee1d5210bc2ed042d0c3e19383a8861b1c3c75387308617155c01043079c420362178c26704f10aa6296827c801311647db4007800e002213cc007094d09be003863e84cf001c3224255800e1902121c4d70a8d08f628286431c2100fe16e803e84331d5c2ee8fb71cde10ac11e421785d22bc2107cf75043d06163878e0f03d5023e0508dce807f119c0c28df3007e0bec10e808f0d0101b613780e100da0532003c00704ce06cc41a4195849a3a0a0c6c2fd0b6e186a0c5c0a11561050e32d8246826f01740cc41058386389a008c2ff002103ce1ff80b108e202cc07a82f08197) (q (ReplayFast.packedGroup 6 0x2dbc23a8e0680032f742a5817f036e19fc32a8001068a0ed4673413b800e008c5f9848117ea0b3c1958ae28047008c5c741299c0e11d43368ae281230bb438f408f93a604a45714041811e0242011c007012a008c0208bf3011e2b8c7b989d302532d8454c81058aae189c08240918c4e3dcc50289f7130a28642ab8104811f023c7038df108ea02d40488ae2811f189c7b982ed140a27dc4c285570a72080c050808f0d361a6423e86a3149e08840ed813a820b080c1a1808f8a72023a048c6270aae00841018a988083389c6a0843301ea0414020812917e6389c04d843305da189c048813101fa3d5411182c905020c243658df506ce2faa098c62705da28144fb8a110aae0b2c101828104ee1b2c18440918c4e29c45608a19059614e407e8f550d35008e2f1860303260694011861d0c4e277c0bb8e271a8210cc17080f511be37ac09880910b0a0c02011c1a502e20bb40118af31552277c1658433166a04c45b683fd05023f5a011c1a50902064c04381e31ee6267400d80230aae080c105869b00420ec404d8d8a83c712041768e270866026c09881e304460b2414083090d9637d46888ae2844729942578ab483c729c456084b3160104c67138d41086601041118129853e021c09881e3074a04a2003c007171d094e4ef81a514a5075e22e865883830bf47d74007871602542a58bdd000e303c60683cb0c762ab46768af7059e33ac3ae869f0eaa1774174820300ea2ac413586bf0136028411b89e31a162ce2003c00717e5053e03f8024800f2b8c003814f1e9a02541c5854b17ba07042ee82cf08ba18b47db81d70eba1d8414f869f1b562a6455880a119da080c55886c70136094c12f826104ba363400182731b3507061c58bf4800f053c7a6809507162f7430e800714be2bd4165845d1f6e1d743b086ed0da60c2413f8fb9010e07045028f0b1d9e01a406080590baa37ea0e0c193034a26747998d0b08462bac04d8397145d001e30e814f1e9a02541c5854b17ba075c5fa800715320b3c30e845d1f6e1d843698e710eba1a7c558826b0142027c0db867d0cfe391432a81d106c2132c2bc83b50002021c69885cb1a55001e30e845d1f6e1d7437681a5000e264c5328f331a162a8c04d83970961001e30e845d034a05c41678fb70ec21b4c738875d0d3e1d540e086a30bba080c558826b0d7e026c04f809d0376094c1308229045609740018221043e17042dd85550172001c133868304f20d842658de284a72c0468589ac848b026c68541d78592075c22e8fb70ec21b4c7d68e7083af3d345b78281053e327c64e846c829f02541c582fd0b663d740eb8615029e15445718a4117ea18b41228b29034a38344e9424597ba152c00182991b5633bc13d41d7812a3d741c58bdd0c3a09140bf845f003606940508a0514aa075c6e7424587162f742a5861d0b66000c12d8095048a095c22e8fb70eaa1d7434f82eb04a60ba403a82890d721adc35d8e450e8e19fc1528171036d094e4ce825315690bae4c98a6504a7040c16e822d04a50a962ee82cf0406373c13586bf013e07442bf849f0b51095e4f08b371a1604c41524245812a3d74520861d04ae2b8c1758171059218742398bf5153211741228fb684f70b2414c827b155611746fc83b50963108c543427b85d605c4164820309621a9439d8ea3044209ec2bb8575017233a41da84cb0e9512c61648e2d0c7a08dc7ce44738bba2fd212bc2eb08e6297c57a825703d511ce1648e710d9a1d5c6758bf488db0b2473886cd0eae33ac5558fc516dd0916101824487df29041e9c1a513a50e2e5f9809507160f4c5fb848b1e16381c54c8ae3016a3d3405085391b9e1a643518f1b1d450f4e5fb816113a50e2e1c581a514810e2e1c58bf6872f0ed47b6438b812a0e2c1cb89d284ab0954748439788e6389c6a08e0d0136039c31988df1bd62a645718b2916c214c42c58dcf0d3a091a1c5c38b13a503de07b810700490e2e31981dd11be0816741861483830ddc2a98533040a14920dfc1bf03821afa1c2c47d12c10c5e1c583850cc90afe29d828b0ec50a3637786a0847f0c5411f805e85173b443ae4245862a07c66868754831f39c436586a30d660a2a04ac965127e25544b1809503e217ac2a5828d11f60914167862d19d61d7434f853508ce157c48882e900ea0c5c66f818e851b23ec4b18071048b2444167862d19d61d7434f85350962373a0f8c1f112c901c6084807083e307c449e88f912b6243c16582bf05d2080c4ae85570c4e091449782770d9611b40f54245921e37fc17d89590d0211f41f741f1927e259c242846504b20afc31c86f1093a106420f83b103e2189c1e98397120e235c4948539051907c62428465093a07c415f855f022a244418b80cf01aa35c40cf8ee3038a17f42c485d1048912d63518f0b016a3a8a258c0a111950fde2588ab0812b02544aa418b8aae133204ac09512c624444b2893f0bd60fdc22e82e9059e18b418f875d0ec21a7c3698e71031617ac1fb8467096a23920c5c18b096f0694465418b91b2062c45e44b582e223ec0c7cab104d6026c104818f05ba249204ac963122202544aa44af8a720b2c34d4095895e12d44ba8949120a23bc04a83f7034a0b2c240827511aa1a6c6ec8926896b239425a89650c4e24fa25ac4b511f614e44b244b591f6) (ReplayFast.packedGroup 6 0x60c032818713b106360d989d8830f060c0d9818700ca26420c3c1b30306061c20b829d00ca06cc4e8818d0ece1d5c0f989d4831b0db424d8496830f01944eb4183836a25a40da896711f606d40ba815505ba0fb402282030596114c23c895512c2257c3b1853b00ea0c541e387550eb61d7413f81cb073237d437c869f06da085425383890de638a20bac01f02a902b60da88ca80cb383468580ad014e01920a2c4a51c65040627e831e81cb043c23783ba80f7021c09a816d01ea04041c640399d0612a4712402f85aa17747ab401b8d3e1d743874001971e2ca409d801b01ca00040178281050e0c0c5f9803900f603cc4b14039920229c47ae80391c0e3ea45568aa308ea0c1c305407b86060a1c14082c9028a02f40b789ad00f623420a2cfb9122e01ee7ae8256805f0b245f98ae305d239c436681871531006e072800100363b5c1ff82b1055e039c0178281050e01ec0a28a7112023ce47598aa300ce2a9a0a2c28700020ffc0738ed7055e0ac40bf873705920e0429b814501b21d7434f8183017a09ac6e7817102ea07340db86610145060e1438fb9122e3acc0338aee828b0a1c39b82c9030602f40b88a491e7223aa05ec2030a6e177405e407b805e0a1c140801b07fe039c76b82af056211c405887370bba0b245548a5315e605145b18973040605c406c859108b23acc3aa875b0ebe301c35f86f908fe0f1c11b86c107b601ec1ba831b080d00be00d873705920e7c18481450d9a060c01781878a6e080c10c4183940a2bac0d4818680371cdc2ee82c91f7e006c0c682530a6e060c0d2899d040602f603d8237041202f20c1cfbf0bba28144c2820308c2060c104807a831b1cdc164839f061205143668537030a099c10c41879e72245a017c9f7154606a4017414594a6300414a81a512e63ce44ef40e580563d0c5fa40cb8322032a03dc5dd19d208ec7ca8210805f3ce44804001965200bc01583cb0c7600042a58bdd19de33b4072828714f62e0c5668bab175201ec168876304060bdc0f840e580562f741e580e5151e2f7c5c183f115b20f8411c82030283086436640e580560f2c0728ba9155629a40a040e5805600045ee80e507960b5422e81870bea1d543b086d3047229ec5668ba7175607fc5a240e587960514072418785aa11742fa87550ec237d43698239159a2e9c5d587411f45051616a845d0bea1d543b08df50da608e45668ba717563444513414184721b343ab802b0ec62fd209dc02b17e901ee53d827b170500be09d831902760bac000802b17ba152c17e830104f23b3c017806903ca09cc7a28069027a051424581790bca06342ae852f04e20b8c01b83cf1c9e061c03d815f02c6342203dcd1302ba3552017c00100562f74245820107c600bc03d8145028207047888373177a0e441418b8f050e2c82017cd131b4a34e46d08d951b3e13241c4802e85fb0bf409d4301819e3c2a17ec5c90bae3cb2175c0cd1e150a5614a8ba681cb2ea40d48a5480f7039403d8b0e80df01bc0a442a582c6343a14fc17b024e167a14ac1a914a504ee000813b171d0a0e1da8bf284f72b345d48203062900360068ee684970b3c14381d680ab0154125860c84f30324785427783b2153a072c285050e2c02032c059087210dc0ce819b0572030c1c3806501c9015623e8054808337c409a82a305220102133c203133900861018021016a183c34d83b11b31088e04380d682ef0b5c699414382862fda09bc2fb026d051e2ef8df50d461afc19186068287155c571402b80562e3a03dc283168901267968e5f0b5a3bc420e8f7e80572fcc54c802b00f60122098c089077e035a024c04902860124000802b08de05dc11181311ee6099c7dd8ae305be08d4000846f12c6099c13f820317ee155c0a386990e721b842cd85311b9e3e742ba80310396132c53f825103a236e411286871eaa19fc283816f036d099e11c86cb15c62fdc0a3c1ff16c104c62cb8f7311d63efc52b8a051432177c31385570262080c0ff82df0d321b2c39c823904fe1b842cd80870a62373c7ce85770136072c1d8825101ae089405a8146844701244b182230286095e5718e0708ea37c405a820306162fda11cc3091ce20bb457b4049844608e41cd8ecf091605e4000846f04ae04bc319841d0a863cb472f85ad1efe012212bc2ff091611bc2f1827d06f618cc2a180491e59088e0bb8a40831b05ec0c641e787520eac194837d004905de1e9802b85c23b5c5e48bf315320e0400082cb005605dc2cb81e70446189c0d789ad050a0c2436581ff1339088e0d789e283cf05dc0158539070200045fb86271c4e026c5b08ae3050a04a20f1c285012104c60988a1882ef0e04000807b070200040a8817705f600dc1498fa7027a0bc40cc4177870204ec00041438c4e2fda09dc1a9148100ae1c08001027600ac03dc1af13a500ae31983810002160417081611bd601ec1b4858b005606a45278a191422292422b80ed02863eca09dc633070208e430a807b1ff104a616583f6820b091c047c2030d5e1aac34f86cd042a079c04c40418182021c07b816c8073021c14a80388047157c6f64007859e0a0410c8fd680032f245c78bf30276001c30180230c760f2c04a854b17ba021c69a8001132e0104082845d063e1d546fa8129011d04164cb89e115ea2aac05081050d36))) (q (ReplayFast.packedGroup 6 0x162c7168f71056d03be03d80ef002901ee14c807a81df0b245738091157901ce039814501f101ce09a840100e603e40d98b8d01de29d45658139172103be7ae8ecf002a03bc1e3805f02de047459f8a7315922e1c11382ef0c663cb42d08e330e063ec40b38c5881f304d42008073138a0a547ae89b1002a0b2407c89911356266c1408075031e18cc4eb40f9802a263c0d086d10dfa03e4248414583662e2a09ac135036605145c54091850202420a2c073138a04d40d9817b172a051400a8b7d14ea0dc42ef8b4103122b2a0bdc17b00b62c2c07785df078e11dc0b7818716fa29d41188364830f124438b8b7d14ea19cc1b2417b88ee016c5c48a81162a0d94339871706ba108c5bd413580e627140c38df1016a381c23a813513b226440bd89c30766108c4de417b89221c546fa86a302f616844cd82f704060a64107418780b626944ec8991032e1b2c6fa8417030d065e16889b11336065c4d541a185a226644d789a9032f0a047384073874601ca0bdc36d136101ce00a807302f606cc0cb840103422e2a0cbc073002a05ec0d98acb032e2e2c6ff81a1836603bc5c980671719065e00a82d30366105c5c5816f032e068453a419797622d2454085dd01b20bbc11381ee82f726c40bd8df11eba065a0bdc07302f507c6140809882f7016c171801505a605e40f885e51e163b3c17f811d025e266c17489ab044e0a0418486cb0d6609b42d08f4502f608ca039c25703660a8403941a196822e341fe8f8280e7112c0d08df1016a2b2c5ca82f70576182c3b586a714ea01cc5c841a1889600540b78acb0342371c6dc80b505ca2e5415d860b0ece1dac35382de83432e54565844b02de06843b3876b0eda19cc35386fd05620c1404d8223016a0b7e53a83fd00e62d1a111c40904450ac653b83fd1685068622581a10cda2fb212bc25705433b3c200812f00910a5623b89d084af095c6f88197816a27640cb876b0d4e266c4ea80731321095e4d889d9002a26ac16482810122105c4e841f1936200547f089d9032e1dbc36982c906120a044d5419783e2266a02dc23501be016c2268e0d083a0e8a02dc23500b6037a0aac061024b055449f405b846a005402d812507da342c79084330a96108c20b8a2f04c6065c12b8a3b147228d4148c47703c9095e04d83b304ae1d8c29d83950ebd095e52c8a4d0a720a520cbc9f513da27ec4f7810113f1049602d823a81b70b64179405b835606b449f81ad08f6064c12b801f07da0a4402d8a7716fe1d8c211875f145e1bf4202405b8522095c0c9801f035a11ec02d8423145e07945c2847b06420e6202dc29104ae342c04d801f035a08d43f18a730206105c5358a7914fa04941e385dd08f605c41db853509220e5438487150e2e1d7c1bc83770cf61c043748ceb1cda065c71983f9072e0e4c150858d0c8e169402d80da85230a440d68b92852b0c740698dba852308d412b843301bd095e0d681ec838f11240e341038522040a129c25304ad043e0878486852711e424942839c420db206fc01501be111406f83e911c1040631783b70201037e0da81ab091e02b406f8a1e84f7292c0f989f2842324f4108894a84e7291c2ab8a4284cf01844ac423b8476288212bc3c91721094e3158631172508ee0d9898284730edc518423788a6113c52641ed834e26c20c5c53705b2062a09cc2d70a720284208411188460442081c1030272342a0f2c45303e60ee427e40ad803e251200ac0ad002a2b2a024c48b02f2012200ac015015a2c2a00ac1e500d20794056893f046e00540f64237807a07b2105c3b916f1079605681e504162e520d0c1a106ce2d1a0dbc625036d082e20b804100ca26c422a8b41171a2e442d186250aae0d8c1dc842316f1079605681e5041624fa108c8f705ee06dc4a3420b821e007c4d841f1834227520e3c447038d079605681b1127d065647b81f3128d05166ff8b8c815b02b455980ad032a07c40a281b303ca100458e89a516562c9c0b083b708ee2cb41cc8a62809318cc2378048828b02b40ca81f11d9e047478580b508020ba430e86310c5e397c7968b331676154428085a11d06299c7d28ea3028a2cc20f8c0ad03ca07c458e8b2f05d2298c0db8b2a83e318c459e41e5832a03cc05681b3134907361808fe4836f11e42ab853909a1065605681b5124905d60618eda815b02b40ba81b700ca06520dbc1b70366073400a82a7118107360878910836f105c02241958366266a0bac0ad0366007c4cd40f98806270a056c0ad01f20b7c2cd86330bf6397c22d819481f303e4034cecf1e16030402c80831eba01a414e83191bf503e60ba8045002a03e415386310c5e25d207cc06101f1005624a8014831b0efc061838701520c3a0c1c47712c103fe09e80fe815b060c0568433031a18c431481b313cd0636219818d039a06cc219899113aa06dc29c89c2839b10cc23786e10a6206cc4c881b788f20b2c4ea80e58aae021c01040ad815a18740728486815b02b40d981b700c2257448388d712ee0b2c29c8e27013610420dbc1b31ade2762056c1b308f2166c0568061008a06dc14982b71c4e14c404d81cd05961a6c6e7896f16c63e1434c41cd88f223e448183b71d5d06de23c88c9117e234c1db820a815b35bc0564187892e27420c1c1b50366060c314862f086a01944bc41838366) (q (ReplayFast.packedGroup 6 0x23f401b81a681b7114c148804d01b503f64b5803701f9023e02b8025011e0222098c1b1036a26c2092c1ab036a28aa080cd6f00ad037e012893e814f00941f4405d91ce06b44a0403b80ae3b5c15982af07fe039c05883f3004a023c033809118ee066406b8ef700760172048c19112bd023e6b78966811300940924075929206b4477406191b206b447b4057804a015c0d68061127d015e0aa8025008a01840c4805700ea022447188e911c2236c476847705920402044c02502c207c203ac057004a01840aa88e51e1609e406080c30665015e0128061031205540228057011201d447188db11e229440f94075804a01140308075011e25644ab895b08ee037c161408f804a0184022818301be07ba03ac02503ce0b24030808900e601147138e3d05e2029c09b818301be244424887150e3a37d4369834906d639c202bc02500c206240aa81e700ea238c46c88db11e223b402b81b680eb00940f38061091e00dc04781310316083c10880911fc218ec2a582030a7601d415f8ced04120c52108c90711ee03bc47a420f92ba24f4077892e831701840c5891a841723540d98948820304044778e270136104c46c41f3865e23b20f8c06101be01140c181f103df07bc4b341f180c2255c161895a8383122c0e04091812225e20f7c2c3073223f20f2c06712bd03f64b7894712ee03f45b1418b80c2062c487408f804a079c01b804500c2389c6a0809b01ce079448a88ff011e24ca0f2ce2701360b8401281e7006e01cc03084771cb614c40f2891b120e0dac09441e780c2084448641e581be244475780ef1269076e4a181b3119d069e48388ff11ee03f447a41a1918206cc4864091920a24dc4a482cb0121062e0228061121a246447984ad05061d8a098c04500c224544a188ff12e204c410b8933040614ec003418980e6005446e4155804a05520c3c2bb172905f615d8aca82f7187c0c5410188ba04020a2c62b03c904e623481e6826b11f41204131808a099a06fc17d012902261f2809480e708d406f406182a2018202fc151054d00b6269802c80b7114c24840218aae0082012c02500be29d2012c025081a017c0448b8a804b009402f807300b6108c06c8fd1145d036623b847b14490226012805b0ec61d7c37e875d0dda14ec03980891f3d016e02d805f172502ce29d846a80b704d4713809b00b6009402f8b9116160b442098aca804b017c0128b7c80bf06b40a2841700bd02261d98451063a0d74217838e80bf06b402f8073147d017e044805f016611dc03984e50732291202fc0b300e604d4713809b0c66237c2988415072a1a8402f40b3804a05ea044c41d035a01cc012808906be03643af86fd016503661af82cb031102260d6802500e604d41af80890167290c52882390921022651e87170dee38b46a08e270136039c1af8a3f078e0f642c582b70a62017e6e78a02804b04d46b78f3900be2e7403983e707fe03d407380b3016211c402d808917262e2c0988b0b0b2203643ad86f902720f7418d8fe5074e0df41bd80250a8e01fc03584d706e6053e1058b90827304d479c805f171603643af86fd00e635bc1f38b9d092104c61d883bf145e0b0c09c408980be01cc09a83e71dae0acc1ff80f5016635bc0588f390262053c51783b102722e4c1618b8a80bf06b403989f1026a01cc79c8d6f035a08dc76b82b3058e0ffc07a80e7016602c402d805f0342061c51e875b0df2283c2c882c10606022421683d8811309fc03981351e7202cc1ff8a3d00b6283c2c88ed7058e35bc11b81870ebe1bf43ad86f90eaa1a8c05a80e7034e07bc517808914060f74101831b043e3f940ed8fc31f0107be0f28a42834f0ec472e41a1835a291202fc073035a08dc02d814f076229140c3875f0dfa28f472e842d00be283a0a7cc77029e035a0cbc2731405061e02d81868313016c522818783e617cc13d8591142505ee0398a30828b01cc4f8413980b62c4c58881e514c104d60398111822206b411d41119362069c11d40fd844e0a0435a40f38c66397c7a385271f4901ce20e807281df0b24048407381fa01cc07780f31eba10040b0801502222e5c5508ae917a22ffc5b4828100e9044623b813500e603bc0b08f5d01e603f400a811117ce3f345c5810116c604041408075154904d603980f301fa2f1a088cadf01fb03bc03980151eba10040b080fd15c204e45c640fd80e603bc00a80f31eba058423b80fd0222113c24882c30e3a2a745b28b930da607c207ec47700e603bc00a80f31eba058407e8ae505860ecc2118ad281fb2aec56483eb15b60a041cf40f981ce017a077c0ef171603bc03980fd171a03bc039807b1682113c07e829301e62e541b3876d0dfa0c8424840ef80e603bc54a807b002a03cc07e80f916d22ba45e88281026a01d45ff40f980f6005407980f9028a2d7416482810122301403a8bd6828b01ec00a8d411c4e039c04d808f16b903e61648aed01222afa077c07301fa03bc54b807b14de00541648091153d03be039807b002a03f407780f9026a04e65af867717dd04d603d801501fa350471380e70136023c5af40f981fa2b82077c07b002a03cc1e380ef040603e409a8b5716ca08fc03a41358592024433b8bfc81f30054164807b01e6350471380e70136023c5b1841316ad023e10182c90502023c04c82470d9a) (ReplayFast.packedGroup 6 0xfc0268285050e2bf45368b530a6e10645a684590bea08443aa803d1bea1d045a7400780c202d40b28639000e270454580ab009a2d545bc8bc502c211841074007816a018401f8a8b040602ac0268b5516f20ba46b7801f178a2c6c29b8006816b2a2c055804d16aa2de40308bb9016a270412c8bc502c21174107c13512a502d65bc81af041d02ae0308b790c3a18b40b28161178a025412c8ff2809b2de40268bc300c20bec34080b51bfe00fc3138bbb08fa02ac54140ef96f20184242819b0186067417d8bc30c4e085423381c3081e2c5c5a580ef177508560b089bd035e2532108c285035e269a107c09502c3108403041358a6e0b6417382850cb1023e5f884a317f900fe20c8adf007e103c570403f959610841e3803f083e121417f8f8712222b4c0638ad708ae0c740d7899b08ce05840e18a5d15ca023c55940c787821a4201fcacb018e18b41e3842112222b9c273813515662af401f81af1335031e0638ad715ca0f0410540c795962b9c2108381012a0f1c3138135018d082e242820988ca18e424e40c795ca2af417d81af0256266a038c0c700e1081e16b864d04290816210809483e712a47a841f1931e14dc4e541ef87ea27bc29b8a3a83db110451c41ad932a0ef44e440ad815a04c40d281ac802300440f3c2cf0cb10046008873683cb00447d441438022050a015c01100550256008809483b700447df41cd80222f720dcc0111e9d06de0088a5e836b004450241b38022245a0d8c01115e906b600889e0835700445e441a780222b020d0c011135906660088b44832b00445e94191802229220c6c0111731062e0088aea83130044601418380222faa0aac01113b9053e0088ba0829b00440dc41458022261209fc011146d04ee0088a18826f0044513413180222ea2092c0111705046e00888d0822700445384111802227da087c011151d04160088a7a8203004455140fd802226d207ac01113c503ce00889c681d300444ed40df80222b6206dc011133903660088acc819700444b140ad80222952053c011181d02262338eb680fb1084000407b80220fba000c011000101d60088bf280e700444e94067802204ea030c0111779017e0088b2880bb00445f2405b80222a6202bc01116c101260088a40808b18b43118a5a807714dc29a8a72804f00445fa40258aae2fe200acb8f002300440d981b500be232c02f8011036a06b40c4802700ae00ec012801500be00440da891112c2032c6ff895f0cee24c201dc05f087d0096022805f002206d44b34015804e015c02f8011036a06b4247803b11da251400f804507fe2374073805d00c1004600881b100f500464d880670092017c03980251596009c02b8ed7055e0ffc058801505aa114c17b82bb040e1d9c3ab85f50a6200441d88fe50cd600d40ce4011804e0bdc15d82070eda1bf4008844b00b5009603a8027004a0f7a03ac0451725019e0088b94803302444d840118022005400c8027091e009405680568033004400a8027004a004400c81ad036a237200cc027004a004450681ab123d004600c801102610066008802700323c2c02f803b0342076c2d88113073637fc156820b0816019c0d988c30cee2332033c92b044e23141058235004e036c4a08115053e16443978d7304ca353202fc027004900660888011804e00640128057016206d41ff804500be00ec008804712c2044c01c83010751017e00c8027014d0176013802500ea019c148805d083628ba00cc235004e009402b8019081601240b08ecf02260ffc09f80391ca20732024c07d00f500660138057004a123c00c848b05fe058419e8ecf1e163e1c1ff80dd029a070401c818d08490066013802501b2017c00c8049083628bc0a78453004e124438b8757032a06ac514814513d901ee01380de80bf009c02b8025008a0ffc073804900be06ac51280671445017e013805d00ce250a024c125129101160808027808a009c21e4045875e009e013861d091e12846e082af009201440224049882e009e0138327171a009e0248253004e0fcc30e848f128a01ec318862500be06c4243890d1ef23cb472f8f0b1d9e03cc47b892b0b42154405a811d12820bbc044405f8bc623144dd805f1ef2122c72f82ff1e8e11bc154407b9c1606c40da89b68093009c024863103662752024c02703da28845c8862504a6009c30e8b9507e63b3c20e812f0092005411a807b136102461e680910669036e1e6809103622682035ce3f023201ac0cc409181d203b44d940899c661294751407b96fa288453a8b8b16163cb476783650b4204741c1402784a6009c03d8d6f021d01ee1298d6f04a6006401380730c3a0774048402784a635bc3a184330c3a077404884431bd6237c2ca80131a8203d471385e307e60f3c01380e7013614c42c5848f091a005403d80890c6218a45ba80db15f1022600a82d101123f4c1e38b9107b2189437d8ce515a102466a080e70c3a237c713809b0a6237ac2c5811b040a03f43188b63035a281c4fc8a130502024207ecfd315962c2c5c58a75078e080c16883d9051a085206dc281153e02461648e271a82026c0738104811f16441ce4089973618945cf403b802a015c012808f0076022419e83ff01ce079201dc08f0112015c1ff80e700ce3b5c15783f3004a00ec04883b1077e066408e80fd01b6)))) (q (q (ReplayFast.packedGroup 6 0x13c00a803908b23edc3ae869f000600040048041020601ec05b815100b6096c11a8417001e06940bb81b4801f116400882890d7239147db875d0d3e076c2ee82cb01b605140aa82bf04d60f1c23f809f03a201e405f84cb0af1002600a807b012a01d400780b48007000c0048051026d0026001806700f6013c000800900a204fc088813b0ec60a143ae809500ea06d434f8177057e09140a240098006019c01c845900f6013c03a80670056003c0f781b903cd000e03d803907a2013c000802b0326016c06c82f5039a00cc00181eb02521b3404d8757001202b468580c480070004027803900f6016c06c80330056009c165802b0a96073403a820305ea05c41e885dd08b2069400480e903521d543ae809b012a1a8c0df86bf0d3e021c685826b034203cc018822904c2097404e8003043e170c05c8255062500ce015854b039a01d410182f502e22e4c09285dd08b20b642fa83150eaa1d6c3ae81cb0d7e1be434f822502ee2ac407e809b05ba342c04a80df04fe00cc128804901ce162c6f2814e81bf066408f81930092040206cc05b00f600e40278001005601d40d880d901be069c22c81a501de036c0d98d0b0846026c03f8065049104060a58d770bae3632074c28b0be901ee03a801500f6007c0004039800201d400780390202063400f80e88203005403a800107da01ee007807a807301d4027800102020fb420e80388203003c01581890202062c0c68191032a03a415f81a90136342c04a40e981d206940c840eb81d6081a083c2fb0546070c21b819d1bfa04f4064810a800f0d4c003410586a2001a07fc34d000d03de1a5800681eb0d6400340ef8c5a04d2048c17f012100960128bfc80bb012402e4071884201c201fc03f001d0386378802a818f0bdc0a340bd85b202f203cc45d062d01262078049000101460078074801301d403c804f039a00240ca404980a2103c03a800f082e01244a24051881e0052019c02b0262177408280330ec6080c3aa83151ebe1afa024c075001e0b740248051018b06a404a404f809e01d2054c537179902360f781ec8037006c135406380c63df470f8148803b18e40154017803a005c062407f876a001a039c373011a001a032c31d000d015e29b8098800f28bc0038bbe809710840254039801e2512019c2cf05b20412014c07f06fe15942b48de6804714dc30f83110be9003e00a800f035e02ec065400f80e60004033801f07da003c22c845d0329003e00080650072019c31680c705d2003c01982cf005626440898065003e00e40e6810f050a075a007c0670c5a0004015800f1322007c24a81cd0a96008a007c001008200e4014800e8073015c08d402980ce14dc06382e90c5a0b3c0e08551005217d425a8754805300ac0e081750002125403384590d1a03a407f80a9007204e41df8028801f0384226842700ce14dc063862d059e0004151800f038603d4045802081c300ac31d80670a6e031c174862d059e19640b1802903ca157c0458d36818f019c3168001005606dc29b80c701b6019400f81b30a96037c22e8135034e1254011c63b03ca008a063c1af017606ca04cc2e90406050404c40bb8846002a05ac1a90091025e04b8bca815f270c0d181af143d029e77480a5930606a44d8408d811a0e4415584ee81470564152407d8de201f204bcbcf0aae2b5a046c391011a0d541a38d20811b34641a78db0810713dc754852280ff37b46f4856f1bbd01a60be818715a1018621d8eee80bf06a45c8405d867612ac28181ce80b31da402bc01f0129014e31c83688053019c027800f0016032c014805f00a601cc01b8dff00ba139c0c14053835e0052014c0cb002a1254014404f8056009c3168014801f003c000404b835e0252007c143001d00ce09a8056801f00ac0058007079618ec2af800f003e00540658029835e01ca007c3c500c2377a005c0690abe01f40328069084200ac1e5863b0016030c06080c901ee050c029400b80d21084015863b079600cc03e8065000e00a4007800b020e013c06b83c5005618ec1e5804a80a735c469f818100e5012e0a18d711a7e012c0e981810742364c4c8820d1bd900a62108069005618ec1e5807d1b8e0a740198007005204cc097811902ce016402780d7078a31dc0a180af1a6e37440fb83511bd1013e01580d3015201840e68fc080531084034802b0c760f2c03e829d006608d400381510326066c0b681431a6e36b46c7802901a6377c1ac83551bd20dbc6e2402980560f2c31d81431a6e350c0278cf708ea34fc06b8029011a0ec41e2838100a6194c32886550cae1974331867f0d7a028c05280bb029a0a24166873d04be141c053403380fe020c0b4816b01a203340194069884201a40004061876a06aa01ec55716cd001e5bc803d000e01840b0804d818e025201ec061000e04245a5815100c200fc0038ecf1e16121417f8f870bca05e41428637037a059430c8f470a82025c29780e104fa0b1423282c7031e18b45e0400796f2001c3138061007e155c02680ef023a058405a803d125a103c20c8951129e18342d1847d078e0fea05ac2590c72103c378841904ee0714055c55f1ae100f65bc80070c4e018401f8557009a0ba470c803d06121b2c6fa860b0e82109c0558b5303fe2a22055c6590a6e103c542403d96f23864003862700c2) (q (ReplayFast.packedGroup 6 0x4400780050002103c20c80151232244c48a81a5078e230402c83ff01f2242200ac8fb0036009c0078015003900261e083ff0162002200ac9650a6e005200ec01112cd006e01380138022188c4b34011800a35bc25b800f80062392005c0031441001610280008007000c000800508422592002c003000a2f2c0058001090a003c06980cf06023b8c0cf8dfd057a06bc53e80a10092004c008400f801600042428419001e08240d7800b000600145e580a108be2b3c5cd802b040603aa008c0050a96157c034802b1a750016005817f00060004242817908c60f04049861d00ee107c2078419041617542eb85cd084200144b2801105f61a040ce806b019a03240608073043a054c7ac820105c601b413881c71db20eaa008c1af168e01a45cd8ba300aa2eba007c0031535002e000848502f2003c00584630782024c30e8005002200e41ff801f016235bc7da8035056a00947f2837b0485002e007800b0023000c4ea400b800212142338023064a00e420c85d5047a3ed403980cd01a2056a001c0010042000c1758ecf001e002c09683410092042418c801c801f107c0004003801e00a431380bb007e0004242841900060254049840f0c720e1433688fb12be0d5c4b340038042000420c8011001e00a4313803f083e103c03f820b00360c9401c85d51f6a009454680a90005009601c80011dae0ffc00f8031033d006e31381af132227444e7835b13ad004600780290c4e00942af80bb0042377c00880210002121420c85d70932006a008c001001e189c0108ddf081e107c2ea85c31bba129c17d868100d603340084029817600a44b4401b9b46006c0ac815f019a03440428d831ace056c730402980420004242802904122ff2014c021000210645f48a9f001e06bc22c89d901de00a45b340258002107c007803f0aae008400583d5004a00b4014c2fb000237fc1928107006e04ac30e808e804b002c1ea800f007e155c54f82cb00420004242803d050a00bc4ec8467064a187473886cd1c5a00940cf815b1dae026c19b8096804b155c54f80cd05e200a4012403980023b8c11780c9067100be007800b035e0f52010c03f001e00041e183c100460c0400580950042155c016c1af13b100860008485019e37f415e83c10786002c0cf8ee30602157c01180d5001e103c04a80130a9606bc01684190041003e01f8001090a00bc4d8800f07620f04067830100d23b8c0cf8dfd057a0b9417d804900262e4c0158fd50071004e242817908ca18e40298e310bfa09342ca801301c500e62bb87390e761a8c7168a7504060b5c0bb8221171209a459f40219a5e058c0ab815d1b4e36246b58f91022a0a3c10d401b82c634a2007c03900d2157c01789b10002121420c800f010e03340fc808b03fa07d40428ee3033e37f473082b9049e02446b48d6701fe3ed46b0400f807201a42af8001001e14840fd820b001617540b2854b0056025469781631b4d003e000841f0002082c00785d714ea003c30e802f13622e4c23082db007201a42af816f007e080c29b802100361c3c01d809b03961d540f980d704022e54061810d03d2031a01dcdf91a5e03d46f0400f807201a42af800102ca152c015800e807300041758ecf0682107c024810900ba0c64210801d824e076400e403380fe2df2017c00100e2008c00083250c3a00fc2428259081e10642ea8421083e175c017801f07fe3b5c19682af033e38fc0ce8031819a00d4039402f8002152c0158095000601fc6d0815902c6057c6c08d271aca033406e8062805b06b44c8853903e100ae5c9803b14fa14dc0598bca80530b2c17483090d9a38b436586a3040609ac39881bb013600a47b780d6805314dc17381eb0d9e192c27a82cb0d9a1d5c2f88e2d03ce10ac21486cb0bba04a402b820304d600c435f84d304560744341826f0aa605ca004c463093a018433586b1008e0022013c969009a032a010c2030619007603984190661006656b80038002000c00c8b89003a012c4e6401d97122a4c00082590832103c5f1842117ae2f6c04a845909ce03bc592810716b5006600182f70aae00645be801d0002008c20c84210041008e0008467090a034c067815a80430254000825917aa0fc4548854b08ce0c9420785c30bae17345ec847d03c600840138b59010a07d411a80ed03be0bec08b401d800217ac167854b039215d42bb8419081e107c11e800701fe03d46df8d1b1b66020473340198aae0004001802914e626bc0118b930842038400e841900320454055402385ae05bc101855708c21c3c0118755167e0a5c17d80c68053000c05d8095035e270a001c00100522f3c0158a1f13de26042448003147601f405780948007080c2ab82f7030a0724001846100360c340d78575004600c42658f36805700ac4d780010842068c04a402b890212240d481a5012a03944c84029979e28c454684810002119c00a802904ea2df2014c02705962e4c0708b08804f1a6c010809b0102389c0e18b22802b080c2ab82f90ece1d5c716817105ee177c16c817b005e09ac398863d0be21164018857d0059003e014800f1bad00466948dd3020a372a007c56b0ae615c46f040098832107c33440038a6e189c17682030132086405e8767086219b2000c02b004e000400180090206010402d807b001e14ec05b400f80ea) (ReplayFast.packedGroup 4 0x260c2f5801b000a000c0058a690022023400e860305da11f431180210032117419581e7050e27fa010cb2b04962f2a00ec0030bd6006c008808d0016001400e8b2b0bee008200ec005000618b400e89eb09ce00860078a3c803b18b400280030002003c51e845909ce03bc50a810914150046005800108ce001400183c1001201dc30e8011142a296c4fe828700ae2822008c0010012187423383c100ee17ac0058a69000a0bb423e801d16560a1c18486cb1bea0044305401d800627c40058001001218740028003141e0a1c02b8a0280370054001800101c2006c51489ed12fe2e4c233801f1c260b6450f80d300ee28b423e832b1401006e07080150006000414d801b045a042400e80450042008e0018982804303840018001003e0fb404482dd1c26023451e80e701360f1c22c8fb70eb61d7437c869f07b20f5c2c582510396084c4f7841f00c900760018a4480370a6c07083f3000a0544001814b0036262450d801f050a048c046854b1aed006e1f98003000a05440a5829b01c2000400d8467003e0fb4709808d0a9628f406980d108b201dc1d680450146079a00dc2cf07e605440a5898712fa18b4142812303c635e431b898a802b002c0d78004802700140a88003014d00460018196801f106400040058002108449f80270026))) (q (ReplayFast.packedGroup 3 0x3600084670006152c0f983c101620ffc03b8c0b00d2003404581fd067e03c46c38d7f01fe360a006c0050006000406b8151002e0034274400780020014005812107e60544001800f002a120c31b8109083e024c041814b000e08f46be8d0f01ee35ea00ac00f0002001400581a902420fcc001841f000e0544034855f1b1234bc0a581e11d3a058c0ae82971aa9001e000800301a203540fe8e1101e236046c2800701fe35ec0ea8d7c80230fcc00880050016000c0d180a48017005400d800b0046000c1f98a450023000400281510c7237bc6b78e271ec635040ee804301a603441968e350ba201ca005c0150006) (q (ReplayFast.packedGroup 2 0x1c07080090a960014005812107e60544001805f0352004c0448e1304c603ec06980331b76349c6c080f700de3722007c001000e03447098012801b06a40154009800e007c0094007802600140058001002206a409083f308ce0034003802b078200241ff8fe50baa01dc01a80690abe2e446c3856f1b05) (ReplayFast.packedGroup 1 0x9200040028003000e06a451f4007800201245c64001800a002c00380e1001200340078001083e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21745 : (runProg 6 (evenMask 217) (s21745,get4 s21745 0) p21745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h72 h80 h84 h88 h103 h108 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u120 := (R u88 (R u84 (R u72 Z1246 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4390 u39 39) u87 87) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1039 84),(R (R Z5224 u87 87) u96 96),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u108 Z2223 108),(R Z5843 u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3209⟩,⟨⟨(R u84 (R u72 Z173 72) 84),(R (R (R Z4634 u39 39) u103 103) u120 120),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1414,(R (R Z5463 u86 86) u96 96),Z1414,Z1414⟩,⟨(R u45 Z2398 45),Z6408,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3472⟩,⟨⟨Z496,(R Z4961 u86 86),Z496,Z496⟩,⟨(R (R Z1604 u87 87) u96 96),Z5593,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u113 Z2612 113),Z6730,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3716⟩,⟨⟨(R u16 Z682 16),Z5064,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1924,(R Z5719 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2921 113),Z7372,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4090 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1170 u24 24),(R (R (R Z5260 u39 39) u96 96) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5992,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3267⟩,⟨⟨Z267,Z4691,Z267,Z267⟩,⟨(R u29 Z1469 29),(R Z5488 u86 86),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2496 49),Z6516,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3533⟩,⟨⟨Z519,Z4981,Z519,Z519⟩,⟨Z1730,Z5620,Z1730,Z1730⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6850,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3767⟩,⟨⟨Z776,(R Z5116 u96 96),Z776,Z776⟩,⟨Z1962,(R Z5738 u96 96),Z1962,Z1962⟩,⟨Z2999,Z7707,Z2999,Z2999⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4535 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,(R (R Z5287 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u109 Z2319 109),Z6172,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3319⟩,⟨⟨(R u72 Z328 72),(R Z4907 u87 87),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1495 93),(R Z5527 u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),Z6584,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3591⟩,⟨⟨Z555,(R Z5005 u96 96),Z555,Z555⟩,⟨Z1815,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1815,Z1815⟩,⟨Z2768,Z7165,Z2768,Z2768⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5156,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u72 Z2071 72),(R (R Z5766 u39 39) u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3083 124),Z7761,(R u124 Z3083 124),(R u124 Z3083 124)⟩,(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4594,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1364,(R (R Z5432 u86 86) u96 96),Z1364,Z1364⟩,⟨(R u45 Z2339 45),Z6256,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3376⟩,⟨⟨(R u65 Z446 65),(R Z4926 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1536 93),(R (R (R Z5560 u39 39) u87 87) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),Z6676,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3651⟩,⟨⟨Z579,(R (R Z5030 u39 39) u103 103),Z579,Z579⟩,⟨Z1847,(R (R Z5682 u39 39) u103 103),Z1847,Z1847⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z7261,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩,Z3879⟩,⟨⟨(R Z960 u20 20),Z5185,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u108 Z2166 108),(R Z5812 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7833,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩,(R Z4319 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4419 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,(R Z5234 u87 87),Z1101,Z1101⟩,⟨Z2241,(R Z5859 u120 120),Z2241,Z2241⟩,Z3234⟩,⟨⟨(R u72 Z185 72),(R (R Z4643 u39 39) u103 103),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5471 u86 86),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2421 109),Z6428,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3493⟩,⟨⟨Z500,(R Z4966 u87 87),Z500,Z500⟩,⟨(R Z1628 u24 24),(R Z5599 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2616 113),Z6759,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3733⟩,⟨⟨(R Z718 u80 80),Z5071,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1937,(R Z5724 u96 96),Z1937,Z1937⟩,⟨Z2942,Z7388,Z2942,Z2942⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4512,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1266 29),(R (R Z5264 u96 96) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2299 45),Z6012,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3274⟩,⟨⟨(R u72 Z277 72),Z4702,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1475 29),(R (R Z5499 u86 86) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2506 113),Z6532,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3542⟩,⟨⟨Z534,Z4990,Z534,Z534⟩,⟨Z1756,(R (R Z5627 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2713 113),Z6859,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3795⟩,⟨⟨(R u16 Z783 16),Z5129,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1973,(R Z5745 u96 96),Z1973,Z1973⟩,⟨(R Z3021 u60 60),Z7725,(R Z3021 u60 60),(R Z3021 u60 60)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4546 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1342,Z5293,Z1342,Z1342⟩,⟨(R u109 Z2326 109),Z6194,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3333⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4912,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u29 Z1501 29),(R (R Z5533 u87 87) u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),Z6600,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩,⟨⟨Z560,(R Z5010 u96 96),Z560,Z560⟩,⟨Z1821,(R Z5662 u96 96),Z1821,Z1821⟩,⟨(R (R Z2783 u86 86) u120 120),Z7180,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5161 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z2110 109),(R (R Z5791 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7771,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4603,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1375,(R Z5441 u86 86),Z1375,Z1375⟩,⟨(R u109 Z2360 109),Z6280,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3413⟩,⟨⟨Z471,Z4931,Z471,Z471⟩,⟨(R u29 Z1555 29),(R Z5566 u87 87),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,Z6683,Z2575,Z2575⟩,Z3672⟩,⟨⟨(R u108 Z600 108),(R (R Z5035 u39 39) u103 103),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u108 Z1852 108),Z5687,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2846,Z7279,Z2846,Z2846⟩,Z3883⟩,⟨⟨(R Z988 u87 87),Z5192,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u108 Z2177 108),(R (R Z5822 u39 39) u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7839,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4334 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4435,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1117 u24 24),Z5242,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z2275 108),(R Z5871 u120 120),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3246⟩,⟨⟨(R u65 Z226 65),Z4651,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1442,(R Z5479 u86 86),Z1442,Z1442⟩,⟨(R Z2456 u44 44),Z6444,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3501⟩,⟨⟨Z506,(R (R (R Z4971 u39 39) u87 87) u103 103),Z506,Z506⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5604 u96 96) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2649 u60 60),Z6809,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3739⟩,⟨⟨Z722,(R (R (R Z5094 u39 39) u86 86) u103 103),Z722,Z722⟩,⟨Z1946,(R (R (R (R Z5728 u39 39) u96 96) u103 103) u120 120),Z1946,Z1946⟩,⟨Z2965,Z7559,Z2965,Z2965⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4520 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1292 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2305 45),Z6028,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3284⟩,⟨⟨(R u72 Z288 72),(R Z4714 u120 120),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1485 93),(R Z5508 u86 86),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),Z6548,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3570⟩,⟨⟨Z541,(R (R Z4994 u39 39) u103 103),Z541,Z541⟩,⟨Z1762,(R Z5634 u120 120),Z1762,Z1762⟩,⟨Z2734,Z6875,Z2734,Z2734⟩,Z3806⟩,⟨⟨(R u16 Z790 16),(R (R (R Z5140 u39 39) u96 96) u103 103),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z2030,(R Z5752 u96 96),Z2030,Z2030⟩,⟨(R u124 Z3031 124),Z7735,(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4551 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1355,Z5302,Z1355,Z1355⟩,⟨(R u45 Z2331 45),Z6216,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3351⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4916,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u29 Z1505 29),(R (R Z5541 u87 87) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),Z6620,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3618⟩,⟨⟨Z565,Z5015,Z565,Z565⟩,⟨Z1828,(R Z5668 u120 120),Z1828,Z1828⟩,⟨Z2787,Z7239,Z2787,Z2787⟩,Z3866⟩,⟨⟨(R Z907 u20 20),(R (R Z5166 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2136,Z5796,Z2136,Z2136⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7793,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1403,(R Z5449 u86 86),Z1403,Z1403⟩,⟨(R u109 Z2364 109),Z6360,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3451⟩,⟨⟨Z483,Z4936,Z483,Z483⟩,⟨(R u29 Z1565 29),(R Z5576 u87 87),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),Z6688,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3689⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5045,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u108 Z1859 108),Z5701,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2854,Z7289,Z2854,Z2854⟩,Z4056⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R (R Z5214 u39 39) u86 86) u103 103),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z2187,(R (R Z5827 u39 39) u103 103),Z2187,Z2187⟩,⟨Z3180,Z7848,Z3180,Z3180⟩,(R Z4342 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4451,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,Z5253,Z1160,Z1160⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5968,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3261⟩,⟨⟨Z244,Z4671,Z244,Z244⟩,⟨(R u124 Z1449 124),(R (R (R Z5483 u39 39) u86 86) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2473 108),Z6504,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3527⟩,⟨⟨Z510,(R Z4977 u87 87),Z510,Z510⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5610,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6842,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3762⟩,⟨⟨(R Z771 u80 80),(R Z5106 u87 87),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1950,(R Z5733 u96 96),Z1950,Z1950⟩,⟨(R u124 Z2984 124),Z7625,(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4527 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1310,(R Z5281 u120 120),Z1310,Z1310⟩,⟨(R u109 Z2314 109),Z6131,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3302 124)⟩,⟨⟨Z317,Z4731,Z317,Z317⟩,⟨(R u93 Z1489 93),(R Z5522 u87 87),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z6564,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3582⟩,⟨⟨Z546,Z5001,Z546,Z546⟩,⟨Z1789,Z5646,Z1789,Z1789⟩,⟨Z2750,Z6987,Z2750,Z2750⟩,Z3826⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5146 u96 96),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z2047,Z5760,Z2047,Z2047⟩,⟨Z3051,Z7742,Z3051,Z3051⟩,Z4218⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4587,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1359,(R Z5308 u120 120),Z1359,Z1359⟩,⟨(R u45 Z2335 45),Z6231,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3357⟩,⟨⟨(R u1 Z408 1),(R Z4922 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1509 29),(R Z5554 u87 87),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),Z6664,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩,⟨⟨(R u16 Z571 16),Z5023,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1837,Z5678,Z1837,Z1837⟩,⟨(R (R Z2834 u103 103) u120 120),Z7249,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3875⟩,⟨⟨(R Z934 u86 86),(R (R Z5171 u39 39) u103 103),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z2159 u44 44),Z5805,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7810,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩,Z4246⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4627 u39 39) u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1409,(R (R Z5458 u86 86) u96 96),Z1409,Z1409⟩,⟨(R u45 Z2385 45),Z6380,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3456⟩,⟨⟨Z489,(R Z4957 u86 86),Z489,Z489⟩,⟨(R u29 Z1569 29),(R (R Z5583 u87 87) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2590 49),Z6700,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3710⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5056,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u45 Z1880 45),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2866 u24 24),Z7352,(R Z2866 u24 24),(R Z2866 u24 24)⟩,(R Z4080 u96 96)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5218 u86 86) u120 120),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z2211 u44 44),(R (R (R Z5833 u39 39) u103 103) u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3205,(R (R Z4354 u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4391 u39 39) u87 87) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5227 u39 39) u87 87) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z2224 108),Z5845,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3211⟩,⟨⟨(R u72 Z178 72),(R (R (R Z4635 u39 39) u103 103) u120 120),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1416,(R (R (R Z5465 u39 39) u86 86) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2411 109),Z6412,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3488⟩,⟨⟨Z497,(R (R Z4962 u86 86) u120 120),Z497,Z497⟩,⟨(R u16 Z1612 16),(R Z5594 u120 120),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2613 113),Z6754,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3718⟩,⟨⟨Z696,(R (R Z5065 u39 39) u103 103),Z696,Z696⟩,⟨Z1925,(R Z5720 u96 96),Z1925,Z1925⟩,⟨(R u113 Z2927 113),Z7373,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4091 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4500 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1172 u24 24),(R Z5261 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5996,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3268⟩,⟨⟨(R Z269 u8 8),Z4692,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1470 29),(R Z5489 u86 86),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2497 49),Z6520,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3536⟩,⟨⟨Z522,Z4982,Z522,Z522⟩,⟨Z1735,Z5623,Z1735,Z1735⟩,⟨(R u49 Z2682 49),Z6855,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3773⟩,⟨⟨(R u16 Z778 16),Z5117,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1963,(R (R Z5739 u96 96) u120 120),Z1963,Z1963⟩,⟨Z3018,Z7708,Z3018,Z3018⟩,(R (R Z4158 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4536 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1323,(R (R (R Z5288 u39 39) u103 103) u120 120),Z1323,Z1323⟩,⟨(R u109 Z2320 109),Z6180,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3320⟩,⟨⟨(R u72 Z331 72),Z4909,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1498 93),(R (R Z5528 u87 87) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2522,Z6588,Z2522,Z2522⟩,Z3594⟩,⟨⟨Z556,(R Z5006 u96 96),Z556,Z556⟩,⟨(R Z1817 u103 103),(R Z5656 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2777,Z7169,Z2777,Z2777⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5157 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u72 Z2074 72),(R (R Z5767 u39 39) u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7762,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4595,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1368,(R (R (R Z5435 u39 39) u86 86) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2357 109),Z6260,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3382⟩,⟨⟨(R u65 Z447 65),Z4928,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z5561 u39 39) u87 87) u103 103),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2556 113),Z6680,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3652⟩,⟨⟨(R u16 Z582 16),(R (R Z5031 u39 39) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1848,(R (R (R Z5683 u39 39) u103 103) u120 120),Z1848,Z1848⟩,⟨Z2841,Z7266,Z2841,Z2841⟩,Z3880⟩,⟨⟨(R u84 Z970 84),Z5186,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2171,Z5816,Z2171,Z2171⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7834,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R (R Z4325 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4427 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1112,Z5235,Z1112,Z1112⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z5864 u120 120),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3235⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R (R Z4646 u39 39) u103 103),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5472 u86 86),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2424 109),Z6432,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3495⟩,⟨⟨Z502,(R Z4967 u87 87),Z502,Z502⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),Z6766,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3735⟩,⟨⟨(R Z719 u80 80),Z5072,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1940,(R (R (R Z5725 u39 39) u96 96) u103 103),Z1940,Z1940⟩,⟨Z2946,Z7390,Z2946,Z2946⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4514 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1267 29),(R Z5266 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2301 45),Z6016,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3278⟩,⟨⟨Z282,Z4703,Z282,Z282⟩,⟨(R u29 Z1477 29),(R Z5501 u86 86),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),Z6535,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3564⟩,⟨⟨Z536,(R Z4991 u96 96),Z536,Z536⟩,⟨Z1759,(R (R (R Z5628 u39 39) u103 103) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2714 113),Z6869,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3799⟩,⟨⟨(R u16 Z784 16),(R (R Z5130 u39 39) u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1974,(R Z5746 u96 96),Z1974,Z1974⟩,⟨(R Z3023 u60 60),Z7726,(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4172⟩⟩,⟨⟨⟨Z87,(R Z4547 u96 96),Z87,Z87⟩,⟨Z1351,(R Z5294 u120 120),Z1351,Z1351⟩,⟨(R u109 Z2328 109),Z6198,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3335⟩,⟨⟨(R u72 Z383 72),(R (R Z4913 u39 39) u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5534 u39 39) u87 87) u96 96) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),Z6608,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3614⟩,⟨⟨Z561,(R Z5011 u96 96),Z561,Z561⟩,⟨Z1822,(R (R Z5664 u39 39) u103 103),Z1822,Z1822⟩,⟨(R (R Z2784 u86 86) u120 120),Z7210,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,Z3855⟩,⟨⟨Z883,Z5163,Z883,Z883⟩,⟨(R u109 Z2116 109),(R (R (R Z5792 u39 39) u103 103) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3089 124),Z7772,(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4606 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1380,(R (R Z5443 u86 86) u96 96),Z1380,Z1380⟩,⟨(R u109 Z2361 109),Z6284,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3417⟩,⟨⟨Z472,Z4932,Z472,Z472⟩,⟨(R u29 Z1556 29),(R Z5567 u87 87),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),Z6684,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3674⟩,⟨⟨(R u108 Z606 108),(R Z5038 u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u108 Z1853 108),Z5696,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2848,Z7283,Z2848,Z2848⟩,Z3884⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z5209 u86 86),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u108 Z2178 108),(R (R Z5823 u39 39) u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3158,Z7844,Z3158,Z3158⟩,(R Z4335 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4439 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1118 u24 24),(R Z5243 u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5956,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3258⟩,⟨⟨(R u65 Z227 65),Z4655,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u124 Z1443 124),(R Z5480 u86 86),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2466 108),Z6448,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3503⟩,⟨⟨Z507,(R Z4972 u87 87),Z507,Z507⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5606 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6834,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3756⟩,⟨⟨Z724,(R Z5097 u86 86),Z724,Z724⟩,⟨Z1947,(R (R (R Z5730 u39 39) u96 96) u103 103),Z1947,Z1947⟩,⟨(R Z2970 u60 60),Z7563,(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1304,Z5278,Z1304,Z1304⟩,⟨(R u45 Z2306 45),Z6080,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3291 124)⟩,⟨⟨Z291,(R Z4718 u120 120),Z291,Z291⟩,⟨(R u93 Z1486 93),(R (R (R Z5513 u39 39) u87 87) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z6552,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3572⟩,⟨⟨Z543,Z4996,Z543,Z543⟩,⟨Z1763,(R Z5639 u120 120),Z1763,Z1763⟩,⟨Z2737,Z6876,Z2737,Z2737⟩,Z3811⟩,⟨⟨(R u16 Z793 16),(R Z5141 u96 96),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z2041,(R (R Z5753 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u124 Z3032 124),Z7736,(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R Z4210 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4552 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1356,(R Z5303 u120 120),Z1356,Z1356⟩,⟨(R u45 Z2332 45),Z6220,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3352⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4917 u120 120),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u29 Z1506 29),(R (R (R Z5543 u39 39) u87 87) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2531 49),Z6628,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3619⟩,⟨⟨Z567,Z5020,Z567,Z567⟩,⟨Z1830,Z5670,Z1830,Z1830⟩,⟨Z2791,Z7240,Z2791,Z2791⟩,Z3868⟩,⟨⟨(R u84 Z923 84),(R (R Z5167 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z2156,Z5797,Z2156,Z2156⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7804,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩,Z4236⟩⟩,⟨⟨⟨Z141,Z4619,Z141,Z141⟩,⟨Z1406,(R (R Z5455 u86 86) u96 96),Z1406,Z1406⟩,⟨(R u109 Z2365 109),Z6364,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3452⟩,⟨⟨Z485,(R (R Z4952 u86 86) u87 87),Z485,Z485⟩,⟨(R u29 Z1566 29),(R (R Z5577 u87 87) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2587 49),Z6692,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3691⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5047 u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1867,(R Z5703 u120 120),Z1867,Z1867⟩,⟨Z2857,Z7290,Z2857,Z2857⟩,(R Z4064 u86 86)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z5215 u86 86),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z2189,(R (R (R Z5828 u39 39) u103 103) u120 120),Z2189,Z2189⟩,Z3181,(R Z4343 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4454 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1165,Z5256,Z1165,Z1165⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5976,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3263⟩,⟨⟨Z247,Z4675,Z247,Z247⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R (R (R Z5484 u39 39) u86 86) u103 103) u120 120),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u108 Z2478 108),Z6512,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3528⟩,⟨⟨Z511,(R Z4978 u87 87),Z511,Z511⟩,⟨Z1712,Z5616,Z1712,Z1712⟩,⟨(R (R Z2654 u20 20) u60 60),Z6843,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3763⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5107 u39 39) u87 87) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1951,(R (R Z5734 u96 96) u120 120),Z1951,Z1951⟩,⟨(R u124 Z2985 124),Z7626,(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R Z4147 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4528 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1311,Z5283,Z1311,Z1311⟩,⟨(R u109 Z2315 109),Z6140,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R Z321 u8 8),Z4732,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1490 93),(R Z5523 u87 87),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),Z6568,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3583⟩,⟨⟨Z548,(R Z5002 u96 96),Z548,Z548⟩,⟨(R Z1812 u103 103),(R Z5648 u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2754,Z7027,Z2754,Z2754⟩,Z3827⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5147 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5762 u39 39) u103 103),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u124 Z3079 124),Z7743,(R u124 Z3079 124),(R u124 Z3079 124)⟩,Z4219⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4590 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1360,(R Z5309 u120 120),Z1360,Z1360⟩,⟨(R u45 Z2336 45),Z6232,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3359⟩,⟨⟨Z429,(R Z4923 u87 87),Z429,Z429⟩,⟨(R u29 Z1510 29),(R Z5557 u87 87),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2552 113),Z6668,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3642⟩,⟨⟨Z573,Z5027,Z573,Z573⟩,⟨(R Z1842 u44 44),Z5679,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2835 u87 87) u120 120),Z7251,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,Z3876⟩,⟨⟨Z936,Z5173,Z936,Z936⟩,⟨Z2161,Z5806,Z2161,Z2161⟩,⟨(R u124 Z3100 124),Z7811,(R u124 Z3100 124),(R u124 Z3100 124)⟩,Z4247⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4630 u39 39) u103 103),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1410,(R (R Z5459 u86 86) u96 96),Z1410,Z1410⟩,⟨(R u45 Z2386 45),Z6392,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3460⟩,⟨⟨Z491,(R (R (R Z4958 u39 39) u86 86) u103 103),Z491,Z491⟩,⟨(R u93 Z1591 93),(R Z5587 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2591 49),Z6704,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3712⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5058 u86 86),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u109 Z1905 109),(R Z5716 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2895 49),Z7357,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4082⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R Z5220 u86 86),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R Z2212 u44 44),(R (R (R Z5834 u39 39) u103 103) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3206,(R Z4362 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4392 u39 39) u87 87) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1057 29),(R Z5230 u87 87),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u108 Z2225 108),Z5852,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3232⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R (R (R Z4636 u39 39) u103 103) u120 120),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1419,(R Z5467 u86 86),Z1419,Z1419⟩,⟨(R u109 Z2412 109),Z6416,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3489⟩,⟨⟨Z498,(R Z4964 u86 86),Z498,Z498⟩,⟨(R u16 Z1618 16),Z5596,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2614 113),Z6755,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3719⟩,⟨⟨Z715,Z5068,Z715,Z715⟩,⟨Z1928,(R (R Z5721 u96 96) u120 120),Z1928,Z1928⟩,⟨(R u113 Z2928 113),Z7383,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4092 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4507,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1254,(R Z5262 u96 96),Z1254,Z1254⟩,⟨(R u108 Z2290 108),Z6000,(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3272⟩,⟨⟨(R Z270 u8 8),(R Z4694 u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1473 29),(R (R Z5490 u86 86) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2502 49),Z6524,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3538⟩,⟨⟨Z531,(R (R Z4983 u39 39) u103 103),Z531,Z531⟩,⟨Z1736,Z5624,Z1736,Z1736⟩,⟨Z2705,Z6857,Z2705,Z2705⟩,Z3793⟩,⟨⟨(R u16 Z780 16),(R (R Z5119 u39 39) u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1969,(R Z5742 u96 96),Z1969,Z1969⟩,⟨Z3019,Z7718,Z3019,Z3019⟩,(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4538 u96 96) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1327,(R (R Z5290 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u109 Z2323 109),Z6184,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3325⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4910 u96 96),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u93 Z1499 93),(R Z5530 u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2523 49),Z6592,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3595⟩,⟨⟨Z557,(R Z5007 u96 96),Z557,Z557⟩,⟨Z1818,(R Z5658 u96 96),Z1818,Z1818⟩,⟨(R Z2781 u120 120),Z7178,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3849⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5158,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5788,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3085 124),Z7765,(R u124 Z3085 124),(R u124 Z3085 124)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1369,(R Z5438 u86 86),Z1369,Z1369⟩,⟨(R u109 Z2358 109),Z6272,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3385⟩,⟨⟨Z455,(R (R Z4929 u39 39) u103 103),Z455,Z455⟩,⟨Z1553,(R (R (R Z5564 u39 39) u87 87) u103 103),Z1553,Z1553⟩,⟨(R u113 Z2557 113),Z6681,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3653⟩,⟨⟨Z593,(R (R (R Z5032 u39 39) u103 103) u120 120),Z593,Z593⟩,⟨(R u108 Z1849 108),(R (R Z5685 u39 39) u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2843,Z7267,Z2843,Z2843⟩,Z3881⟩,⟨⟨(R u84 Z971 84),(R Z5188 u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u108 Z2173 108),(R (R Z5818 u39 39) u103 103),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7835,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R (R Z4327 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4430,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z5236 u96 96),Z1114,Z1114⟩,⟨(R u108 Z2272 108),(R Z5865 u120 120),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3237⟩,⟨⟨(R u1 Z195 1),(R (R Z4647 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R (R Z5473 u39 39) u86 86) u103 103),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2433 u103 103),Z6436,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3498⟩,⟨⟨Z503,(R (R Z4968 u87 87) u96 96),Z503,Z503⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5601 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,Z6770,Z2626,Z2626⟩,Z3737⟩,⟨⟨(R Z720 u80 80),(R (R Z5091 u86 86) u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1943,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1943,Z1943⟩,⟨Z2952,Z7391,Z2952,Z2952⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4516 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1281 93),(R Z5267 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2302 45),Z6020,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3279⟩,⟨⟨(R u72 Z284 72),Z4706,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1483 29),(R Z5502 u86 86),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2509 113),Z6536,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3566⟩,⟨⟨Z537,Z4992,Z537,Z537⟩,⟨Z1760,(R (R Z5630 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2719 113),Z6873,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3800⟩,⟨⟨(R u16 Z787 16),Z5133,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1975,(R (R Z5748 u96 96) u120 120),Z1975,Z1975⟩,⟨(R u124 Z3026 124),Z7729,(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R Z4195 u86 86)⟩⟩,⟨⟨⟨Z88,(R Z4548 u96 96),Z88,Z88⟩,⟨Z1353,Z5296,Z1353,Z1353⟩,⟨Z2329,Z6200,Z2329,Z2329⟩,Z3337⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4914,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u29 Z1503 29),(R (R Z5537 u87 87) u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2528 49),Z6612,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3615⟩,⟨⟨Z562,(R (R Z5013 u39 39) u103 103),Z562,Z562⟩,⟨Z1824,Z5665,Z1824,Z1824⟩,⟨(R Z2785 u86 86),Z7224,(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3857⟩,⟨⟨Z900,Z5164,Z900,Z900⟩,⟨(R u109 Z2122 109),(R (R Z5794 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7786,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4607 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1383,(R Z5444 u86 86),Z1383,Z1383⟩,⟨(R u109 Z2362 109),Z6288,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3422⟩,⟨⟨Z475,(R Z4933 u120 120),Z475,Z475⟩,⟨(R u29 Z1557 29),(R Z5571 u87 87),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2577 49),Z6685,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3675⟩,⟨⟨(R Z612 u80 80),Z5041,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u108 Z1855 108),(R Z5698 u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2851,Z7284,Z2851,Z2851⟩,Z3885⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5211 u86 86) u96 96),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z2180,(R (R (R Z5824 u39 39) u103 103) u120 120),Z2180,Z2180⟩,⟨Z3169,Z7845,Z3169,Z3169⟩,(R (R (R Z4338 u39 39) u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4442,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1119 u24 24),Z5246,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z2277 108),Z5960,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3259⟩,⟨⟨(R u65 Z232 65),Z4667,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1447 84),(R (R (R Z5481 u39 39) u86 86) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 Z2467 108),Z6496,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3505⟩,⟨⟨Z508,(R Z4973 u87 87),Z508,Z508⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5607 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2651 u20 20),Z6839,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3758⟩,⟨⟨(R u16 Z729 16),(R (R Z5098 u86 86) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1948,(R (R (R Z5731 u39 39) u96 96) u103 103),Z1948,Z1948⟩,⟨(R u124 Z2973 124),Z7583,(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,Z5279,Z1307,Z1307⟩,⟨(R u45 Z2312 45),Z6092,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3293⟩,⟨⟨Z300,(R Z4719 u120 120),Z300,Z300⟩,⟨(R u93 Z1487 93),(R Z5516 u87 87),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),Z6556,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3575⟩,⟨⟨Z544,(R Z4998 u120 120),Z544,Z544⟩,⟨Z1765,(R Z5643 u120 120),Z1765,Z1765⟩,⟨Z2748,Z6877,Z2748,Z2748⟩,Z3813⟩,⟨⟨(R u16 Z796 16),(R Z5143 u96 96),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z2042,(R Z5757 u120 120),Z2042,Z2042⟩,⟨(R u124 Z3035 124),Z7739,(R u124 Z3035 124),(R u124 Z3035 124)⟩,(R Z4211 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4559 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1357,Z5305,Z1357,Z1357⟩,⟨(R u45 Z2333 45),Z6224,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3353⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4919,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u29 Z1507 29),(R (R Z5547 u87 87) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),Z6656,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩,⟨⟨Z568,(R (R Z5021 u39 39) u103 103),Z568,Z568⟩,⟨Z1831,Z5671,Z1831,Z1831⟩,⟨Z2794,Z7243,Z2794,Z2794⟩,Z3873⟩,⟨⟨(R u84 Z924 84),(R (R (R Z5168 u39 39) u103 103) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z2157 u44 44),Z5800,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7807,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩,(R Z4239 u120 120)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4622 u39 39) u103 103),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1407,(R (R (R (R Z5456 u39 39) u86 86) u96 96) u103 103),Z1407,Z1407⟩,⟨Z2382,Z6366,Z2382,Z2382⟩,Z3454⟩,⟨⟨Z486,(R Z4954 u86 86),Z486,Z486⟩,⟨(R u29 Z1567 29),(R Z5579 u87 87),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2588 49),Z6696,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3707⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5052 u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1871,(R Z5704 u120 120),Z1871,Z1871⟩,⟨(R Z2862 u24 24),Z7323,(R Z2862 u24 24),(R Z2862 u24 24)⟩,(R Z4068 u87 87)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z5216 u86 86),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z2209,(R (R Z5830 u39 39) u103 103),Z2209,Z2209⟩,Z3182,(R Z4346 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4483 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,Z5257,Z1167,Z1167⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5980,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3264⟩,⟨⟨Z257,(R Z4679 u120 120),Z257,Z257⟩,⟨(R u124 Z1455 124),(R (R (R Z5486 u39 39) u86 86) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2485 u80 80),Z6513,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3530⟩,⟨⟨Z512,Z4979,Z512,Z512⟩,⟨Z1723,(R (R Z5617 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6847,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3764⟩,⟨⟨(R Z773 u80 80),(R Z5110 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1960,(R Z5736 u96 96),Z1960,Z1960⟩,⟨Z2991,Z7688,Z2991,Z2991⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4532 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,(R (R Z5285 u39 39) u103 103),Z1316,Z1316⟩,⟨(R u109 Z2316 109),Z6148,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3317⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4904,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1492 93),(R (R (R Z5524 u39 39) u87 87) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2517 113),Z6572,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3585⟩,⟨⟨Z550,(R Z5003 u96 96),Z550,Z550⟩,⟨(R Z1813 u103 103),(R Z5649 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2755,Z7029,Z2755,Z2755⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5149 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5763 u39 39) u103 103),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u124 Z3080 124),Z7758,(R u124 Z3080 124),(R u124 Z3080 124)⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4591 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1362,(R (R (R (R Z5423 u39 39) u86 86) u87 87) u103 103),Z1362,Z1362⟩,⟨(R u45 Z2337 45),Z6244,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3373⟩,⟨⟨(R u65 Z434 65),Z4924,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1532 93),(R Z5558 u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),Z6672,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3645⟩,⟨⟨(R u16 Z576 16),Z5028,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1845,(R (R Z5680 u39 39) u103 103),Z1845,Z1845⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z7257,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩,Z3877⟩,⟨⟨(R Z957 u20 20),Z5178,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z2162 u44 44),(R Z5807 u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7813,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4248⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4631 u39 39) u103 103),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1411,(R (R (R Z5460 u86 86) u96 96) u120 120),Z1411,Z1411⟩,⟨(R u45 Z2394 45),Z6396,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3470⟩,⟨⟨Z492,(R Z4959 u86 86),Z492,Z492⟩,⟨(R u93 Z1592 93),Z5588,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2602 113),Z6708,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3713⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5061,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u109 Z1906 109),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2902 49),Z7365,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4084⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R Z5221 u86 86),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u108 Z2217 108),(R (R Z5837 u39 39) u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3207,(R Z4367 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4403 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5231 u87 87) u120 120),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2235,(R Z5853 u120 120),Z2235,Z2235⟩,Z3233⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R (R Z4642 u39 39) u103 103),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1425,(R Z5468 u86 86),Z1425,Z1425⟩,⟨(R u109 Z2420 109),Z6420,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3491⟩,⟨⟨Z499,(R Z4965 u86 86),Z499,Z499⟩,⟨(R u16 Z1625 16),Z5597,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2615 113),Z6756,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3722⟩,⟨⟨Z716,(R Z5069 u120 120),Z716,Z716⟩,⟨Z1936,(R Z5723 u96 96),Z1936,Z1936⟩,⟨(R u113 Z2933 113),Z7384,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4096⟩⟩,⟨⟨⟨Z35,Z4508,Z35,Z35⟩,⟨(R u29 Z1255 29),(R Z5263 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2297 45),Z6008,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3273⟩,⟨⟨(R u72 Z275 72),(R Z4696 u120 120),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1474 29),(R Z5494 u86 86),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2505 49),Z6528,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3540⟩,⟨⟨Z533,Z4989,Z533,Z533⟩,⟨Z1751,(R (R Z5626 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2708 113),Z6858,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩,⟨⟨(R u16 Z781 16),Z5128,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1972,(R (R Z5743 u96 96) u120 120),Z1972,Z1972⟩,⟨(R Z3020 u60 60),Z7723,(R Z3020 u60 60),(R Z3020 u60 60)⟩,(R (R Z4160 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4540 u96 96) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1330,(R (R Z5291 u39 39) u103 103),Z1330,Z1330⟩,⟨(R u109 Z2325 109),Z6192,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3326⟩,⟨⟨(R u72 Z380 72),Z4911,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1500,(R Z5531 u87 87),Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z6596,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3596⟩,⟨⟨Z559,(R (R Z5008 u96 96) u120 120),Z559,Z559⟩,⟨Z1819,(R (R Z5659 u96 96) u120 120),Z1819,Z1819⟩,⟨(R (R Z2782 u86 86) u120 120),Z7179,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,Z3850⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5160,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z2084 45),(R (R Z5789 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7770,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4599,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1370,(R (R Z5439 u86 86) u120 120),Z1370,Z1370⟩,⟨(R u109 Z2359 109),Z6276,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3403⟩,⟨⟨Z459,Z4930,Z459,Z459⟩,⟨(R u29 Z1554 29),(R (R (R Z5565 u39 39) u87 87) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2558 113),Z6682,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3671⟩,⟨⟨(R u108 Z595 108),(R (R Z5034 u39 39) u103 103),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1850,(R (R Z5686 u39 39) u103 103),Z1850,Z1850⟩,⟨Z2845,Z7268,Z2845,Z2845⟩,Z3882⟩,⟨⟨(R u84 Z972 84),(R Z5189 u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u108 Z2176 108),(R (R Z5821 u39 39) u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7836,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R Z4328 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1116 u24 24),(R (R Z5239 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5868,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3245⟩,⟨⟨(R u65 Z221 65),(R (R Z4648 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1441 84),(R Z5476 u86 86),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2435,Z6440,Z2435,Z2435⟩,Z3500⟩,⟨⟨Z504,(R Z4970 u87 87),Z504,Z504⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5603 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,Z6774,Z2628,Z2628⟩,Z3738⟩,⟨⟨(R Z721 u80 80),(R Z5093 u86 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1945,(R (R (R Z5727 u39 39) u96 96) u103 103),Z1945,Z1945⟩,⟨Z2953,Z7394,Z2953,Z2953⟩,Z4119⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4519 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1286 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2303 45),Z6024,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3280⟩,⟨⟨(R u72 Z286 72),Z4707,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1484 93),(R (R Z5505 u86 86) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6540,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3568⟩,⟨⟨Z539,Z4993,Z539,Z539⟩,⟨Z1761,(R (R Z5631 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2720 113),Z6874,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3801⟩,⟨⟨(R u16 Z789 16),(R Z5139 u96 96),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1976,(R (R Z5749 u96 96) u120 120),Z1976,Z1976⟩,⟨(R u124 Z3030 124),Z7733,(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4550 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1354,Z5298,Z1354,Z1354⟩,⟨(R u45 Z2330 45),Z6212,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3339⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4915,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u29 Z1504 29),(R (R (R Z5538 u87 87) u96 96) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),Z6616,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3617⟩,⟨⟨Z563,Z5014,Z563,Z563⟩,⟨Z1825,Z5666,Z1825,Z1825⟩,⟨(R (R Z2786 u86 86) u120 120),Z7238,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,Z3861⟩,⟨⟨(R Z906 u20 20),(R (R Z5165 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2133,(R (R Z5795 u39 39) u103 103),Z2133,Z2133⟩,⟨(R u124 Z3091 124),Z7789,(R u124 Z3091 124),(R u124 Z3091 124)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4614,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1400,(R (R (R Z5446 u39 39) u86 86) u103 103),Z1400,Z1400⟩,⟨(R u109 Z2363 109),Z6292,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3427⟩,⟨⟨Z478,Z4935,Z478,Z478⟩,⟨(R u29 Z1564 29),(R Z5572 u87 87),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),Z6687,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3677⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5043 u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u108 Z1858 108),Z5700,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2852,Z7285,Z2852,Z2852⟩,Z3886⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z5213 u86 86),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z2182,(R (R Z5826 u39 39) u103 103),Z2182,Z2182⟩,⟨Z3179,Z7846,Z3179,Z3179⟩,(R (R (R Z4339 u39 39) u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4447,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1121 u24 24),Z5249,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5964,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3260⟩,⟨⟨(R u65 Z233 65),Z4668,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R (R Z5482 u39 39) u86 86) u103 103),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u108 Z2472 108),Z6500,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3506⟩,⟨⟨Z509,(R Z4974 u87 87),Z509,Z509⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5609 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6840,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3759⟩,⟨⟨Z750,(R Z5100 u86 86),Z750,Z750⟩,⟨Z1949,(R Z5732 u96 96),Z1949,Z1949⟩,⟨(R u124 Z2983 124),Z7588,(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4524 u39 39) u96 96) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1309,Z5280,Z1309,Z1309⟩,⟨(R u109 Z2313 109),Z6100,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3296 124)⟩,⟨⟨Z314,(R Z4720 u120 120),Z314,Z314⟩,⟨(R u93 Z1488 93),(R (R Z5521 u87 87) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),Z6560,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3581⟩,⟨⟨Z545,Z5000,Z545,Z545⟩,⟨(R Z1788 u39 39),Z5645,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2749,Z6880,Z2749,Z2749⟩,Z3823⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z5144 u96 96) u120 120),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z2044,Z5759,Z2044,Z2044⟩,⟨Z3038,Z7740,Z3038,Z3038⟩,(R Z4212 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4560 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1358,Z5306,Z1358,Z1358⟩,⟨(R u45 Z2334 45),Z6228,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3355⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4920,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u29 Z1508 29),(R (R (R Z5551 u39 39) u87 87) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2549 113),Z6660,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩,⟨⟨(R u16 Z570 16),Z5022,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1834,(R (R Z5672 u39 39) u103 103),Z1834,Z1834⟩,⟨Z2796,Z7248,Z2796,Z2796⟩,Z3874⟩,⟨⟨(R u84 Z925 84),(R (R Z5170 u39 39) u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z2158 u44 44),Z5801,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7808,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4623 u39 39) u103 103),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1408,(R (R Z5457 u86 86) u96 96),Z1408,Z1408⟩,⟨(R u45 Z2383 45),Z6368,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3455⟩,⟨⟨Z488,(R (R Z4955 u86 86) u96 96),Z488,Z488⟩,⟨(R u29 Z1568 29),(R Z5580 u87 87),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2589 49),Z6697,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3708⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5053 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u45 Z1879 45),Z5707,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2864 u24 24),Z7348,(R Z2864 u24 24),(R Z2864 u24 24)⟩,(R Z4079 u96 96)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R Z5217 u86 86),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R Z2210 u44 44),(R (R Z5831 u39 39) u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3183,(R Z4351 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4487,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1169 u24 24),(R Z5259 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5988,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3266⟩,⟨⟨Z266,Z4687,Z266,Z266⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R (R Z5487 u39 39) u86 86) u103 103),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u49 Z2490 49),Z6515,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3531⟩,⟨⟨Z518,(R Z4980 u96 96),Z518,Z518⟩,⟨Z1729,Z5618,Z1729,Z1729⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6848,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3765⟩,⟨⟨(R Z774 u80 80),Z5115,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1961,(R Z5737 u96 96),Z1961,Z1961⟩,⟨Z2997,Z7692,Z2997,Z2997⟩,Z4150⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4534 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1321,(R (R Z5286 u39 39) u103 103),Z1321,Z1321⟩,⟨(R u109 Z2318 109),Z6168,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3318⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4906 u86 86),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1493 93),(R Z5525 u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),Z6580,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩,⟨⟨Z551,(R (R (R Z5004 u39 39) u96 96) u103 103),Z551,Z551⟩,⟨(R Z1814 u103 103),(R Z5654 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2757,Z7033,Z2757,Z2757⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5150,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u72 Z2069 72),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7759,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩,(R (R Z4222 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4592 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1363,(R (R Z5426 u86 86) u87 87),Z1363,Z1363⟩,⟨(R u45 Z2338 45),Z6252,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3375⟩,⟨⟨(R u65 Z441 65),Z4925,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1533 93),(R (R (R Z5559 u39 39) u87 87) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),Z6673,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3649⟩,⟨⟨(R u16 Z577 16),(R (R Z5029 u39 39) u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u108 Z1846 108),(R (R Z5681 u39 39) u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z7259,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩,Z3878⟩,⟨⟨(R Z959 u20 20),(R Z5183 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u108 Z2165 108),Z5809,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7814,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4318 u86 86)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4632 u39 39) u103 103),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1413,(R (R Z5462 u86 86) u96 96),Z1413,Z1413⟩,⟨(R u45 Z2395 45),Z6400,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3471⟩,⟨⟨Z495,(R Z4960 u86 86),Z495,Z495⟩,⟨(R u93 Z1595 93),Z5592,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2604 113),Z6712,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3715⟩,⟨⟨Z671,(R Z5062 u96 96),Z671,Z671⟩,⟨(R Z1920 u103 103),(R Z5718 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2908 49),Z7366,(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z4088⟩,⟨⟨(R u84 Z1035 84),(R Z5222 u87 87),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u108 Z2220 108),Z5841,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3208,(R Z4387 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21745 ok21745)
