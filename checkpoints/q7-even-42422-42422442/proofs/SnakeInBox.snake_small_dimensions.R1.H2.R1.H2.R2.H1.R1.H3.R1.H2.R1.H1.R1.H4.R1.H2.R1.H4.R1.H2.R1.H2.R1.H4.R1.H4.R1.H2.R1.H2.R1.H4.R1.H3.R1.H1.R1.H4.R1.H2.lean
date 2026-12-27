import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s16031 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 139650057355316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308936883) (lf 666609713886167052) (lf 16308936883) (lf 16308936883)) (lf 14832803997) (lf 3473749)) (node (node (lf 94568470126730) (lf 954857684640301100) (lf 94568470126730) (lf 94568470126730)) (node (lf 136902151184565) (lf 1044942872669356080) (lf 136902151184565) (lf 136902151184565)) (lf 15906726091) (lf 16644333688)) (node (node (lf 14832345229) (lf 1130494775062216712) (lf 14832345229) (lf 14832345229)) (lf 4362543153) (lf 69826975260727) (lf 1144019866924638272)) (node (node (lf 7046832137) (lf 6124949611188743929864) (lf 7046832137) (lf 7046832137)) (lf 102762974726248130400632852) (lf 8523849825) (lf 1144013269854748688))) (node (node (node (lf 1409359877) (lf 14227767368) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025331) (lf 1107963581577953294) (lf 134702591025331) (lf 134702591025331)) (lf 106994141370981130044981282) (lf 3195235)) (node (node (lf 26939175837705) (lf 9371909855430677545006) (lf 26939175837705) (lf 26939175837705)) (lf 1564827) (lf 1958123) (lf 1134993975838007326)) (node (node (lf 1573020) (lf 1130533258238197772) (lf 1573020) (lf 1573020)) (lf 125908377182341) (lf 140204310323383) (lf 116561319559252)) (node (node (lf 59926403915789) (lf 6789140484234552836104) (lf 59926403915789) (lf 59926403915789)) (lf 135804250415303) (lf 3457297) (lf 10469769244))) (node (node (node (lf 9597689991) (lf 14362083414) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855654) (lf 9002758795676143108132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15906709733) (lf 95668450738192)) (node (node (lf 99516339626117) (lf 1144019866924875840) (lf 99516339626117) (lf 99516339626117)) (lf 8389107741) (lf 7986913395) (lf 864786790463569966)) (node (node (lf 1026915284114751620) (lf 1130538757541249062) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 57729259970569) (lf 136905641238745) (lf 139648916504672)) (node (node (lf 8707709974640019669132) (lf 882780298319101960) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 66526963769429) (lf 3227943) (lf 95669054717996))) (node (node (node (lf 1006739467) (lf 954848889352650780) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925158) (lf 1044926379994775590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16577798375) (lf 12080930868)) (node (node (lf 963857191810515078) (lf 9371909876321398472788) (lf 963857191810515078) (lf 963857191810515078)) (lf 4228309023) (lf 139104933028053) (lf 100062001127478)) (node (node (lf 2617548809) (lf 1130537660042870852) (lf 2617548809) (lf 2617548809)) (lf 1958087) (lf 8389566573) (lf 12080021520)) (node (node (lf 1071952929991475342) (lf 8781532959386884407304) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1827019) (lf 3391803) (lf 11677564974)))) (node (node (node (node (lf 1335429) (lf 12214599734) (lf 1335429) (lf 1335429)) (node (lf 1482805) (lf 828739301008605196) (lf 1482805) (lf 1482805)) (lf 6510338135) (lf 3424599)) (node (node (lf 9961448974183116652550) (lf 9371909854331165917228) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 499755) (lf 1108004263508508720) (lf 499755) (lf 499755)) (lf 68726792429645) (lf 16913031292)) (node (node (lf 10551960965571011592206) (lf 1130511267736879112) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 106115624304824) (lf 136905775538391) (lf 117660831105096)) (node (node (lf 3154468875) (lf 6051171642093026263048) (lf 3154468875) (lf 3154468875)) (lf 121510330671253) (lf 8523620417) (lf 1144030862041055248))) (node (node (node (lf 10000343173) (lf 16912449608) (lf 10000343173) (lf 10000343173)) (node (lf 134702591025301) (lf 738671705970737172) (lf 134702591025301) (lf 134702591025301)) (lf 1925351) (lf 3482023)) (node (node (lf 1225005488064790536) (lf 9150449851752004452406) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 1400987) (lf 16040911023) (lf 810742501865848876)) (node (node (lf 1368227) (lf 1130494776941264932) (lf 1368227) (lf 1368227)) (lf 1026937276495052932) (lf 9372063017957968363702) (lf 117654187327555)) (node (node (lf 90673421238059478307651596) (lf 8707601867903835865096) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 8191327264458147414166) (lf 3440925) (lf 94568603549726))) (node (node (node (lf 11208351879) (lf 16643981408) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730988573316399126) (lf 1044925280483147812) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16443613413) (lf 13086818320)) (node (node (lf 954862087049461892) (lf 1144031961552699464) (lf 954862087049461892) (lf 954862087049461892)) (lf 16980123837) (lf 16577880243) (lf 1116999921649516590)) (node (node (lf 3691372583) (lf 138004547862576) (lf 3691372583) (lf 3691372583)) (lf 1663115) (lf 1121531563521933528) (lf 1135043453861691459)) (node (node (lf 61026184060943) (lf 1071931485487235080) (lf 61026184060943) (lf 61026184060943)) (lf 136354006221012) (lf 3440941) (lf 11543314476))) (node (node (node (lf 13624500363) (lf 9298023791147809767454) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 8560118003799113007142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040911047) (lf 12886237248)) (node (node (lf 7896026205551422750854) (lf 9372081014206750490710) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8523341855) (lf 136905641074869) (lf 1135007169977540662)) (node (node (lf 7046832167) (lf 1130522267014070342) (lf 7046832167) (lf 7046832167)) (lf 14966907023) (lf 1139548161054572732) (lf 622608)) (node (node (lf 3288719405) (lf 8560181037701221892104) (lf 3288719405) (lf 3288719405)) (lf 2056395) (lf 3375425) (lf 136351119769646)))) (node (node (node (node (lf 1335431) (lf 12885491776) (lf 1335431) (lf 1335431)) (node (lf 31339638464533) (lf 675618012652552206) (lf 31339638464533) (lf 31339638464533)) (lf 8523603999) (lf 3473755)) (node (node (lf 96217938911367) (lf 9372062976718496792620) (lf 96217938911367) (lf 96217938911367)) (node (lf 94905178124558540946620442) (lf 8560262136579375169606) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15906726061) (lf 774708756574732316)) (node (node (lf 10671546511) (lf 1130533257969762312) (lf 10671546511) (lf 10671546511)) (lf 680003) (lf 140204444672183) (lf 116553870311491)) (node (node (lf 15772000427) (lf 7305550239107557474312) (lf 15772000427) (lf 15772000427)) (lf 9003002018649834406036) (lf 8120967233) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 16643981388) (lf 13221601413) (lf 13221601413)) (node (lf 9002857885867424759956) (lf 828744798566744086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1925315) (lf 3391869)) (node (node (lf 7748434236364146507923) (lf 954868679756578880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362575925) (lf 17114718443) (lf 94568939356204)) (node (node (lf 3557138469) (lf 1130533259848810532) (lf 3557138469) (lf 3557138469)) (lf 48933166964805) (lf 8121147509) (lf 1135024762163740739)) (node (node (lf 130303739125925) (lf 7231871349203642138632) (lf 130303739125925) (lf 130303739125925)) (lf 9076798001593970114710) (lf 3359007) (lf 10603790366))) (node (node (node (lf 7305658333200028598407) (lf 139654620758136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015777091751) (lf 1107975676205858852) (lf 105015777091751) (lf 105015777091751)) (lf 16443547813) (lf 139651063988240)) (node (node (lf 47832447049751) (lf 116554675683404) (lf 47832447049751) (lf 47832447049751)) (lf 12684992669) (lf 68727597867061) (lf 1144021519413788718)) (node (node (lf 127005875298439) (lf 891820488761327684) (lf 127005875298439) (lf 127005875298439)) (lf 12249052438445024641036) (lf 1121531562716496056) (lf 1144050657881211000)) (node (node (lf 91276186993368266130636814) (lf 7305739390291907379208) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 614427) (lf 3457327) (lf 11543511084))) (node (node (node (lf 42333143965709) (lf 9298275992726942973982) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524279136309) (lf 7969885243834116915238) (lf 66524279136309) (lf 66524279136309)) (lf 15503777959) (lf 622659)) (node (node (lf 1302683) (lf 9372081032898448162936) (lf 1302683) (lf 1302683)) (lf 17114341567) (lf 9298276040563618513108) (lf 963877535526600768)) (node (node (lf 3825606693) (lf 1130537660177088582) (lf 3825606693) (lf 3825606693)) (lf 14430150867) (lf 8523800687) (lf 16643981328)) (node (node (lf 35737416622097) (lf 9076689871766028861448) (lf 35737416622097) (lf 35737416622097)) (lf 6510321741) (lf 3547567) (lf 105565196386356)))) (node (node (node (node (lf 1597579) (lf 12885688384) (lf 1597579) (lf 1597579)) (node (lf 93091568025198314593337364) (lf 8560036925811680657422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 2089183) (lf 3408225)) (node (node (lf 783713206178758790) (lf 9150449847353957941294) (lf 783713206178758790) (lf 783713206178758790)) (lf 1548443) (lf 139104127590573) (lf 107212987498526)) (node (node (lf 1294492) (lf 738667307118845964) (lf 1294492) (lf 1294492)) (lf 1728707) (lf 140204310421719) (lf 139646433067075)) (node (node (lf 26941055131685) (lf 7969660047360073564168) (lf 26941055131685) (lf 26941055131685)) (lf 103367511432038939215151174) (lf 3514795) (lf 10469572636))) (node (node (node (lf 7231862348606289805445) (lf 14227865684) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 65424767508519) (lf 6789149506826970382372) (lf 65424767508519) (lf 65424767508519)) (lf 8929278100447367282850) (lf 3408255)) (node (node (lf 29139004465157) (lf 9298122889031309770816) (lf 29139004465157) (lf 29139004465157)) (lf 4094074909) (lf 1958125) (lf 1135001675037114412)) (node (node (lf 125905692565637) (lf 137999849750566) (lf 125905692565637) (lf 125905692565637)) (lf 48933166964745) (lf 136905775554745) (lf 136352529055840)) (node (node (lf 846771849111306380) (lf 8707610875103090622472) (lf 846771849111306380) (lf 846771849111306380)) (lf 66526426882133) (lf 3490079) (lf 10603986974))) (node (node (node (lf 9195012228) (lf 954848888547278876) (lf 9195012228) (lf 9195012228)) (node (lf 135801968418967) (lf 7969876235535350530084) (lf 135801968418967) (lf 135801968418967)) (lf 7449944167) (lf 10603749406)) (node (node (lf 118208171532423) (lf 1117010363385823308) (lf 118208171532423) (lf 118208171532423)) (lf 4362592303) (lf 136905641320629) (lf 1144013272338382900)) (node (node (lf 1035927981061849222) (lf 1130522266879852612) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12249124504285601103884) (lf 2089211) (lf 10469212176)) (node (node (lf 96218744414351) (lf 7305793433487435923464) (lf 96218744414351) (lf 96218744414351)) (lf 1810635) (lf 3408183) (lf 98967723868206))) (node (node (node (lf 95118293049477) (lf 783720899605282860) (lf 95118293049477) (lf 95118293049477)) (node (lf 8120705081) (lf 1062950674377408560) (lf 8120705081) (lf 8120705081)) (lf 16712016101) (lf 786467)) (node (node (lf 10478164998020038606868) (lf 1130485978969063432) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12819226783) (lf 2023543) (lf 1116998268757762112)) (node (node (lf 7046897701) (lf 1130534363923857512) (lf 7046897701) (lf 7046897701)) (lf 48933972254741) (lf 1148555360443547838) (lf 1144000075715018768)) (node (node (lf 4362477585) (lf 9002983960264349253640) (lf 4362477585) (lf 4362477585)) (lf 6241820701) (lf 3457357) (lf 117659824472116))))) (node (node (node (node (node (lf 1106053) (lf 105565330604086) (lf 1106053) (lf 1106053)) (node (lf 12282388627) (lf 6125057699778824273932) (lf 12282388627) (lf 12282388627)) (lf 16980353181) (lf 3539285)) (node (node (lf 94568470126724) (lf 94564443062316) (lf 94568470126724) (lf 94568470126724)) (node (lf 105565532897460) (lf 972886377069330480) (lf 105565532897460) (lf 105565532897460)) (lf 15906726059) (lf 16643981379)) (node (node (lf 8117414155484147122316) (lf 85221278351368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11806208975238779568176) (lf 69826975162423) (lf 1144021520621748288)) (node (node (lf 7046897673) (lf 630578717843881992) (lf 7046897673) (lf 7046897673)) (lf 117112149942421) (lf 8523849793) (lf 1144014369366392848))) (node (node (node (lf 4630683653) (lf 14362001480) (lf 4630683653) (lf 4630683653)) (node (lf 103916265447589) (lf 7305793436785970806798) (lf 103916265447589) (lf 103916265447589)) (lf 1892581) (lf 3342691)) (node (node (lf 10035244958226898321416) (lf 954862082686812212) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 2056383) (lf 16040943791) (lf 1144001175226966046)) (node (node (lf 303139) (lf 1130531059349127182) (lf 303139) (lf 303139)) (lf 125358554259650) (lf 140204310192311) (lf 1117009268907638868)) (node (node (lf 90671650296583557193433100) (lf 7231862342004387381256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 119311441649815) (lf 3490065) (lf 136349911810076))) (node (node (node (lf 11208302727) (lf 136353804124246) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855638) (lf 828752495148138532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443580645) (lf 98966985670672)) (node (node (lf 117108525670533) (lf 9298276011418640646208) (lf 117108525670533) (lf 117108525670533)) (lf 12953559221) (lf 16577896691) (lf 107214061240366)) (node (node (lf 1026919682161262724) (lf 138001863180336) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 57730333745161) (lf 136905641238713) (lf 139646433230915)) (node (node (lf 1062952877763625100) (lf 891787497708060680) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 66526963769417) (lf 3326247) (lf 98967589650476))) (node (node (node (lf 9597722763) (lf 9150359766565317345310) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925142) (lf 1062940778772693030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15638257863) (lf 12080144436)) (node (node (lf 963870386419851410) (lf 1135024762163822678) (lf 963870386419851410) (lf 963870386419851410)) (lf 8523341879) (lf 139104933028021) (lf 107214598307894)) (node (node (lf 7046750245) (lf 1107993268392067099) (lf 7046750245) (lf 7046750245)) (lf 1630351) (lf 114852565098911132447113276) (lf 12214255632)) (node (node (lf 1071961176664260750) (lf 9002893888271801679880) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 2056415) (lf 3473723) (lf 116559910174766)))) (node (node (node (node (lf 1597573) (lf 136351656640566) (lf 1597573) (lf 1597573)) (node (lf 31339638579237) (lf 972854491231944716) (lf 31339638579237) (lf 31339638579237)) (lf 8523620447) (lf 3539287)) (node (node (lf 96217938911371) (lf 1116987273641721900) (lf 96217938911371) (lf 96217938911371)) (node (lf 516147) (lf 7969885260326791331908) (lf 516147) (lf 516147)) (lf 68726792233005) (lf 17046986878)) (node (node (lf 10551960982613777399830) (lf 1130512367248523272) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 565315) (lf 136905775538359) (lf 138551552344136)) (node (node (lf 7181033515) (lf 6124958618387998687240) (lf 7181033515) (lf 7181033515)) (lf 134704470204565) (lf 8389599329) (lf 1135043453861691408))) (node (node (node (lf 11074084997) (lf 17046683720) (lf 11074084997) (lf 11074084997)) (node (lf 134702322458773) (lf 747678905225494548) (lf 134702322458773) (lf 134702322458773)) (lf 1990887) (lf 3252619)) (node (node (lf 10134659219) (lf 1144014369366736950) (lf 10134659219) (lf 10134659219)) (lf 2056363) (lf 2089199) (lf 819749701120606252)) (node (node (lf 1400995) (lf 90170355744804) (lf 1400995) (lf 1400995)) (lf 15503909063) (lf 9372063017957968232630) (lf 117660831187030)) (node (node (lf 90673421238057828838834188) (lf 9002749773083725561864) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 9076798002144061571222) (lf 3473693) (lf 95668115193886))) (node (node (node (lf 11208417415) (lf 16912449632) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957927) (lf 1062939679261065252) (lf 101717107957927) (lf 101717107957927)) (lf 15906676933) (lf 136347495456784)) (node (node (lf 7822230220957683957892) (lf 1135043453861691464) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12685058221) (lf 16309182643) (lf 1135002774548742190)) (node (node (lf 88859811120685952352403462) (lf 138005219033136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 59928551710733) (lf 1121531563521933496) (lf 1135043458626453624)) (node (node (lf 25841409253391) (lf 1098953083654111240) (lf 25841409253391) (lf 25841409253391)) (lf 16644776148) (lf 3457325) (lf 11543347244))) (node (node (node (lf 7453250302387237781643) (lf 9150548917749667250206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515577) (lf 8707691956389057855526) (lf 1515577) (lf 1515577)) (lf 16040911015) (lf 12885450816)) (node (node (lf 237595) (lf 1135043453861691488) (lf 237595) (lf 237595)) (lf 12953575607) (lf 139104664461525) (lf 1144014371850010678)) (node (node (lf 3825524745) (lf 1130531063107223622) (lf 3825524745) (lf 3825524745)) (lf 16040648847) (lf 1139548160517701820) (lf 14227767312)) (node (node (lf 35737416622125) (lf 8707754990291166740488) (lf 35737416622125) (lf 35737416622125)) (lf 9224371956932425629850) (lf 3408193) (lf 138550143057966)))) (node (node (node (node (lf 1597575) (lf 12885524544) (lf 1597575) (lf 1597575)) (node (lf 64324987297813) (lf 6125057700878335901710) (lf 64324987297813) (lf 64324987297813)) (lf 1827031) (lf 3539291)) (node (node (lf 10671480967) (lf 7084369475098456277038) (lf 10671480967) (lf 10671480967)) (lf 1564861) (lf 16980484325) (lf 89620667269148)) (node (node (lf 12819095695) (lf 1130534357481406472) (lf 12819095695) (lf 12819095695)) (lf 1614019) (lf 136905775440087) (lf 117653516156995)) (node (node (lf 11745452171) (lf 7969633025762309292040) (lf 11745452171) (lf 11745452171)) (lf 9003002017000365523092) (lf 3326211) (lf 95667980976156))) (node (node (node (lf 11074183301) (lf 16912449612) (lf 11074183301) (lf 11074183301)) (node (lf 9002857884217955877012) (lf 1107967979624464406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1925283) (lf 3416479)) (node (node (lf 1220629) (lf 1116998268757835840) (lf 1220629) (lf 1220629)) (lf 4362575917) (lf 17114718439) (lf 94568939520044)) (node (node (lf 88255274414894044026257412) (lf 1130534359360454692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 57729259987013) (lf 8121147449) (lf 1144031961552699459)) (node (node (lf 130303739125901) (lf 7305658325498614562824) (lf 130303739125901) (lf 130303739125901)) (lf 1777753) (lf 3408159) (lf 10603823134))) (node (node (node (lf 40133315338247) (lf 139654889193596) (lf 40133315338247) (lf 40133315338247)) (node (lf 101717107859607) (lf 8560118002699601379364) (lf 101717107859607) (lf 101717107859607)) (lf 15369543845) (lf 10469531676)) (node (node (lf 118208171532435) (lf 1135023662652096588) (lf 118208171532435) (lf 118208171532435)) (lf 16980091053) (lf 68727329169461) (lf 819754099167117364)) (node (node (lf 819750800901554310) (lf 1130512371275055172) (lf 819750800901554310) (lf 819750800901554310)) (lf 12249124496039062568972) (lf 1024123) (lf 1144052854756982908)) (node (node (lf 91277957943850287122169894) (lf 7969822176946659196936) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 104576584825608356753915930) (lf 3391797) (lf 136350985551916))) (node (node (node (lf 42334217707533) (lf 9372062969021915398174) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524816023607) (lf 8560262118987189125158) (lf 66524816023607) (lf 66524816023607)) (lf 9076870068535266164902) (lf 1597516)) (node (node (lf 1269907) (lf 1130480481410842632) (lf 1269907) (lf 1269907)) (lf 12819292335) (lf 9298276040563618513076) (lf 105564055797824)) (node (node (lf 3288637449) (lf 1130538759688732742) (lf 3288637449) (lf 3288637449)) (lf 16309199059) (lf 115457101795695841518534718) (lf 16912449552)) (node (node (lf 4362477613) (lf 8560262102494514708488) (lf 4362477613) (lf 4362477613)) (lf 8389402717) (lf 3293509) (lf 12080185396)))) (node (node (node (node (lf 1335443) (lf 136352327729216) (lf 1335443) (lf 1335443)) (node (lf 93091568025196665124454420) (lf 828740400520232974) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1826975) (lf 3473761)) (node (node (lf 9346855575561) (lf 9298023799943902789678) (lf 9346855575561) (lf 9346855575561)) (lf 2056381) (lf 1135037413930598572) (lf 954849988058832926)) (node (node (lf 12886196380) (lf 1130493675819008012) (lf 12886196380) (lf 12886196380)) (lf 1613893) (lf 140204310421687) (lf 963886874261880899)) (node (node (lf 26941055082509) (lf 7231799291609604079624) (lf 26941055082509) (lf 26941055082509)) (lf 103366625961301253300994070) (lf 3547567) (lf 10469605404))) (node (node (node (lf 1105927) (lf 136353669906516) (lf 1105927) (lf 1105927)) (node (lf 65424767508503) (lf 7969741127546529169444) (lf 65424767508503) (lf 65424767508503)) (lf 7047258181) (lf 3506559)) (node (node (lf 46732801187861) (lf 9371909865326282195008) (lf 46732801187861) (lf 46732801187861)) (lf 8389107765) (lf 1958121) (lf 1144008874291871788)) (node (node (lf 125906229436549) (lf 1130511269750145062) (lf 125906229436549) (lf 125906229436549)) (lf 57729259986953) (lf 136905775456473) (lf 138549404860512)) (node (node (lf 1062952877763674276) (lf 8781397851398063046664) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 53332287348809) (lf 3522847) (lf 136350046027806))) (node (node (node (lf 9195012228) (lf 85768350040092) (lf 9195012228) (lf 9195012228)) (node (lf 105015642742935) (lf 7969885242734605287460) (lf 105015642742935) (lf 105015642742935)) (lf 7986815079) (lf 11544059948)) (node (node (lf 118209782210711) (lf 1135024762163740748) (lf 118209782210711) (lf 118209782210711)) (lf 4362592287) (lf 139104664576213) (lf 1144013269854871604)) (node (node (lf 8486322024707295297670) (lf 1130531062973005892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1663175) (lf 2056435) (lf 10603446288)) (node (node (lf 131403384938639) (lf 7969876220142187741192) (lf 131403384938639) (lf 131403384938639)) (lf 2056413) (lf 3424567) (lf 100067235512366))) (node (node (node (lf 774704907278172292) (lf 864785692898099244) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106115288719541) (lf 1107986671322202160) (lf 106115288719541) (lf 106115288719541)) (lf 136355080093924) (lf 1335392)) (node (node (lf 10478164998020038606860) (lf 738675560167014408) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 17114325167) (lf 69827109511255) (lf 1116999922857476160)) (node (node (lf 7046733833) (lf 1130537662458789992) (lf 7046733833) (lf 7046733833)) (lf 64327135043605) (lf 1148555359906676926) (lf 783720896249823248)) (node (node (lf 3691421747) (lf 9076770936559321677832) (lf 3691421747) (lf 3691421747)) (lf 8389369933) (lf 3490125) (lf 12080382004))))) (node (node (node (node (node (lf 1138821) (lf 12214435894) (lf 1138821) (lf 1138821)) (node (lf 16308953267) (lf 738667307924226060) (lf 16308953267) (lf 16308953267)) (lf 138553297895580) (lf 3359063)) (node (node (lf 1171471) (lf 963864884700430380) (lf 1171471) (lf 1171471)) (node (lf 136351858475188) (lf 1044943972181000240) (lf 136351858475188) (lf 136351858475188)) (lf 9224444023324234301610) (lf 16912769148)) (node (node (lf 1302559) (lf 137997836484616) (lf 1302559) (lf 1302559)) (lf 12953575609) (lf 69826975031351) (lf 13086851144)) (node (node (lf 1400875) (lf 7969624018563054534664) (lf 1400875) (lf 1400875)) (lf 134704738771141) (lf 8523817057) (lf 1135012667535654928))) (node (node (node (lf 4630814725) (lf 786504) (lf 4630814725) (lf 4630814725)) (node (lf 101716973625493) (lf 8560172033800502018062) (lf 101716973625493) (lf 101716973625493)) (lf 1876163) (lf 3309929)) (node (node (lf 1224988445433233416) (lf 963869282746941492) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1466539) (lf 17114718439) (lf 1144021518340046878)) (node (node (lf 319523) (lf 1130531059885998102) (lf 319523) (lf 319523)) (lf 116561454579844) (lf 135805189939383) (lf 1135023662652096579)) (node (node (lf 90673421238059478307651620) (lf 7305649318299359805448) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 118211661586583) (lf 3375389) (lf 138548935098396))) (node (node (node (lf 13355786375) (lf 138552827412566) (lf 13355786375) (lf 13355786375)) (node (lf 93696104703966975552176150) (lf 882795691481890852) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15638241477) (lf 100066497314832)) (node (node (lf 117110136348821) (lf 9372062987713613070400) (lf 117110136348821) (lf 117110136348821)) (lf 12953559213) (lf 16443662547) (lf 95668451147822)) (node (node (lf 8412526040113556504708) (lf 138001997414448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1663051) (lf 136905641107641) (lf 139651063988320)) (node (node (lf 61026184060971) (lf 972852292208689160) (lf 61026184060971) (lf 61026184060971)) (lf 136903762043093) (lf 3375405) (lf 100067101294636))) (node (node (node (lf 11476770955) (lf 9150395795362336374814) (lf 11476770955) (lf 11476770955)) (node (lf 9076626847213796245654) (lf 1098969576328527910) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15638257831) (lf 12215148598)) (node (node (lf 963870385950048390) (lf 1144031961552781398) (lf 963870385950048390) (lf 963870385950048390)) (lf 4228243487) (lf 136905641205973) (lf 1116999922186387510)) (node (node (lf 3825606695) (lf 1130538759554515012) (lf 3825606695) (lf 3825606695)) (lf 1958031) (lf 1139548161054703836) (lf 12885426192)) (node (node (lf 1071961176664227982) (lf 9076680864566774104072) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1728715) (lf 3506491) (lf 117659421818926)))) (node (node (node (node (lf 1138823) (lf 138550679928886) (lf 1138823) (lf 1138823)) (node (lf 31339638579221) (lf 9076770938758344933388) (lf 31339638579221) (lf 31339638579221)) (lf 6510338079) (lf 3359067)) (node (node (lf 10671480971) (lf 1144008871808598060) (lf 10671480971) (lf 10671480971)) (node (lf 516139) (lf 8560181070686570725444) (lf 516139) (lf 516139)) (lf 13429788191944845590572) (lf 17046683715)) (node (node (lf 10551960982613777399822) (lf 1130522262853320712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 581699) (lf 140204444672231) (lf 139651063988296)) (node (node (lf 11745468587) (lf 639585917098639368) (lf 11745468587) (lf 11745468587)) (lf 9003002018649834406084) (lf 8389599297) (lf 1144050653250650128))) (node (node (node (lf 10000375941) (lf 14227767372) (lf 10000375941) (lf 10000375941)) (node (lf 6936804533563976614036) (lf 738672805482364950) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1892547) (lf 3449251)) (node (node (lf 12013707411) (lf 9298276005921082507318) (lf 12013707411) (lf 12013707411)) (lf 2056347) (lf 17114718383) (lf 864785697394393132)) (node (node (lf 1466531) (lf 137999715532836) (lf 1466531) (lf 1466531)) (lf 14430036103) (lf 9372063017957162926262) (lf 1117010363385823299)) (node (node (lf 90673421238059478307602444) (lf 747672308155727880) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 9076770979996205891734) (lf 3490077) (lf 98966650126366))) (node (node (node (lf 13355901063) (lf 17046683744) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957911) (lf 1071946878650023972) (lf 101717107957911) (lf 101717107957911)) (lf 15906676901) (lf 138551552344080)) (node (node (lf 954862087519248516) (lf 1144050653250650184) (lf 954862087519248516) (lf 954862087519248516)) (lf 12685058205) (lf 9224480056519836713138) (lf 1135014320159031342)) (node (node (lf 127005875364007) (lf 1130511270958104632) (lf 127005875364007) (lf 127005875364007)) (lf 59928551661581) (lf 1121531563521802424) (lf 1144050655733727352)) (node (node (lf 61026049810471) (lf 1107960283043069960) (lf 61026049810471) (lf 61026049810471)) (lf 761931) (lf 3506477) (lf 116559775957036))) (node (node (node (lf 1155085) (lf 9371909846634584522782) (lf 1155085) (lf 1155085)) (node (lf 35737953558581) (lf 7305793449980110340134) (lf 35737953558581) (lf 35737953558581)) (lf 16577781959) (lf 589891)) (node (node (lf 253979) (lf 1144050653250650208) (lf 253979) (lf 253979)) (lf 12953575599) (lf 139104664461493) (lf 954868679756505152)) (node (node (lf 7046897703) (lf 1130533262130511942) (lf 7046897703) (lf 7046897703)) (lf 1071978770662473870) (lf 9335178535360133824700) (lf 14362001424)) (node (node (lf 26941189365777) (lf 8781541966586139164680) (lf 26941189365777) (lf 26941189365777)) (lf 1810525) (lf 3473729) (lf 139649654702126)))) (node (node (node (node (lf 1204363) (lf 116561118134336) (lf 1204363) (lf 1204363)) (node (lf 93089501971846011145191444) (lf 738668407435853838) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 17114587351) (lf 3318163)) (node (node (lf 11745222791) (lf 819750796135940142) (lf 11745222791) (lf 11745222791)) (lf 1548467) (lf 15906676909) (lf 107212853313564)) (node (node (lf 8191210140077751713934) (lf 1130537656016338952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1630403) (lf 136905775440055) (lf 6443073603)) (node (node (lf 15772016811) (lf 8559928836122088685576) (lf 15772016811) (lf 15772016811)) (lf 1761367) (lf 3350935) (lf 98966515908636))) (node (node (node (lf 13221666949) (lf 17046683724) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 9076770944255903072278) (lf 1499191) (lf 1499191)) (lf 1990851) (lf 3473789)) (node (node (lf 29139004465171) (lf 1144019866924712000) (lf 29139004465171) (lf 29139004465171)) (lf 4362575901) (lf 17114718383) (lf 94564442988588)) (node (node (lf 99517413499013) (lf 1130538757407031332) (lf 99517413499013) (lf 99517413499013)) (lf 40136939708425) (lf 66528440295513) (lf 136350381572192)) (node (node (lf 130304812884133) (lf 7969741112153366380552) (lf 130304812884133) (lf 130304812884133)) (lf 53332287348821) (lf 3440927) (lf 116558836432926))) (node (node (node (lf 4899086345) (lf 774704904257503260) (lf 4899086345) (lf 4899086345)) (node (lf 135802102669479) (lf 8707691955289546227748) (lf 135802102669479) (lf 135802102669479)) (lf 9003074085041038983332) (lf 13087506460)) (node (node (lf 118209782145171) (lf 1144030862041055308) (lf 118209782145171) (lf 118209782145171)) (lf 16980091037) (lf 139104933028083) (lf 98966986031156)) (node (node (lf 1035927981531652258) (lf 972885282054144068) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 12249124504285601153036) (lf 1040507) (lf 1144052852273938499)) (node (node (lf 91277957880799342247591950) (lf 8560117987306438590472) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 1827037) (lf 3424565) (lf 138550008840236))) (node (node (node (lf 42334217805837) (lf 9372080983420424912926) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362543157) (lf 882806686598234160) (lf 4362543157) (lf 4362543157)) (lf 13282196222757368004680) (lf 14227767363)) (node (node (lf 1269899) (lf 1130481580922486792) (lf 1269899) (lf 1269899)) (lf 12819292319) (lf 9150688575524852891828) (lf 105559559266368)) (node (node (lf 7046832165) (lf 1130531064315183192) (lf 7046832165) (lf 7046832165)) (lf 16309215443) (lf 1148555360443678942) (lf 17046683664)) (node (node (lf 3288702993) (lf 8707836055084459556872) (lf 3288702993) (lf 3288702993)) (lf 6510321693) (lf 3375437) (lf 12080218164)))) (node (node (node (node (lf 1597587) (lf 138551351017536) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593222676) (lf 972855590743572494) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 17114587295) (lf 3490145)) (node (node (lf 26939175854093) (lf 9371810776238875213870) (lf 26939175854093) (lf 26939175854093)) (lf 1564851) (lf 1957999) (lf 107212987695134)) (node (node (lf 12886196380) (lf 137998104920076) (lf 12886196380) (lf 12886196380)) (lf 46734412161093) (lf 135805995245751) (lf 963886881576763476)) (node (node (lf 59926672416805) (lf 7305586267904576503816) (lf 59926672416805) (lf 59926672416805)) (lf 103367511432038939215151126) (lf 3244303) (lf 116558702215196))) (node (node (node (lf 2617319431) (lf 138552693194836) (lf 2617319431) (lf 2617319431)) (node (lf 65424633159703) (lf 8560036937906308562980) (lf 65424633159703) (lf 65424633159703)) (lf 7315693637) (lf 1335312)) (node (node (lf 99516339626131) (lf 1116998268757999680) (lf 99516339626131) (lf 99516339626131)) (lf 4094009373) (lf 1941737) (lf 1144008871808360492)) (node (node (lf 810742502000967812) (lf 1130512369261789222) (lf 810742502000967812) (lf 810742502000967812)) (lf 57730333745221) (lf 136905775456441) (lf 138546787385411)) (node (node (lf 1062944631225090188) (lf 9002758780282980319240) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 66526963769431) (lf 3326245) (lf 138549069316126))) (node (node (node (lf 1122438) (lf 1134992876326453276) (lf 1122438) (lf 1122438)) (node (lf 135801968320663) (lf 8560262117887677497380) (lf 135801968320663) (lf 135801968320663)) (lf 7047274535) (lf 13087637548)) (node (node (lf 118209782145159) (lf 1144031961552699468) (lf 118209782145159) (lf 118209782145159)) (lf 8523358271) (lf 139104664576181) (lf 864791188510081078)) (node (node (lf 3288653861) (lf 1130533261996294212) (lf 3288653861) (lf 3288653861)) (lf 1958091) (lf 2056427) (lf 11543085072)) (node (node (lf 855780147877691534) (lf 8560172030501967134728) (lf 855780147877691534) (lf 855780147877691534)) (lf 1810587) (lf 3522871) (lf 105564793733166))) (node (node (node (lf 85771370446980) (lf 9150449846254446313516) (lf 85771370446980) (lf 85771370446980)) (node (lf 136901614297269) (lf 891820483057057840) (lf 136901614297269) (lf 136901614297269)) (lf 7449976939) (lf 786499)) (node (node (lf 85837127663780156267462668) (lf 1130493675550572552) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 17114325151) (lf 69827109511223) (lf 1135012667535679552)) (node (node (lf 3825606665) (lf 1130538761970434152) (lf 3825606665) (lf 3825606665)) (lf 102762974726248130400632900) (lf 9408965512754617893054) (lf 864785690750451728)) (node (node (lf 12282405043) (lf 7969633027961332547596) (lf 12282405043) (lf 12282405043)) (lf 6241755165) (lf 3391829) (lf 136351522422836))))) (node (node (node (node (node (lf 1204357) (lf 116560447045686) (lf 1204357) (lf 1204357)) (node (lf 8929043885775664726162) (lf 747674507178983436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1826911) (lf 3408215)) (node (node (lf 25840603766799) (lf 9150548925446248644652) (lf 25840603766799) (lf 25840603766799)) (node (lf 136352328261814) (lf 1044953867785797680) (lf 136352328261814) (lf 136352328261814)) (lf 1941613) (lf 16912449603)) (node (node (lf 10551816850382935736334) (lf 1130504670667014152) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12953559225) (lf 140204444672243) (lf 116561319460936)) (node (node (lf 3154485291) (lf 8559919828922833928200) (lf 3154485291) (lf 3154485291)) (lf 134704738771093) (lf 8523817025) (lf 1144019866924613648))) (node (node (node (lf 9463472261) (lf 16643981384) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025317) (lf 8560181040999756775438) (lf 134702591025317) (lf 134702591025317)) (lf 1876131) (lf 3342701)) (node (node (lf 1225005488064806924) (lf 9150548929844295155764) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 2056371) (lf 1958119) (lf 783720904101576748)) (node (node (lf 1351843) (lf 747687708499165220) (lf 1351843) (lf 1351843)) (lf 125357547602052) (lf 9372063017957968363734) (lf 1144030862041055299)) (node (node (lf 90673421184014633310388236) (lf 7969732104954111623176) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 9076798002144061571270) (lf 3391773) (lf 139648446742556))) (node (node (node (lf 10134610055) (lf 139652339056726) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407757334) (lf 972867685371478052) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638241445) (lf 105557613084688)) (node (node (lf 954862087519248530) (lf 9372081002112122585152) (lf 954862087519248530) (lf 954862087519248530)) (lf 12953559197) (lf 16443662515) (lf 95663954616366)) (node (node (lf 1368103) (lf 138004279394352) (lf 1368103) (lf 1368103)) (lf 1925323) (lf 136904835801273) (lf 1135043456478969976)) (node (node (lf 26941189316623) (lf 1044909887320358920) (lf 26941189316623) (lf 26941189316623)) (lf 14564376788) (lf 3391789) (lf 105564659515436))) (node (node (node (lf 11476787339) (lf 9150449838557864919070) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 1107976775717486630) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577847527) (lf 12214362166)) (node (node (lf 963870386419851398) (lf 9372062999808240975958) (lf 963870386419851398) (lf 963870386419851398)) (lf 8523341871) (lf 136905641205941) (lf 1135007172595253302)) (node (node (lf 3288653833) (lf 972886381565771846) (lf 3288653833) (lf 3288653833)) (lf 13624729743) (lf 1139548161054703804) (lf 589840)) (node (node (lf 8781505959233624260750) (lf 7969885227341442498568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 2056403) (lf 3350935) (lf 11677728814)))) (node (node (node (node (lf 1204359) (lf 139650191573046) (lf 1204359) (lf 1204359)) (node (lf 29140480991253) (lf 666610813397794830) (lf 29140480991253) (lf 29140480991253)) (lf 6376054815) (lf 3391835)) (node (node (lf 11745222795) (lf 9298276000423524368428) (lf 11745222795) (lf 11745222795)) (node (lf 417835) (lf 8560262135479863541828) (lf 417835) (lf 417835)) (lf 16980484331) (lf 17047249022)) (node (node (lf 86441664369572064459407374) (lf 1130531058946473992) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 614467) (lf 140204444672215) (lf 116553870311459)) (node (node (lf 11611234443) (lf 7231763262812585050120) (lf 11611234443) (lf 11611234443)) (lf 8117540287063797563540) (lf 8389402689) (lf 1144052852273938448))) (node (node (node (lf 11074117765) (lf 786508) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424759972) (lf 747680004737122326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1892515) (lf 3219847)) (node (node (lf 12013723795) (lf 9372062982216054931510) (lf 12013723795) (lf 12013723795)) (lf 9224227824150015983770) (lf 1958063) (lf 107213927022636)) (node (node (lf 1351717) (lf 1130531060825522212) (lf 1351717) (lf 1351717)) (lf 1035945575395639430) (lf 9372058511608756486326) (lf 1117010368419266646)) (node (node (lf 95119232770189) (lf 6789149491433807593480) (lf 95119232770189) (lf 95119232770189)) (lf 9076798002144061472918) (lf 3522845) (lf 105563719991326))) (node (node (node (lf 13356032135) (lf 138555109113976) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669491) (lf 1098968476816900132) (lf 135802102669491) (lf 135802102669491)) (lf 16443547845) (lf 139646432993296)) (node (node (lf 1237015) (lf 1144052852273938504) (lf 1237015) (lf 1237015)) (lf 16980091061) (lf 2007157) (lf 1144009973803499566)) (node (node (lf 127005338427527) (lf 1130531062167699512) (lf 127005338427527) (lf 127005338427527)) (lf 12249124504285601153092) (lf 9187586568371679461560) (lf 1144050653250650179)) (node (node (lf 61026049777679) (lf 7231952413996934955016) (lf 61026049777679) (lf 61026049777679)) (lf 778315) (lf 3359023) (lf 117659287601196))) (node (node (node (lf 24740957921293) (lf 1144001175227203614) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655861) (lf 7969876236634862157862) (lf 3825655861) (lf 3825655861)) (lf 16577781927) (lf 1597512)) (node (node (lf 1286299) (lf 1144052852273938528) (lf 1286299) (lf 1286299)) (lf 12953575583) (lf 139104664330421) (lf 963875879145463872)) (node (node (lf 7046750217) (lf 1130534361642156102) (lf 7046750217) (lf 7046750217)) (lf 5839167571) (lf 2089087) (lf 786448)) (node (node (lf 3288719377) (lf 9002902895471056437256) (lf 3288719377) (lf 3288719377)) (lf 6510321749) (lf 3522881) (lf 100067638165556)))) (node (node (node (node (lf 1335435) (lf 117660629778496) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337380) (lf 747675606690611214) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14967038111) (lf 3375457)) (node (node (lf 11745353871) (lf 9371765740242601426990) (lf 11745353871) (lf 11745353871)) (lf 1548459) (lf 16980484269) (lf 864777994370547742)) (node (node (lf 12953313437) (lf 1130538755527983112) (lf 12953313437) (lf 12953313437)) (lf 1663171) (lf 136905775308983) (lf 136347495530563)) (node (node (lf 8633859947400709554314) (lf 666607514862911496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 65426915254295) (lf 3449251) (lf 105563585773596))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (node (lf 31339772698647) (lf 747687701318516772) (lf 31339772698647) (lf 31339772698647)) (lf 1990819) (lf 3383707)) (node (node (lf 46732801122323) (lf 963875879816708160) (lf 46732801122323) (lf 46732801122323)) (lf 4094074925) (lf 16040960233) (lf 1116987276527599660)) (node (node (lf 125906229502117) (lf 91269867372582) (lf 125906229502117) (lf 125906229502117)) (lf 57730333745223) (lf 136905775554793) (lf 136347495694403)) (node (node (lf 130303739076749) (lf 8560036922513145774088) (lf 130303739076749) (lf 130303739076749)) (lf 48934106603593) (lf 3473695) (lf 117658348077086))) (node (node (node (lf 9195012228) (lf 9150359765465805717532) (lf 9195012228) (lf 9195012228)) (node (lf 100617327796375) (lf 7305793448880598712356) (lf 100617327796375) (lf 100617327796375)) (lf 1892455) (lf 10940039198)) (node (node (lf 100615985488007) (lf 117654187327564) (lf 100615985488007) (lf 100615985488007)) (lf 4362592311) (lf 136905641320661) (lf 1135006073083625524)) (node (node (lf 1035923583015338118) (lf 972885279906660420) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 100344827939107644646129676) (lf 2072827) (lf 1144052856904466556)) (node (node (lf 91277957943850287122137102) (lf 8707691939896383438856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1810643) (lf 3359031) (lf 139649520484396))) (node (node (node (lf 95118293049483) (lf 7084333445201925619756) (lf 95118293049483) (lf 95118293049483)) (node (lf 66524816023605) (lf 1044936275599491120) (lf 66524816023605) (lf 66524816023605)) (lf 16712016103) (lf 14362001475)) (node (node (lf 1286173) (lf 1130484879457419272) (lf 1286173) (lf 1286173)) (lf 17114325175) (lf 9298262528114529304756) (lf 107215269396544)) (node (node (lf 3825508361) (lf 1130533264412213352) (lf 3825508361) (lf 3825508361)) (lf 14430134419) (lf 1148555360443678910) (lf 85767007469584)) (node (node (lf 35737416605713) (lf 8781623031379431981064) (lf 35737416605713) (lf 35737416605713)) (lf 6241820749) (lf 3391821) (lf 116560312827956)))) (node (node (node (node (lf 7158066364012550996100) (lf 139650862661696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716973740197) (lf 1044913185855242254) (lf 101716973740197) (lf 101716973740197)) (lf 1585320401457348696) (lf 3514795)) (node (node (lf 26939175854089) (lf 9150548926545760272430) (lf 26939175854089) (lf 26939175854089)) (lf 1564843) (lf 17114718443) (lf 1116979577060089886)) (node (node (lf 1573022) (lf 1130531059214909452) (lf 1573022) (lf 1573022)) (lf 97926681115941660810297348) (lf 140204310323415) (lf 116554675683395)) (node (node (lf 59926672416781) (lf 738665108900970504) (lf 59926672416781) (lf 59926672416781)) (lf 103367511432038389123694614) (lf 3408145) (lf 117658213859356))) (node (node (node (lf 1543626759) (lf 139652204838996) (lf 1543626759) (lf 1543626759)) (node (lf 93694038668630720082395158) (lf 8707610890496253411364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7852564549) (lf 94568939094032)) (node (node (lf 117108525670547) (lf 1135012667535917120) (lf 117108525670547) (lf 117108525670547)) (lf 8389107757) (lf 15973843176) (lf 1144021519279570988)) (node (node (lf 1026919682631049378) (lf 1130531060959739942) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 48933166948361) (lf 136905775325369) (lf 138551552344160)) (node (node (lf 1062952877763674252) (lf 828737101985349640) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 53332287332425) (lf 3211559) (lf 139648580960286))) (node (node (node (lf 1122436) (lf 1144000075715411996) (lf 1122436) (lf 1122436)) (node (lf 7010591510958326464662) (lf 828753594659766310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040927463) (lf 11678277678)) (node (node (lf 819742003734659206) (lf 1144050653250650188) (lf 819742003734659206) (lf 819742003734659206)) (lf 4228309039) (lf 139104933028069) (lf 100066497658934)) (node (node (lf 3825524773) (lf 1130534361507938372) (lf 3825524773) (lf 3825524773)) (lf 1827015) (lf 2072701) (lf 11677319184)) (node (node (lf 1071961176664260774) (lf 8707745983091911983112) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1827027) (lf 3359035) (lf 11677532206))) (node (node (node (lf 94567463469188) (lf 9371810775139363586092) (lf 94567463469188) (lf 94567463469188)) (node (lf 136902151184567) (lf 972885277557686320) (lf 136902151184567) (lf 136902151184567)) (lf 16040960235) (lf 1597536)) (node (node (lf 10537312397) (lf 747682759421771784) (lf 10537312397) (lf 10537312397)) (lf 1581121) (lf 66528440148023) (lf 1135014321366990912)) (node (node (lf 7046897713) (lf 6051162634893771505672) (lf 7046897713) (lf 7046897713)) (lf 102762089264516544363790356) (lf 8523849849) (lf 864786790262095888)) (node (node (lf 12148170899) (lf 6051198665889813790732) (lf 12148170899) (lf 12148170899)) (lf 16980353237) (lf 3424597) (lf 138550545711156))))))
set_option maxRecDepth 524288 in
private def p16031 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6b25a4c44d027d2d1e228844d0ad92d1624583fb02652d0e16a8aaa968317542e44b3f895a144259ec4e30ad12cee24a849108712ce62ed85b4966f11ac0aa4b3582c22982599c5af0c052cc60dc844d02852cbe1b883a8965b05241204b2b8092007a594c49715552c9e26284f4964b0a7c0dd4b2386a217e42d54b21806604f258fc073010e07b458ec10d1637029c554c5a10b6d13c627a84f103fa2aa258cc45315dd076e02481da962f177c2e281a8962b114409f4b1388a600dc0a04b11805e0502263c4c7040d2c3e20c85788c1b114c3064b09832e0aba306c03706510da61aa85f90c190d9e1b3836895db11440a14aeb86e22baa570c465088e2b2e072815702862a6c0a04a5383d61d72308c413074d120e015805683b7076c30840658906019251ec2eb061118de2e585e08c67065421c438b87160ca2316c41b0229019603281968c5303dc0904623872e294230fc41b05ea045230ec4610a7a11ea309c61314a628e40b48a4288d311a4197432788960c9a309c6131492059451e461382da05fc51b461188d6055a307c471065d17c61898b088b3f0af42cf45bd808e16f218fc313063d158e2a28aec8a47155c29140f981d603e2083c0ed020d0436076810c8267154c2b14123824604ca07dc0eb01f503f607580fc821f03b4087410b81da042a084c0ed0211052e092814a8ae715542b945dd8be217722ddc5f10b7516be2f885ae8bf7187c30e45e78c3e17ea000c5e7000117e631485f88b4318a42d045d58c5a17522f1c6330bc5164e31985928bef18cc2fb45e58c6e17922ebc6370bad1086311842087a7184c1e9460d8c220f4a2f2c60d07a5178e30783d28523179414845e18bc60a422c9c5e1052100062c9800086e7156c1b94ac18ab22b82558c04b15951656026859483b301240ec40b181e602c2266c55b0999065e09581968aeb15642ba45798ab215e20abc12902ad05560948154820703bc0814145824e05120a1c127028504fe093813e8283049c0a0432586260c92242c55d090915a62ab85688acf155c2b345658aae1592197c315065d081e0968206827b049c09e411581e204522b6c5570ad90c9e189832686470c4c191425d809609721d2c419074911d6025847489d70bdc27540838ab2020a2f9c04f15610ebe1898ac084cf0a9414f82608387007c21681568047008c1d785f2837b06f414b81c28113018404440238046099a55fc44b15dd2a6e1798a9a8b5b16b4148861f0bc9170e2f385c28497092c157425d8252097455f4b0d87ca0ec2585c12904aa11bc0aa4159825205622fec6190b4f18cc2fe4267861610ec13343898b4e0c0a1c1c38907052aa616782ae896b04a41298aa882b311bc0ac41b383660aba1d2c4b507490da61b483ea961300d41934b078a2e2c02582c3bf10752c0e20c8a9c8bbf18dc2ef8290960304a45544aff8a2e099257ec38707952bee014805695f30b140dc4af78a2e0eb257ac3e507c20e9a579c02700ad2bc61f283a695df0c4c018832695db08a41c384f495d7104c1f5462f8a0e10e2310c62f0c4210820acc25502b118962d185b28c2b0654157447588ca2b2a1d7c6150c4a11d21d6c3ad07be0eba1bcc37107550c7e261844f0871099e1bc831e84cb099414e826695d3110c2a0847a95cf009c2964ae58886150c23d462b8056011402d459d8c561672571c0070006037a554c04f15512b8620c84ab0ae92ace17d8ab295bf0f6c1ea82f70af1039e0138057001a01fa071c0e7001e038a288c51115912b76093802f0279172e31485ca87070e0c1f5485b80e6216a56dc0c504612b6603180988a5b018c03f452b8a5610ac296435985da0d622edc62d0bb513ee27f84fb101d063e0dd81c3031e01f256bc06300f90dce1b984cc95ab04ac0c7801e95a7004421c4ad183fa0aba567c12908d610e22ffc18d03b9165e31685fe898b156c26283ea8af7063403380988a4713bc2b44083883a0bf42bd40818102001404144eb8ab210542918578879b13ac26d843886b306340f1435386a60f341ac456b8ab20bc42bd439d873a03362cb85b4818f155c2b4856b0986112421c405f818e001c066405d80be000c02e4acd8ab2141c2bc83df09990e9617d83a4959704a45654595862a1652565c25302b12b2617b8576958f04a42388156958b04a4232815683b3019c0ec80988afb0b1c08c4205840a0aba072c12902b102ae05580e4874b15642be432986260ca21afc35b06be0e941f54ac188a600dc19345bd8222037c00a809882a704a40a9459587460cba07ac5950b7901ae07a806a956f0d8c56045b1956e16c2561c5590af52b061b081e2957f11bc0ac415b8252056a55ec0af01bd2aee05580de9573025c0f14ab78c6e185a55ac0c3017e007a559c559083212d42bd4ab1825211c40ad4aaf954a1efa556c48703492aae2ab856a955311c40ac46058c6e1812553c5a30c31182630c85c78c66171a2cbc5970c112a9608b87a69547175431685a88aef15642bb4aa1831a077a54fc12b025a0aba2d3c5eb0b4718cc2d345998b32168a2e9c6330ba52a7618b831907d52a6e0fe8a99831a0b2c15745ef83f6090a2cdc59b0bdd174631485d08b9f18dc2e74a9786e20e42318c6330c612a5631b85b0952718ec2dcc61f0b71167e075806f01f6029c2d386330b3d) (ReplayFast.packedGroup 6 0x912020c0410086077220ec55716fe020c20e846717a509e613c8818978f0bd408f4b25813626fa0dbc1b70205287659283088c1b051c5e38a1d0c192fbe2ab82cb174206ec1ee82270ad92876176892703660464176827b17de2fc42358a1c8367155c165840316c22d0c11482210366040a5edc2cb043e2ffa567c99f02c626b2306cbc704f6051c1658497159e2d0c2b38bdb02321374113812b032206f40c780270016000c21c8c01094e054c4c6846117c21f9c0f78c07139230344e643298652183401881b897b70b2c5ed8566981f0bb41844be9859604d45f44c0d8ae222aa5fac4e316c204625e3c2cb178e2fce1778308978f051c5ea8118974712cc5b44acf859613b424c8566931b125c25f4147978e051c176846f85f2047a160c2c10c5d05560be818102ce29a20a3cbf3178e0c145e382eb08de051c0aa8b4d1746119417582ef0fce2fd40f7898c88df2f1c1758809178e0bbc2378acf0fce07bc5fa8a1697fb0dd428484d904012ece59d8bb308712b3e0a487e688df1f9c2378be118052876078818d15622eac0728bad022a004c5fe8a1d07c611fc5d04a1d943a2b3a605c04b17052ff6001800d059604dc5fe446f808211ba604c1fd04bd2fc60c68bf0979315fc4244bc7979220645e3884b05023012603c05d18053016424857f177a2132601c1ef029226b2600c4a501052ffe0d882ae97fb01f40dc4bc797922f1c40c4bfb953218b25e3c2cb0611287e1ea83d906d926364c68bc70306287a5fcc16b131a073c4e44bf78af62b640df4bf5810e1ee2237c2cb15f62bcc02b8135045a0a940dc404988de01240ab48bd8afe22f25f9cbc910312fc604b81dc975f011c2bd4a1d8ab62eba505ca0b138a026c50e4bef812e0d625e4c2ff17912fb60c68ab8971b12545c64beb823e2ae617c8ab897d301e40dc4bc99792212a5cec40117392f9e25585109793160c5e44b0b96162cdc2f98153169a2f960258b0c97c72d542f9815300960eb2285c1fd17962a6c2ad850a97c301544124bdf854a08ca13cc27910912f762e585b697b7089c0dd4ab9895e2ae25ecc49716f9142e0fe8a9b05e6157428548eb8b0e23aa5ebc4e316c117b65c385ed16b12f5624b8b4297a72a740634bd189f22b0215ac2b50c5d2ec60968bb0979f063417d84ad074a2eb42378aa0979b15740c882ae97970b2c09b84e7045d234620888d0976f029c2cc85cc9533024c5db410d85ca0432048c0f303fe2a62045c09101152f265cc884c978f286c5a68a5e978b2d645e1c5cb0b552f06595884c977f0bdc5dec41909562b0a5ddc04b02ad2ee605e80c1003d2b6e1668ada976f023400f4bb5908203443dc408b8116007a481c3171205080610084cc828308bc118803302812ece1a38484976307fc00f4baf85962a6454f820108712e6e2908b9a975b077c5d581e28c672a7c31982ae912b0b6444a4bab8092039244ac2d711292ea610082ae91a3021c086486190c218bc4684b95972a08ca5d0c2cb17412e9e0188328974b0214067862c83a7173c0e94ba38086054a033c067032d2e860dd8b9f843e0aba5cec0c502052e6e28d843897332cac08f4b9389162e4a476c58d11d92e5e068840f0215142e21c850b029a09825cac2a50381142e285851508712e4e03981a8972306a41aa85e70b992e3e25084a708712e361658137031a06ea251c4a3095210e258fc2e5163d2e2e227832296eb0af45ba4b7d859e2df250cc41914312d1615f8b449707106c5c14247889a091a1c5c44f07152d862018b608c1f013c3074b7587fa2dd21c4c3fd07122dd25c4c3af157e06e2061c0c302052e1e15981f706052e161fc8b648c5f0ff43174b8385f2025c08a4b81895a020a30fc0db0c3d0e761ce810a96ff107417e857896fb138c2b34b2b8956020a031c1df03c6018c5954a19896614342ba462f80e203ea145c50d0c5d091e01781b702890916123828b04890e2e01a838a8a77118429d847a9317262c50c818102de285a50cca1f02ce28624c5c98b131a05a44ca4989931605744c44ad3942a285c0b0898c926f004c569492b8ec202ec3ac48ff805e2df247dc8fb126e23fc4954b7d889a06dc0a04385889e0e125bdc41102192b1e0278ac696f317ac18145ed8b9617b24b3c50f074d255625781de92a3254419c833512a925464a8833f12cd08ae019822a870b0e141914b7789c215a2493c0ef01e20462131c3a104c5070e09481c292070c541b648ff82c2240a47dc8fb02ba05cc47f48fb924e059c47d452387fe0b3c2914b7580ea03ea5b9c4170a2e036c1d54b7185aa100c5b08aab09aa2daa5b7c0d301b2007a5afc3ad07620dc41e5422b84562d7a5b6c19303c52dae249848f08712da626e84ed08712d9e204840b11750a26215842309e906b61fa8b64815307d402a80a8834f06b414481a6961b104c586836c96cb0af403780fa96c710042708b6185aa15a25a1c40316852d6615981eb16b12d7e228814483cb143c20a857883c3079414f81e096bb143c5604b5b8a1e0e925acc18703512d5e25682fb1585233e2c2858b119d2d56237815496a7134c10c4b5186ee02c25a7c2c91555043e20882e90a0a043a5a6c04902a52a4e20a856a842b0d24035419983320852087c0d10ae62a4c0874b4b883215aa5a0c2b703f609bc09882151682)) (q (ReplayFast.packedGroup 6 0x2ed440444e588a213ca24ec4e5126e10e212cc2fd01de156416a849c815f09640574a0980aa28225a5c015001e026249bc9370032026226fc4990993137c2b340af815e1324103424385c2090a106c3ff155503f61ff838c817303ac05c820d01f9030e20082d100f2030a468c2e711a12d2620b8378962b2c545a48566967b2bec014800f01912ce6164886f85d621ba592c1fb04612c5e164863695db036c5c14aa381b20cb40284a1b8a120dd41d34a09938a271c19b89c2939b14242898b3a9393100457548ab85c20ba445548ef830e0adc2c94133857604ca2a6c517078a1532118c2b904621372272c01700220262265c2b909ba2a8c272437789960ddc103488b892e064c2b3421783f6085a441c365097d21ee1778285061121be13f83088c6f0ffc5bb4231817608c230ac2c90ad1183626f856488c7118c21c421189c21592106c211041a0a3e31b81a281730adc05c420b85ae2e1a0ccc5a50b52177c2ea8198817316942d585df0b960a3c10581a2816b02d405c800083bb095c0ee45e7837600bc146c4470285075e26b837283ab075c14681d48b0f04c460344e581762d4a26ec2b907f202ec07c440f85c22e5a13cc2f910dd090e068840f04862ce40854231954608620e8c4e50871064e0df81bb005e2bb20a8c017001201f20a7c62516e9051e289832b08e503065048b251435028e15981a8808723bc118888316862d8426e80ef059e155c02181d1023e0be454f814709da148c271814f09e2100c0608229020601b40c282790bce121c051888b056606a42e385eb170e0b7442640c1808608c42ab888316c203bc276852303a2047c17c84dd09c6053c2788193059e07f430a8147153e028c201887b11de040c06080bd02a21d142c38738829f0744118888316c2138c14381470086047c1678b6109ba2d0c077855705f22a7c2018097083612bc54e8b6b0c1a053c081460d90f6218430648ef83a22062306c2a5053a1832441c1d1024121ee07f88c090c30034001807e88c30b3c27783ff0ad908861748b7a83a3010c559804305da08c41678309028e088408b808103a211845f0805d130511860a38860844308c41678557124e2a7c02181470232100c5a18b610926123c26e82290442040c157819300fe002c0018b6909462184426814704620b3c2018b610452040c073822717c227242b889cd02b21184122486183ea1f42379c9150ac2244226cc07f020511be04b84d8846308c4237811f028e010c55c8097170612bc0ca81e108ea2ac425f84230935179e0fc81f510f5136625781e088df010c55985e7046308c4152886117d6010a118c84b04622acc021423190c2019423788611106010c08f84d9095e2c5c166822f024e08c405e80c10086022c5b681e11816007a26cc8610086139c26c88ef0de62c5c25146f38de6160c3a048ef9106218402182cd08de03bc30a814711dd053e47580c1029d23be4778b178dee160c3a248ef91d61364273843908ee126c25f414f817a022c5b681e1029e007a237c86108de010a475c12b0252077a45fc34715d522f659c823e9107218409046158aba1852437c0971706183402581dc90c3010c42dc2c3181d21562ad8ba88c1b078c0ee846b01c9074e1678b3c83a3074442a80711105019643788bc808722fc2ab82cf00860194077811f03a60bf424eca9f0145074e0e980431032212420ec5871099074e45f8bd700c9028e20180ef1686107423f808280cb0484021c8bf059e155c0518147060a249c021840316862d84114822100ca040a021c8bf0146148c0a3860d04f604643f3804301061f4424e81870f42202443082df0292074a021c147014609ac14088bf0a461f9c08c860d060a09ec02141d180de216a021cb4b0f421f4442688491012061c27e814910c2173c2eb804303a122fe5c28b170ade2f0245ec8ef11d622fa437c86f0b0622f258bc84b162e2e1408b88191793160c4264b859096028c08f8281023e0c146024b1782322cac05181210bcf0a042f34b1186e22c0e55f839295b70ddc1f544e989d22b6a567c4e908022e12460c8c1162208b2460c22d08a208c2051c0a3173221345f98acf11822d84271858710912b3e42688c111db160c42548c181462062437c8ed1181174614888d081472fcc16680ef162e155c2018b6101460bc454f855716062b3a051cbf3022e1f9c58b8b43028e1ee408b87d110de121c043818703da213441788d100e616cc2db85c70b4217440d38bff01452e160628a96962f2f4c58b42918b720a420a0c22f089a050258bcb8517e6045c58b8bc8981301cc24581a69793212c3f3884d0f720afc0c3886f11a216cc2e38b93105d2c5e0f687e68bcf2f24425406580ca0aba1e8c1a9162e17341e885e706a92f0e5e181a897e72fcc0904c0780de30060c381a2952f0f1454b4bf3858622365f98118911721ec446858711152ffe42682e702c207425e4cbc910992e160a387d096970b7c17388aa90c3169415e8b8510c12b3e5678b4a97e32f0c0d1417982f22982437c2e505ce21ba5e9c2f117792e960c385ac90f3061c2e581a28c1b07bc0fa8878828f051c5ea860c9747121c5a1460d8c1a048259ac4ff073b0dbc207839c959f12c45d14245848a292459a89c6848b2b3c0b7817b146d05465b4801f02a2035c6044043974a) (ReplayFast.packedGroup 6 0x12f45058537158104f618a831313cd03f6189831901f904ee38e872b076e1c82092c31506321842027c419009d02d64ec833d13d102c618a8319130902ae0e389b0811312bc20d80971205018616181dc809f0c5418c8966809b01c4591402388b60cf421d853500450116128824a807f0c944e3403b8a260e9a01bc8cd0b02232a015c02b0aae156441588290b022092015c29b05460a9c015805d006e111c1d789590a7624f425d804508ca24ec01d8913097a244401f89150a8213941308533120d00fe2b8804c807701741d7803f006e00ac4ac8045088e12ec29d893d066a257c2b8803b12c212f4026895c807701741d7803f00562564272803a809b155c2ac85310ac211dc478404580ba0ebc01f802b12b200dc223847b0a8e2ba4093855b0aba10e414d82a30aae12f4184803b120a241c37983010dfd00fe02e83af005600dc22389590a7624f42ae855b0aae156409384bb12de15c401f846508722ba425e875712e215844b6403f80ba0ebc015890b1276059c4a2403b866a250c0be894c806f00ec02e802b006e0b6a01ec8a912160ccc484403b8056017401d890b066600dc484403b80560d0419d8953006f00dc589402b805618ac01d402b8056022401e895b0112049c229853f127e059c4a3403d805606041d789428077049c015890908a614fc48080890076243a015c127005614fc01e83410c56240401dc169120900ae01e833d06821144226843b06160a8c1538363005600ec026804f008a23e4480890d1222245447a845d06c2244c23e81cf007e245c293825f0a5d00fe09284c1047a10842e1814a8057108c1b18451089a10ec185831b05360f6c1f3832f06c202ac0158033005e04ec4868911122a23d448988f70726040c47985950742116423e837b069a018447c891710b2228c387803f098202d421040ab88460d8c226831b062a0aac1f4829b07c60a8c093805b121a165408a80ab00d604644ea81bf027902ae21183630b2a0a8c1f1811508a20c5414d83db054e0f9c093811f023203fc0588393003e0f2c03b813d0502230201ec089007a18ac4874089824e111c231403d867e25d4131803d01122494293897d160224fc11e82ab05460d841b1897903ce248c0e787da8113149c15582a3054e09a455b8ac6807b149c4be84e512f6130421f830b063601342ca83a3096a11a422b8363127e25e44918125007a073c0558235029616fc2e086210b3a11f44bb88ff123e026c04440ab87b60f9c0558393078d098e4a782630b2a11c43074263929e0a8c15382630c1f05ac49f452f8ab61564236852e84c72c04131860e8a7f15742ad83150ecd149e2ad85590a7e11b41d08526806f00dc155829b115913962ad8557044e151427248ad96320c9c0df4533861214ca231c55d0ab60c54231452f874214ba454c33b0682254a299c2390aae156429988a9115a160c457493d922e25cc19a89649277240449e8335127525664b5890d12d20cd44ac496b92d6242419c895292d70cc419f890a85b725ac4ad8335121d07761408c0e820f0b6c15881fb0606041c2f44123854a0772012c025024527464d2815f139f273c19889d0934b26cc19889b09347268c19889a493730cd452c49a9858629cc184417782ee26a44eb815f137105de51d817702d628fa51dca5502c229aa50ec2c51439282e4fa856113f127f6553841e93e70b242b3499385f615da07cc2b901f10c961928341067629f209fc13d027e000c21180e4836f03bc5ed83db036d137e16984de80c723ac0314389857a0e22449c2e31125261628b83a6912f0b7416c82d7112d1c261e18b048e0f1c7438483b50e0d1c761dd83bf0e390f96205840d081221b2086c08702190f7e1ef83e48ecf11c421c40a1941626144c980a113f9139e51d876684bb09741d3432595020cd4542413789ce04da01ac035064904de09b8454859710e40c88bb2836f0b2c11281b693cf276c4f389f2938f271c4e083331385261604e809f130929ce14e8293045d035e59b815705ea035c3164a6195e20db2003c015000e01fa3bbc12714c115b6201856c859b0b345ce416d87ea0fc43bb415582aa05b252eca5d151e0cd45484a61825606ea4f3c33313cd297619d8341151522c61f883ef116128ee1df876a93ab0b345dc8bb1170d26d640a83b5102d21de41e83b5108905fe1fa83f107de216201ac037006905560aa887702d205fc4d7487782aa26dc0b289d48937109c219849a90bb0fcc1fa83f110b9001600280030131112e2258322906f112c5d3410b8b62042a0c1c183077a0f0441b422384462e7a3bfc111016105be3bf816f02c605ec4da416f934e05bc51d477f94ba27cc0b08a72806b0b2c01880351729060e42183b5107505b60b68a5f14c2060c4d6416d8efe271c0b689be8eff05bc0b58a768efb111c221818f037a06ec0168bde8ef71dec3be887703ea1dfa3bdcb530ef52cb616f8b2c91a70fcc1f883ef11a52e1e081801f07ae02c25c2c7d3077a1f3a1f2c3e506d92dee02a8c0296ef0c744ed477b94a607cc3bd4b5383e207dc3e0439988120e623bec1ef03d21df2312c4dd09af1894207410785ca03b408341d189ae07422efc435084a13d2108c3ff0421066607580bb033213720e5c3ff079a15a2083ca950bae177c08381cb047d23be0fd88ee926f))) (q (q (ReplayFast.packedGroup 6 0x8ea045c26d164901f60f188eb01150036006800300f90e4e068827109fe0b842f7438187722cd2063c0c70af10dee28f851902850436206810c86db01bc5e181ac836b143c26a81b504750cf61da836f083e17f41c0423b882a15d20eec3f9017607720dac4b30962050a0d8c1b1036a0aba11bc23b046e299a11cca33047228ba19cc0090022015a165c56907aa0f742bc8a9f0515031e2338aab08fe031a0c0c63704220a541498acd0aee12940cd410b881a042c20f417b830205ec47f8a468017002c16541cb8016072a0e8c00b03a10cde00589cc8663002c5c7432f80162fea18bc00b1531022e005808a862b002c31943138016142a16dc00b1735018e00580628517002c145426380162cea130c00b094508d60058b6e841b002c5b8419b80162daa0bcc00b16d105d60058ab482e3002c56a415b80160f32063c00b018d050e0058438803f002c00f4109882a143c2ba40838056020c496891d03422522072c02b02ea05a449440cb82ea057449f40b1805623f40ce8910810700ac0588083126102c60ce819b1241022601582ab053606e455f82da8107067c48d405b82ba05cc4804059805624e44968161120900964938a9a803b04c40d34019803222d42c888de803316142c488b2801719fc131800b0106006400e81208033098c065401385da2a82005c0130016015c21280b102120a040a18089085a0b14437805902b623ec33f826300320c14012855701ca01f41304025862a0c4c02d8339004a151c01f81ef067a1604366410981120b1433f8263111a2f5411a405981120b144378059085a0bb40c68bac816319fc19880890016039424b89f3041a0b140c78227111902260b8865502e219fc084826300b20c5418b80b102f2101c2058337065e0db43288089010a0cf42cf41798212107c30c85a302f2197219bc67f00b2101c205856b0d7d05e65ba867281630ecc058417181ca0cdc33f416f8c2605bc0b8817502ba29a20b7c16f02be05e2198c26306610d36076855505d217421a1c2f10aed016e02d865085b70aac16d405980b219fa0e1ca391486059c4d0416f94be058c53b401d803a002c00c82d508062f5c5ea86370192136207ac2c301e901661318059010612e4092cb430241032e06587030b0a1bea065c5890b221d4202cc4b90976002c00c80cb01ca0b24257807d111a2d3c1ff83dd13e6098c216801d0026002c21a8019038601641a18b7d04f6089c1e58529024a05ba1a1c2c90aae177c59c830504c10cfe0fa81311409032e131833909760c54009800b06260164257803f067a1604065864c867b19440f786d086731c2c2c0870c866f098c11a408381061d5c2c78702810716240414235846a1a22198c3310b0a162c3ab43318ea216043a542db805606ea01ec03d05b50cbe205840d0d490c9601582ab053606ea18dc2c304a105be383816e863327f426e430181a20e72153c41f053317e430d420d85a6092c24b820d0bbd079617e81e484c70c54009831700321064255836d16562acc04c42618862109400e800b086a00640a18207055e065c24b81bc84bf16c420f425185020c22084c3f507e21a52072cb611686125c16a84030212040c08b8251181e0394203801d0016097c012838715fa2f5c064425f8c921abc3828699163e1b0a128cb6105aa100c0848103084a10d42b180b084970b4c24b856684270b4c59441dd89ba2ccc1c0414b87fe04f624b8b4e82770bc40f24109801600645ea807e81fb0b5408140f584f628f2074ca4f1482059c4d540e58aae03bc2018a9c819707bc36640b5810a0422058c0250cdd020e2c086fe80b71604326404f85da17fa012c0250026002c02d4025804a020c02781730161013e1898315004a10942168083009e25444ac801300162b2c05a833502ce29c205ac31302ce29ba058c04f004a0c5418989b914b5020e0278025062a0c4c53f83351505013e012833f06720c4c18a804f12a22564009800b14fa059c0b98a6d15c2295a027ca5d06720d0c19f8a8c804b0c4c18a8959009e009404180b5097a02c41e1867e81630c5c18c873907760efc397872307fe2aac5a782990df60fac2c484150ea1020e012842d084a11ec09e4025809e157c212801d00160c4c04180b113b604f425e84bb16862df44fa89c513ee050c065843d08fa269c4cc819d091a189c07a802502e2084c4e9854313f102c602783150626109400580b5097a02c45be81430a86268c4e780e5066205c44e040e582e2270a05ac315062602d4198833713b902c60278083027610b421283150026002c1898319097a2df42b2814307aa268c1d380b10a7a03944e8408389c203f2027c1dd0e7e092c39c82510e8a013c0a584ab0e560c5400e80130626020c288869d0dc603a4068899d0662266a128c1dd04961ce439f831304be0944198833713ba12f425d89df13c215842b889e30a6e279212fc1dd04961ce439f813d097a12ec50589f70a6e15c44fd4251862a0c4c4ec833d13d212f425d89eb13da15842b889ef0a6e27c2125c1dd0e7e16342bf86f717a61d120eec315062610b4212801303ba11ec09e83bb07861cbc3a5858f0b021bec3a884eb082a0394372856b134a12b40a486c883bb1a240ee82358b021a3a0eecbd303b9079e29b857683bb16042c78703009e1bc41dd814b827a) (ReplayFast.packedGroup 6 0x24197412780120c5a089c00903f103f600482da81cb002414540cb8012098a058c00904c1022e004823480f70024106405b8012066a027c00902f1007e0048174803700240ad40178012050a008c01f0013002400b863c801302c4095801115e602c40958433085e109c004843700362b5c08b849d05da067200dc01b024e04a403d80b100b6013c1628777124e044c065808b060a05bc07280fd096e05940e4817d1375032e02d82c50eee12f4065407b9312059c0b98a128037058c058812b00222bcc07e805b058a0c24177801b05d6037c094812702de249c089807b02d605dc1378537135219820b5c16b0dcd058e058812906720164182808a816319a4342858f0cf501ee03d80b0825704ac0938af900b503a603a8bc516e901ee0b1807b01d1039636580e50d9d03f60948127038603f4212412386e20f141bc8b070751023e257803b0826096c0478371078a07840918b01047a2cba091c1e1078a145c179837903c62ac4091829705520aac0eb403b86e20f14209832b0075075e0ca81d7062a074423c854e811f096c1b883c50826095c28b8379074e0cac1238253011e15740e8854c848f095c28b82f3048e12bc0ef826704fe047a12bc4af0826097404782a30556077a047c25b011e025412b82470231095e1b883c5082603bc200825702ea2bac1b3838f068e0e9c01d831e84bb0dc41e28b0100762eaa12dc247095e23ac176811e84af10040ba8a9684a316243c7424797062bb41b883c5082611bc11ecb0104b908e612d8257055d089e11382468407080c5a8423787fe13841088493091e15a42a4829508ee0dcc0a141db85aa15b20d8c5890b0220720c0c3b709c20602015c02b0361067e170819e82470a7409140d783b6035a117c2c5181d066615e819881730af405c416582ca2fe201ac44b0069035e23580d680170cc400541b381de06ca111c2bf1725083e03980a883f309f418941c18056088a0afc1f114a505760498aa282a31054063c2c905e2031c2b5412d958e0992089c12b025a156417882ae81fb04a409381c302ba05cc4d7408b880e016a03fc4cf0115015e1368388802f005c169812b024e125c0e08b4302a1005e004801700fe015a060c40d163d026e15c862e80af0024008805700b607e404d84030181026e02d81f9013603f4060c20f0835026e02d81f90252049c11b8121023e0f34089841b048a2b4c04d89ad133e057c11780c10a862d820fcc1f903ea1ab211bc05b0242016c5e383cc845f004457d822e841f083c1f0422f850e0302116c10d010e2c6a107c06f00e21ac20f3c36f03b906860f58302833f03441c0419d825204ac4aa40998606164444a4083880603f202dc05b077218f202dc05b05de0bac041819d052604b40938281045e08b40cf8099025205dc29b816e833f004455d419d80b60bc4345843700b60bc4175842f0a520264176819d0cbe07a432d419d833a13f4340419d8252299c0a4865e82ef05dc0ce82391461067611e823714bd05de53d82371465058e3a3807b0e69026602d82eb0cc9020e04c805b05e2020c0bb805b05da0bc40ce86d902c61b3a0cec09900b60bb407281770132058c1ec41778132016c17582f102d71bac2c086de81cb1604362409980b60bbc32b809901c9058e094812703d205240988a3681cb016c178868a8133016c072805b00220bbc1768017013200240b180570cb604a409381e902922b4c51b80870262190a0b1c16300b60bb4008801705de026417580090036049c35586e70da619140c381ed162e0adc043834d142a03241078a0e82c7006c02d82eb00220bbc06f82ed002e0264178842f086e14a433281290c7a021c0b181ed0cb5058e50b8a21047a2842072c2ed0cbd016e02d80e481d315fc3a040b18ea61d1c2c2873a80f7162c2c0874c80b701ec2ab855900b61ae4041c6bb0b021aca02dc07b0252004409380e9090e020c579805900b602c40b3892881d301ec0b1816b019614f407485570ab2049c0ce87530dae15c40bb419d80f6058c0b580cb0a7a03a42ac868b024e16042b886d502ef04c449884b7126505ae03d829b0611058e03d829b04a20396072842f084e11ea074c129024e252c49a815d1281039603d80cb8252049c0658947125a058c49c40cb8252049c07280cb125d01ee095812d00f60b241fc407b867205dc1f482c3060e05ac03d8427086e13cc0948127078603a20b5c3070252049c03d86b90d6605bc2b0858101d21aec25d81e680f70b1c004801702d601ec0ce416b8252049c0d0819f02d506760948127083606740e181651405106e0948127140e260c0b08a0487d304a4095812d024e23ec1574177924e2a7c20d817681d303a41f48a6502c2272a0bbc33905860c1c3308127025205bc0958177096e077c31f8641026207a40b5c99f038605ac51b4425937e058452f441b924e2a7c1dc849b0252049c5258a63060e057c53c4407825604b416283f9924e0aba1f4c17302ba26f21afc35f14c1090e282824287c707ec265410783e2041a1f0c69100e61a4a1edc59316f10f662c086d4879b03bc2ab82d5153d0f0e35b86a909a21ae21dcc1f5025204ac0fc81ef0d5a1a9c1768954876f1434283819b04210e8e24783a315860f541f08aab052e12121d1c293053e2aac1ec848487430b6c564423b8a3e)) (q (ReplayFast.packedGroup 6 0xd64009849108ca2eac00b855b0089074e162886e839707b40c38222814b088455480a4836b2c6c11040bd817a238c0da81d3116e160c59588e4817b08340da81d31656072a03ec18d05a20be40788b8d10aa2fa405881e300fa02f404881ff07ce1dfa106c1d3036a22e42c48b2b11d107760fd8b2c83af21142c0884683a706d408f41cb8b02163c45d41b5836a07265e98846838312bc00941b59082160442241af880604f2074c48701d105ce26784870432075c5ac416f82e20852066c2d30646112c2278566809b01345e980cd0cfa1a342c2868281330b240b1404d819a19f402680990df216145de870081330134066867d0b2216245de874e809b033433e816f0b221c5c066867d0b220264026864a82df0a8c1508293019a19f437c85850b161c0437e82fd05f61a5c360816f03960ef41ff86ef0ad22aac57584ab09b608ec0b9416f813219f420683f5083e185c54a810d0c8d03360b7867d019a160434340cd819a1a320b7c0cd02de16bc34680990cfa0fd40758311061e155420583d282df05bc58b8675019a1a3404c867d07ea0c3c188840b01d615542f285f509ba0c2c338834f090e2df4331416f82de19aa066c1af02de2cac5ae8bd315821bbc34b84f90cfa1024188830d019906be5f3816f17a61b720b7c67d0b121a345ae867d0b1e05bc0d7820d0e4a1cc41da840917ce1ba40da8b2b0d4106be0b7867d0b1207040d741c38aae074c5be82cf09c60f5c1ea8493091e0b2c072829d099a15d4252805a838319dc33e81c10cfa102404c83f5039219f4188830d0c0a2f441cc41af8cfa1c9c39983b503861af40d7871883870264188824b17b2133c0ee86da835f026433e83f506160c3c03a8b750b5616a42fc859706ae06bc24380bb16fa1b6a0b7c67d0b12163c04c83f506160c3c0b7875507fe084410984870e321af403a81c316e905be0b7867d0b1e1a1a0e1c1c30b55002610883c50012124c24785130a12005a0edc49f0745075e03680b30105026604c867c82cb105c0458114819b034420780cd073d0266329809902ca19d41df866c8383070433a41cb8df20f043764165839605945b186868397059404c81cb03ae16143a441d7813205940e581d7081615541858311061e1c5c1f8858916861be42438117069e1a7c11e85f483af02640b2858503971a1c3468683077a095c33b41c1876a19da0b2c581046e04140e0811e8133026433e8581013219f432981650d0e045c0e581d70d362c5c2c2869e83af102c185831107de2d84267837d0b4e186420f41cb8ce203b4205855506220c3c1f885e50393185c20f41af86160c441f7837e82cb026433e85890cd503161b8840109de11840628b0305990426292801a818f0d9c1d840998ca606bc0848165018e1cf4394874301321cda0a8c08308062c440ed40998806054437a841506160c445ea825716ae08d435a8b6109d61c7c36382b3099e1b840f5837d04e6180c2cd8098818f194c0848165018e072c3a481c90e9d072e0638653021205942c881cb03ae095c12d41d788021d543808b4316c2045c09e84870d461c6435e80ed081a193c1f8830b06220c3c03981d706d20e1c1c589568397194c084816506160c4418781cb0eaa1c9c5a18b6107de121c26782470e31072e2c8810902ca072c12dcbd30df9072e0e580c684af2d0c5b0848f0036094e252823a818f06bc08481650e661cc439680c70b221bba063c6530806031a0b2c16504a6162c3a7425382ca163c2c58bd30df105963a1873717a6163437a41098ca606bc084868d02ca2d745e986ee82cb05945ae873082cb2d742c787288213042438c81090e262d845a1844902c904261858311061e2d0c5b18b6100f6121c11a84cf0212091e1be86010bf20d3a084c71b0e4e129408441d787e20c2c18781d7010508f607685e4846b08d438f83f70e2908d61f783f10e2106be33e8653035e0fc433841af8cfa1024188830d061e06bc27c83990c0e08d434385530bc603b411bc6590b1e045c335423585aa08d4346867d061a0c440d784f90732182c2ee86070b4e0c2c12c8b4316c2196426784c306fa19d431b85230d06198c1c986670a42016a11ac67d061a0c440d784f90732181c204830f0aaa16242f1866b01da045c32c41af8cfa10241858311061a0c3c11a83990c0e06bc34685550b0a16242f186830b0219ac4b18687162e07420d7c67d061a0c4411a83990c0e102418781af0d0e154c2f180ed16fe196211ac2350d0e0b5433e81af0d1a16242c285050cd61a0c4378666835f19f42048311061a096432c8b0f05ee06bc33342358cfa1604560868c841b163c2c48754818f106406341f98a8a15a20ebc06d054e0d420e8cb8b16c1072e32981c996c22d0c224848f02ce2b020e1c5f906ad0136185830f056a0ff402641c197a61a320dac311061a06be068839b0c1616ec207419d882e2cba0c0c2c315a1019603281810b1e16442c488f0830301940c088c30b0a231a0cdc1af038106062c0858b118905f616e8555030e0acc1ed4179831a064a0bbc073030e07b45db822282eb0a0458b805e82e7112424080168013002411b416f80120602063c009018d0546004815082d700241d0416780120dea0b2c0090369002e004800a82c700240e5415b801207420a1c009066d04ae00483308253) (ReplayFast.packedGroup 6 0x1fa2016c00b023a0b14127888d05960a14016845f096e1df423d402d80ba0d8408e82c5049e2234493800b0096003403b825f050a2f4c25084a7097201ac0dd818f054a00b40188233009e02aa035c3050335012e08e82c5049e22340058119060a187c06b887b00d604d44c58245013e012a055c2a9054e00fc0558279050e071c4ca833313210a1e4d98333136d09e604f8341066a289a055c2790156263a13cc09f144a0cec511424f823a06bc5e98117124e002c115835d09720c94127425d83020f2c050424f9392093a101c0590405093e469818104070254154418184c205a62c0825c82732aac2b383ff0511034e2ab80d2802f093c00b40d387fe2baa035c62d01a605941a4806a81ff044400282c50b7a2ebc023818117ee2b645984049958e01245af40d590a6162c42840bf817e040a04ec0dd00ed000e08b8003010501de30f8119002203fc01ac0d50405002e08e82c5006a002c0c6886f04f20462005c035023a0b14446800b00ee15141254077823a0b1401a82b51119012e04e81688017012c08e82c5059a047414082c5027211e423b853d0a86002c03b82a5097a081e2f381be8273047402e82c510de2f8c1408035027200ec0ce8883097e04640ae81d8833b12440ce41d981e200ec20984a109720d840ad8325143608e41038321050d06760a1815b0a9104e608e805d006a04642098281080a04e4088819d110504e617780f1050207642098115027212fc0a180cb0ab60d7a09cc2c510de2f8c0ae80f108260a0409d84b906c20c9450d812b040e04e412281ef05510b3601a888c8453120c0dc4207858a0bbc31680d3040e08a2165c61f02310a6e08c8111169100d65ea803480b30fcc1f88832806b04740e9805900c22ff45678035026e144c23b84a70656097c2394059823a074c1628059181e0c2414e829f00ba097c0aa847908ee002c2848375099a12f40c9425f8be62d3459b815316aa2f9204ac40d04be043202cc11d03a603bc09d805d012a0f14200808f17c6023c15382a903de0f14209805915d60d6c50d8a0908f208e204ac11d00ba104c0e9811701de04ec16282cb031a0bb4257829b06b2004c5d6809502b22c04232842307620c8c55e82af007a0a9a165c11d056b01740e9813b16160ad20b4c98702d2260215ac2a700aa0aa460182ab901a160440742a98fda16043f542a79056160441442a383de0912150c04115e50a6e1f38377055d005e5e680168533219c2c58868823b0474092c4970249047608e8b9900c90a5644d858b1131047608e804b84260f745ec85570516012a149c3f5077e0c6208ecb5d023a06c440f411d85262f5408e828b0527163c5ae858910a5000e0018aba84c710545ab40358646113c01a42398076002a108c2d307ae0dd42b482631555076621584230a2613dc2a440df892e0842025c41302f2084c16984df04960f5c26a812b0016144c23b832b08e6287c1d8804b03b22d2c11c80de85172fb4209821309be092c1eb84d5001604ac2898477065611cc1d8804b01b6054a079c0f315b50a1e09c845484e724ac3b5417180ba00e2045c2e7112501ae06c808b02e201aa133c80f04da2002132c32b0a260eb20cec49502860eac1ba80cb09ee11dc2a44163969206742368162805300a4041407786ea1332008c0770021098e24c84f484c321441e0883e84af0fbc12b41378196002c23c813684bb1614427425b831a06e212bc3f111a90116022814d04a3032c19242478f7e16043de423d845a1e342c5878e845b16042c2878a845708ac439858b10e908ae2c0858510e108a60b882ae842b08542c78250842b1e1c2c08784815b085405680c8842b02f4102800f042a0462113c12b1319085612584d509be2f6424b82c905de0c240c98543032205ee4c684a7002d05be022804d0162077a007c0bd001e0814201813d0eda07d43e7400f817a0814201813d001e0854073816f10822d3c1648c0f091e124c0bd8257019105ee1428523079208f44e2817b097a2a1a0b7cb6108062d3c1648c0f044e2c5c59c8543106e05ba064c0c910850856123800f00da1db442087b7045a1f92007c0bd040a100c5a7848f09262d8409e82c90eda020c115800f181e08a410a828504ae097406488a5110a096c46b425d914e221c46c825b826201cc502425781fa0e9210ac0bd040a2d8404182c9001e303c1148403027a08ac1c58b171672150c59e816f848a2c0401f8822801f02f40418205080604f4123876d001e02b4420821501931614423400f817a08145b08403027a08ac58b8bd700f62ce459e847704ae000e00780030191039607284a5068502b65e98204802b00540568b08817f02fc0b7801e84af054c1224247822e081211ec183108105e6169849702f2092a102c205108108ee5ee88d080f312b41d18b5707aa0e94286850700f2016c306423589562ef45608a1907460a4c28380e500b61322102c121017a1db440b85910b1208d45a184870806084c1028ab311ba22241f288e700e62d8c47088c9046f0fc41df831d083e0a641a942058806084c10a807b1432081211ac0bd04b2211a03cc0e51325004603c80108447096408f40fb857203ea10ac89f110e21ac06088d8840b21b445088dd01822222026c55b040900060268000841b013421041ff924e1104162822f031a)))) (q (q (q (ReplayFast.packedGroup 6 0xfe06082468073001400a803f059202fc0058081162a017401c87590f221e543cc8073026201544bf40398016005458b840b007201d45ba82bd0b56168c2d085cb0c32005458b804f083e02a4273404f809e1fca01cc7c30f9a0a4c3e4403585de145c06d861f04fe00d457f80c3012600e456283850a95013e0c380d6808304c44ff403f800a0b9c20585810ade155400a802b001600fc3d287d5107a0a9c5ba83bf13f900fe00582ef06e20f145b9831b0ffe1e943ea8773101a00fc04d402b8b0215bc123800b0ee603043ea4005802a001408b80050b0a00541ca802b035e01043b887bb0182031c04a40419686121c0d78557018a027c1a28771008203043e9404190c621940c381ed00e60adc5c8402b8b02161404680dd0459006e173855511dd00162c2840b0b020054020800501b21e8c42787d316ea03042d187bb0c32006c055841e80370b242ab82ef01e2148c1ff80d3009e2aac2b4802b068a0abc243801b06aa0cac2fb8619083e0ecc0b180af15e9037643880c1111d0366039807110ad013e1ff80d30056013a06bc1e90262068a065c85d162e05fa063c7d307821f32061c51704fe04b457b40bf8592138c5be8bd906360a0414e8140802711dc19580131672097a01ac0db006a04a2056c82b063a20fa055c709104e0f044104077881201da04fc0ef1391027621480e481232f640bc408d801602b2045c41306bd0226136810680ef0fbc19e406b857a0db2034c3f5083d01965958850809f01a40cb404b83b60b3c017804f07ae159c249805b02ce080201fc0eb009500be167804f0ad1005600a811e803f2f5408d4015802a2cac0328031002a2cac035801516560854017861f010a002c409881d0eca05dc3e34015803e2cac00a85890fd90056595801f0aae162403b800b01120bd430f8121002a2d8c5a18b6103a2135402d832b08ee057c01f882a811300bc3ba4077803e019e595803c809b0fc41f7882c803f155c20b80f1023a048416a8b4316c21124247807705ea036c30f808d01260054033801f009a0744278805b065611dc3bd803f102101de01787648093012440f401f8806155c1b8801f0056031c084815080d7226c2c0889c80c706a4028c609083d012e15c81fb1749011e16784ed0acd00c62c4858f03ca214a017c031005e011c024c5851035011e0058031005e1f1c0238049004e207a024c065052a2cac0608298808f00bc5cc8018805f002c3bd8031008e01242aa858101162074314802e80932d7440f404780161f1a017c81310061f743cb83f100e6061c5eb8b430fe2121c017403180622e6401ec5910b122142019c591112100c60058b5d0b12163c01888350fae01cc44b87ed02422f5c5a18267090e17b2018cb5d10a500be0fd82b707a1009e1118120802b100c16a80f10826009c5738127010603cc1a3801480530514019802f0105009e0138028805b104c0698b26801704740168bed023206bc0058263006d00b6016811d0062052c005803c805b00c401d802d023100ee01d8413078a0dc40778401018600ac0ad838d0722022419385f1088a0e0c1ae84be805b002c08e82c505de0c2401682810062052c01ecbd3047900b608e8bd3001600c40a5802d03a608f2016c11d17a6002c018814b047a0b141778309022e0f14016805d02ba00f414d81430a7a220a01ec2c505de0c2401e84790a8608e425e853d06e60a94103403d80760f140ce81d9097d00c60058031007a027c022c775008316143b8403d823a03d4162831b17fa0a0414e829f17960ca40958bfd04be04dc23b8146806300c408c800b023a06bc04f80378ee616043ba4031813e047400582c5082e0bbc08b8309006208f424b824b042204e41e5803701b60b2c57283a906d6263201bc11d058a21ec018c11d058a21bc177830904d6045c04f800b051600c42c0877280631e3c3c187890f020f8c3bc402d882600ec5dd81228057157445f40138a2611ca008c3af171206ea005c02b023a001449382c505da08bc00b8263031a002c016811900220a14022811d03820012008c1af045e0bb40c682c5171a012c0db8be90162032c12d8063002607fc048847115de00f4008402d809a2154142402b97da001200bc18d0082063415082288023233c01b400580ba001408e80f504be00b4549800b01fd001602e80170232249c08e802d1526002c1628413002200140d7822b06c600c417583090092011c126806b00562fda018cb4d050a055425e828d1439004602e8017023204740168a9300160b140d7801101560bac184809d161a0954028807700610276005811d058a037404e80308157097c07f404984060ecc59781808023104c196832b06b600c4080801101e6156c128403184ba100406180be802f0364088811d058a0bbc1848117082e00b4549800b00ba012400b836301ae2d7c01884bd0efa187200bc00b01b2044420b811d058a0bbc1848927005a2a4c43d836316be02ac2928017019612fc221824b01ab05a406a40d9823a0bbc20b811501b2187c0168a930016054c02e80ff81fe16143f4880b16f6209a07fc82b101e2dec3f640178a3a149400b40d7826a087c1128b51024d00b61b2802c81570bac2ad851d01fe2d7a04fcbd3023901ae2bd8ad90371012e19282c517420c22018c0310b0a0a8c3f640318546) (ReplayFast.packedGroup 6 0x212400d884b00ea022204cc57f109901fe0f4801280eb1f442688b450c6a015e2e581cb0edd006e4248015105e02243f382e501da007c404827103f62f4c42684fd0822006c31c85b30bb215cc11081cf0481007e15b8187177e21340f48131003a1e845a184870ede08ec0d2401d80ea2fc45ba40159032027400f801d012200545e4884a803b015c404801f103220bc3e8811f01122e0442688ed04da0b5c3b7807303ee082c1c485eb0f42171c5a184870039015e00f809d103220bc08f8bed167e21343e880570ff6160c012884a80af07cc1598b3f109a0b7413a813107120c0c3d085eb0b8e1dbc0398c09003a2e8c425401f813a20643f3801f1096015c2c18bc080af20643f3805700fe02263fd80430edd01fe5e485530ede20243dc808916ba24da02bc81917ce2f2200fc09d103220bc00f809f101201fc16c81eb00ae21342aa80ab03d6061c15982d904da07ec05080990f4217ac5a18b610b8e174c0b9405784b2070c3d080570ff5027e40c8125013d02861fe807501720e2200fc09d103220bc3dc801f1012028403fc7d117b22f5406f824b0ff61e8403f8838814303b411a884d014202ae3fd8bd716fa03a43d040a183d609b40fd817c803f02744178819003e027e16c80250fa21fec159818703d609d4098838901321e842f58b430b8e2ab204ec09d1032212404f811e813b2064424809d105e1dbc02187fb10320ac43f382d9109209dc0f883030bd6168c04d87a10bd22a5405087b904b21072050c8d10446213204fcb81083902762c6884a80b7016c03980710f21016e3ac80750eb900be0ed802f08460272023c51b01fa016c023409d894a05aa04cc2b305b20682032c13103d221e2018c1e91801009616784e316fa09f40fe8140802b12b42888bce80172d0c20186150892027403d40058aae0092001c0050006002c40980150b122d6c41a401982260ab4012401584c60062005c00504c6000c41a85550b021614419883101220b2458b8b3900c21f2c60788050fea2c54135813105c607ec0058b6116861da429c84b903ea29442b88a4c80171fd4416879b00be002605d80148007000c002826300162bb4004803102422d0c2438065011e2f5c225828301321dd43eb881f015a07dc1338a748133162420587c70eca025e408881500e608da032c263009202c42c880648013000c00284af15da025c5c1800b04c60be408b8ab908de2db40408297032a05941848475097e026406a809f00120f2c05580a0816316142c4881a8143017405040998102023c030844b00be04fc0b8403181aa06c4018881e801309ac3ae87750eb21dac2aa858500ea1dc459c806102ea1d8c3b0827305c607ec0cc8a008007001400180090f5e16442c487bb16b61efa004c003000a098c12387bf05921614005875b0f761ea40048bf50f6a1eb458a811903ea04c40e88a45063a1ec200ac1991451000e0028ab3023e000c3ba800b0fae01cc2068005002a018405a8801101e07d409882e1163a021425781e1027e01744158055133d0056001877500161f5c039840d01aa04645a18487002a20fc045c2371055005606a8b43091e2d8422480050592303c176840d0a46136c04f80b103be07841528285010a07d458d80988007047c005800505da005405a8061018a155c00482c9124e04646078b61080601ec29c8545095209940018ae30a5a022a062c2e90b02155407687730faa20343ff807303ea07ec15b8131036a021425781e3030a0a3a00ac0050b0a002c20683f101aa1dc43e9892700e604645b08b4308061124243848f002a107c05580d51686123c5b084490592303c2c287d309b6027c05881e1010a07d40da40158c2e186454a85f704420d5404283450029030e3e98b750f4500ce061803310fd030e2c4858510f902d62be886e81330bb404c809f0952149413481e1019e02d204fc5230132053414240938592303c176818d0496125c0c9849717dd00b613d885a802b155c209802d098a0fac017812b06560f7a002c00517a60052020caa700d1001600287e1000a1fb400a8093013e02fc58b80050816002c3af87c10fc601cc0208b43090e02a611b87de80832c5c3f187d90f820b24040805f0f262c5405d8040813f00141544093800a00ae3f485850fd9001600a8bd3000a0fbc1f880150056024c58b882c812700141f880930b0a20d2049c3f1106100d601c885e80570164002c01517a6001441a802b000a005401a809301822abc01a807303da061c5ba82bd00d616ac24385cb169e068c1ff809f017e04c4400409f96ea168c30c85ab0bf201cc130841f079e02b41a84093800a1dd201ac00b0fad00ae00288350016001400a802b048e214c3eb877509160afc0c381ed00262a92015c00b000a1f5c060877480272dd403a8bc2800b001400a802b012602fc0098035013e045c3d9409f802a00140158093017e004c04f818705ce15543b488050fea1e6c0fd82b70151027e00587ca806b002c3e580ed0ed220143fa809f11a1004e00a802b012602fc58b82c90016001458a80130f66045c040805f00ba00d2009c02b012600540828119002601ea057c581106502a607585ad16c9027e00d85b28127001401cc585106100ae2c08833000b001401c802b00f60054009c4a70025013e2c087d48057005401c81170055)) (q (ReplayFast.packedGroup 6 0x1564238589102d01063df85890f5d004e001801b01aa017401e85230192004c07a80551035004e06483c90306017429580e300be004c020880a80b700bc42340578f6a0ed43db404b8096206c2c7884e809716442c5881c808f0ba4170880e8047008c034401b80360824008804b17ae045c023404b80c20482019c1b10065011e0d88b810067214c2c7881e803708240088b810036148c06a401b841200445c0803d009203d400d820900222e0400983950a56060c1e48a89041200445c0801b072a060c02280130a5603541e4804700fa045c02481f70065011e022820900220484049808103ea283402d87ca802713ec0098850803708240088b810006032200bc7a30b0a1e9a008c04b0036003402b82c3002e011c4378010805320f42c0883e8023005c05f828105860e5418d888d053a13a400888770b0200ba008c2810586223418d829d09d2019c05f82ab01a200a454a861705ca102400883f3083d00461ca8853107a00441ce4067817e091a023cbd300ad005e1ca8bd301aa157c291818300ba0b9407a805f1076202c023801680bf161441f819f101d01763dd85850f7d00a6207810d0ec5005e1ca87bb109e214400b85231016060c014883a80af003408f405397b22f5c01288130f8e1e5c0a7805280ab162c2c2881d103e148c00b8815033e200a029c7af081e200a025c0030096014c0eb82f1063621142c5884280a702fc42185850391012e00d80030096205c02980570f3e015416784e317b2159c07487ce80af2f5c02ac58f1089014e001804b102e014c2c788da80a7070c2c488dc8097000c02585911085012e001881680770ed401d40478a0a0c0201dc0d1021500a60688bd10739006e3ec801b005202fc3f58581007500a600d87dd0b12163c01487ea8037003400d404181a228d200dc7ab0fd2162c2c287eb0fda148c00b801b0fc61f6c0cf87e480772f4c3f64023954e06b2006cb2b001a008c3ec87ed0b0a00ec3f44023801a008c3ee400d804600340208bd30fe10106020800d00871ff42c288008083008c00687f105de010416283090086137c12584d50a86089a020c023001a1fc40218b170006045c0bf87f90ec21f0c3ca87f708122d941da804080870034013c7ff0b022002006cb2b001a009c17781170f4e161418d87a2804f008c0068797103e06c45eb8048801b03dc0118043004e1da43ba85850ee22f645be875d090e0032013c043008e102c2c2804b17b22df4243803b004e1f1a025c52300060fd407b8183079220c441d841f0c32168c0618827019a017402a8b76808f148c00183f5106a211c204802f083e18642d18b750fae2f641e4882b019a02b402e805513b5010e06a80430076207a013c1ed004d010e0d8803b85de0c6a017c3b5107d008e0118066804f061c03540238b1e0bfc2c480230052009c400402983862f5c5ec8b7d0fda1f5c3d380e91069008e2c48b2b10a500860fd8149081e034445e401f85aa100c5a380288037094c025401783b600bc56f8521008d005626b8b74802714144054011901a1414422400d857a061c00681870eb20af403f400d83da004a005c1fb0485002615c818702620072000c00900022fb400a80090002024c425876f00861fec17682c50f722acc426857f109202d4607880904d6005c0fd824310821fec425818d105e12bc0478bad10722094008842b0846134c18e805509ee278a000c01500120b1441787e70016212c00082ef0ede010c3fd801b1092045c0e9888d0f42202413582c105be07ec0a481ef0b4a173c2eb8b2d047e13e40678b7f0c5a2134042857103a90006417800b10960fec2a987e7002a002416286790f7203b4172876f0086021c3fd82bb17a6213420888d10b6616dc2da85b90b46174c31885a10bb618ec16087a10afe212405a880903f6164c0c281890316003401d8839104a134c0998487091206fc0dd806d025e029c052821b038a014c01080b70ae6000428185010419003640487b905ca210449b8505021e0734124400b8fce005400482c5105e06bc09e814b092e1e8412583ed1072133c00582ef06121dbc135804300e21fec02f80fb057202ec11885a903f61754404821d03a604bc14481bd03de00345798157132e0584515400b835e0462004c089002a002c3e8882f056e0024425848b003e1dbc08b87a1157206140fa8012803f1f44425848b056e1ee43b780730036212405a8809026207d40d385c50b922a542ea840f1082023c41c826f09a6085a00dcbd30131002600a882f0592002408b876f00b6020410487d1162a0cfa004c00b002a0b2460782090fa220bc3dc801b162e21bc03c8b1510122134455813103f61554004807b08062d0c5b081d10ede11dc0fc84870a7201cc0fa8a49148e2d0452880231489002658b883904d61e840ba80088037002c00a82c9181e082408c8b43090e124c14287d1105e1dbc03980150016249c1648c0f0aae0adc176816f030a07d40d485cd0b32083c412400b81121f443f3818700161ee43b781ed002a0adc4178131003a045c3d0400b8fa21f9c00a882f0036022417280ed030e0adc005884b0aa6007c40481fb00ae178200fc00b10962f9c426876f11a22f740e5400b856e061c00f880903f6002c426834d0edd002e58b88390276002c42086250f41006e3f387d1105e) (ReplayFast.packedGroup 5 0x16c039840900a2028a020c187002607b415b801d0032002402c802b16c62d0c45880031026121c5b389b500e6018a015c00900430164019401d8012048200cc0590072002601080090032052c0d7824b011a133c3c9804d0fc50066004802100b2004c00e8b43090e006458b87c10fda1f843f18073081602a200ec009004201640098019162e000c3c987c10fda1f8c3f2840b00a500660048059005500563e985850fad002601082c900b20824004814b035e092c0468019099e0a7c0c883090096137c26a854302f500260108013003a2c5c0048b43090e000c018800f002a01043e683b5012a045c3d4404188120adc0f68187018201cc0d485cd0bf6107c08b8056802b1f2c15b81ed030e04c40d285c5152a045c08687b28013008400e8b170592082458a80590026032c040800300121e443d3879b0f3a1e7c15b81ed00e604c42aa840b076a0052004c003007e16ac2d185cb0c32010402781ed0011013e3eb87cd0f9e102c0344041857201d43e5403f813606b402a401592320dbc00a841e803b0164009801d0006045c008805d07e203045c28094803b016400980170572004400e809b00e216142d580650fad008602c82a90042045c01082ef00b2004c42e803f058a02341848409008200f406a826b04fe026c15585a50b4607ec16f81490bae1864027823f072e107a01fc0590026010401e80790135008602c820900d600fc04681d3004100fe02c804900b2004c01f804080f72b74590810280f316ac2e5805900920ae403ac1ed0b0d01ae02c80d48027016402f801300ce0182034c3b5083d019e02c8045162e000c3ba876b0eda102c1da8117041205b43ac827313fa03e2009c059002601863b285890ee9004e02c805f00c22c5c08c81af00f611dc3af875b00061dd43ae82e5001e155415b818700261d8c13f8515078e1542030c0590089017e02c8036802703b4009405997a62e6202ac4dd1101014e1da8022809f09bc0ee404d876a079a025c3950306012c2c287a703ce20fa025c7a303ce20ea00ec7a30fa61fa409881e9030e0072024c04f0fad00861558247004e09bc00587ed05ca0082020c0af106900f63d285810f4d00e601e8048802300e441a400d802200343d6401d857a0072018c04d000100b61648c0e804b016400040118412004200dc2f302dd0066169888a802b061c30b86190bca171c0d2834b0061004e0fd8291081d001600982090022005401680050032012a00ac2090022004c00d811f00c20bb442d811903662f3c06a401384120044559800300360824008801300c200cc5eb8025008201540298589106a1f5c40780150f4d))) (q (q (ReplayFast.packedGroup 4 0x131c157818503ea06a200dc077043207ec4034017810200843cd8073067d00560048013005a004413f800304d601643ba876300ce1db4005875a80230024009809300b2005402c8013008a004403982b7002e2d0c2438b610892000c007811704120024049801f07e2009449382c9005a155c142801b030a0cfc09881f510c2001c07381ab01c212f42e68a2d048a17ec0ac8623083d005e02c801300220fc40228003004a002404982c9002e026c2d18619083e00745c240258812102c423401d810201640228209162a016419f802100e600d2009c059006600ac009801d022e01ac163886f00b2009401482470556011c01d402180de0cfa009c021003a016408b8037011a009406a824703a6011c15580d10026042a01bc02b003a045c16384010412017c035886f00f60e5407180590092091c155813103ea0344516401d803a00245f68118803b0074015c0030179007602c8409006e00f4024802300270eec15340098026023402c80090b1200ac12584970426133c5a183ff0f4e013441f400980260234004802b0496125c10984cf16860ffc3cb804d1029004e02c801d0b12004c3f6401d802600243ee40138012016400980198f8e16243eb4013803a0064004801300b207b40c380410b1200ac5b18b4304ae000c41a8487040a) (ReplayFast.packedGroup 3 0x20043fa87f90b0a0ba41f887fd162e1fdc1da810b01a22ce43f7400b800a2f4c003802680131d84003c0590012004c003800b0072024400c400b800e004c02c800b1686000c2438061007200945b1800f0b1220d441f80730115003e04b881280170484003c01300120164016809304d6000c0128011162e09fc0188015000e1f5c3e287cf0f9a002c1da87a9083e045c30c87910b4600fa003c01500260b241048009012600b40088b15162e00c413f805900060094493826b05da005c5b08b43022e003c0038619083e015c1da802f0016201a003c487099e000c00782b70aae08242e385d3003602cc041806d000e)) (q (ReplayFast.packedGroup 1 0x1c3f88005001e2f4c005800700222c5c00487ad000600343fb80250ff2024408b83b50f86008c3ca401197a6001c021400f800a2f4c00580070006) (ReplayFast.packedGroup 0 0x400280030b12016400388008007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16031 : (runProg 6 (evenMask 217) (s16031,get4 s16031 0) p16031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h88 h103 h104 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16031 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4990 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1287 93),(R Z6905 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2362 109),Z3712⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5474 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1452,(R Z7646 u88 88),Z1452,Z1452⟩,(R u113 Z2713 113),(R (R Z4110 u12 12) u76 76)⟩,⟨⟨(R u80 Z712 80),Z5980,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u64 Z1624 64),Z3012,Z4551⟩,⟨⟨(R u20 Z1008 20),Z6718,(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z2159,(R u64 Z3267 64),(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5014 u12 12) u76 76) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1337,(R Z7116 u88 88),Z1337,Z1337⟩,(R u49 Z2505 49),Z3767⟩,⟨⟨Z365,Z5576,Z365,Z365⟩,(R u93 Z1491 93),(R u120 (R u103 Z2816 103) 120),Z4247⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),Z6084,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,Z1758,Z3043,(R Z4656 u112 112)⟩,⟨⟨Z1114,Z6795,Z1114,Z1114⟩,Z2223,Z3395,(R (R (R Z4916 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5042 u12 12) u76 76) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1382,Z7498,Z1382,Z1382⟩,(R u113 Z2549 113),(R Z3994 u72 72)⟩,⟨⟨Z502,(R Z5746 u112 112),Z502,Z502⟩,(R u29 Z1510 29),(R u49 Z2895 49),Z4379⟩,⟨⟨(R Z932 u84 84),Z6444,(R Z932 u84 84),(R Z932 u84 84)⟩,Z1834,Z3092,(R Z4706 u112 112)⟩,⟨⟨Z1146,(R Z6819 u88 88),Z1146,Z1146⟩,Z2254,Z3501,(R (R Z4952 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5173 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1408,(R Z7572 u88 88),Z1408,Z1408⟩,(R u113 Z2603 113),(R (R Z4070 u12 12) u76 76)⟩,⟨⟨(R Z560 u76 76),Z5842,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u29 Z1565 29),Z2984,(R Z4495 u112 112)⟩,⟨⟨(R u20 Z992 20),Z6560,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u104 (R u103 Z2009 103) 104),(R u64 Z3169 64),(R (R (R Z4738 u12 12) u72 72) u76 76)⟩,⟨⟨(R Z1197 u88 88),Z6844,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2319 109),Z3591,(R (R (R Z4970 u12 12) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4997 u12 12) u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1307,(R Z6971 u88 88),Z1307,Z1307⟩,(R u45 Z2383 45),Z3719⟩,⟨⟨(R Z323 u39 39),Z5498,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1470 29),(R Z7671 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2751,(R (R Z4116 u12 12) u76 76)⟩,⟨⟨(R Z746 u16 16),Z5992,(R Z746 u16 16),(R Z746 u16 16)⟩,(R (R Z1654 u88 88) u128 128),Z3028,(R Z4568 u100 100)⟩,⟨⟨(R u29 Z1056 29),Z6734,(R u29 Z1056 29),(R u29 Z1056 29)⟩,Z2180,(R u64 Z3274 64),(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5019 u12 12) u76 76) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1349,(R Z7203 u88 88),Z1349,Z1349⟩,(R u113 Z2511 113),Z3830⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5660,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,(R u93 Z1496 93),(R u120 Z2820 120),Z4318⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6352,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1763 u102 102),Z3047,(R Z4675 u112 112)⟩,⟨⟨Z1119,Z6801,Z1119,Z1119⟩,Z2237,Z3454,(R (R Z4922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5048 u12 12) u76 76) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1386,(R Z7506 u88 88),Z1386,Z1386⟩,(R u113 Z2553 113),(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R Z509 u76 76),(R Z5778 u100 100),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u93 Z1530 93),(R u113 Z2934 113),Z4412⟩,⟨⟨(R u20 Z941 20),(R Z6476 u88 88),(R u20 Z941 20),(R u20 Z941 20)⟩,(R u109 (R u103 Z1912 103) 109),(R Z3099 u128 128),Z4723⟩,⟨⟨Z1158,(R Z6825 u88 88),Z1158,Z1158⟩,(R (R Z2291 u76 76) u112 112),Z3530,(R (R (R Z4956 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5266,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1412,Z7582,Z1412,Z1412⟩,(R u113 Z2613 113),(R (R Z4078 u12 12) u76 76)⟩,⟨⟨Z564,Z5862,Z564,Z564⟩,(R u29 Z1569 29),Z2988,Z4507⟩,⟨⟨(R u20 Z996 20),Z6576,(R u20 Z996 20),(R u20 Z996 20)⟩,(R u103 Z2021 103),(R Z3207 u128 128),(R (R (R (R Z4742 u12 12) u72 72) u76 76) u102 102)⟩,⟨⟨(R u20 Z1202 20),Z6850,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u109 Z2325 109),Z3614,(R (R Z4976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5002 u12 12) u76 76) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1321,(R Z7056 u88 88),Z1321,Z1321⟩,(R u45 Z2398 45),Z3738⟩,⟨⟨Z343,Z5507,Z343,Z343⟩,⟨(R u29 Z1483 29),Z7776,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u120 Z2764 120),Z4130⟩,⟨⟨(R u80 Z755 80),Z6012,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u49 (R u1 Z1679 1) 49),Z3032,(R Z4595 u102 102)⟩,⟨⟨(R u93 Z1077 93),Z6739,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2185,(R u64 Z3283 64),(R (R Z4906 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5026 u12 12) u76 76) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1356,(R Z7332 u88 88),Z1356,Z1356⟩,(R u113 Z2516 113),Z3874⟩,⟨⟨Z455,(R Z5718 u102 102),Z455,Z455⟩,(R u29 Z1501 29),(R u103 Z2827 103),(R Z4334 u102 102)⟩,⟨⟨(R u20 Z894 20),Z6384,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1820,(R u64 Z3053 64),Z4687⟩,⟨⟨Z1128,Z6808,Z1128,Z1128⟩,Z2241,Z3460,(R (R (R Z4927 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z139,(R (R Z5055 u12 12) u76 76),Z139,Z139⟩,⟨Z1391,(R Z7510 u88 88),Z1391,Z1391⟩,(R u113 Z2557 113),(R Z4048 u72 72)⟩,⟨⟨Z531,(R (R Z5797 u102 102) u112 112),Z531,Z531⟩,(R u93 Z1534 93),Z2959,Z4420⟩,⟨⟨Z982,Z6534,Z982,Z982⟩,(R Z1946 u40 40),(R Z3103 u128 128),Z4728⟩,⟨⟨Z1169,Z6830,Z1169,Z1169⟩,(R u45 Z2310 45),Z3540,(R (R (R Z4961 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨Z262,Z5310,Z262,Z262⟩,⟨Z1417,Z7598,Z1417,Z1417⟩,(R u113 Z2617 113),(R (R (R Z4087 u12 12) u76 76) u102 102)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5872,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1583 93),Z2993,Z4532⟩,⟨⟨(R u20 Z1000 20),Z6592,(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u109 Z2110 109),(R u64 Z3216 64),(R (R (R Z4748 u12 12) u72 72) u76 76)⟩,⟨⟨Z1209,Z6854,Z1209,Z1209⟩,(R u45 Z2331 45),Z3620,(R (R Z4980 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5007 u12 12) u76 76) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1330,Z7101,Z1330,Z1330⟩,(R u109 (R u103 Z2422 103) 109),Z3759⟩,⟨⟨(R Z347 u72 72),Z5539,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u93 Z1487 93),Z2778,(R Z4216 u100 100)⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z6045,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,(R u113 (R u65 Z1705 65) 113),Z3037,(R Z4619 u102 102)⟩,⟨⟨Z1096,Z6757,Z1096,Z1096⟩,Z2210,Z3337,(R (R (R Z4911 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5037 u12 12) u76 76) u112 112),Z87,Z87⟩,⟨Z1369,Z7490,Z1369,Z1369⟩,(R u113 Z2521 113),Z3882⟩,⟨⟨Z476,Z5741,Z476,Z476⟩,(R u29 Z1506 29),(R u120 (R u104 Z2869 104) 120),Z4362⟩,⟨⟨Z928,(R Z6404 u88 88),Z928,Z928⟩,Z1827,Z3082,(R Z4700 u112 112)⟩,⟨⟨(R Z1142 u88 88),Z6813,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2245,Z3465,(R (R (R Z4932 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z5158 u102 102),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1402,Z7524,Z1402,Z1402⟩,(R u49 Z2576 49),(R (R Z4055 u12 12) u76 76)⟩,⟨⟨Z556,(R Z5804 u102 102),Z556,Z556⟩,(R u29 Z1555 29),Z2976,Z4466⟩,⟨⟨(R Z986 u84 84),Z6544,(R Z986 u84 84),(R Z986 u84 84)⟩,(R Z1950 u40 40),(R u109 (R u93 Z3147 93) 109),(R (R (R Z4733 u12 12) u72 72) u76 76)⟩,⟨⟨Z1186,Z6839,Z1186,Z1186⟩,(R u109 Z2315 109),Z3574,(R (R Z4966 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,(R Z5426 u112 112),Z290,Z290⟩,⟨(R u20 Z1431 20),(R Z7638 u88 88),(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u120 Z2665 120),(R (R (R Z4101 u12 12) u76 76) u112 112)⟩,⟨⟨(R Z694 u16 16),Z5968,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u93 Z1593 93),Z2999,Z4543⟩,⟨⟨(R u20 Z1004 20),Z6660,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z2151,(R Z3260 u128 128),(R Z4767 u72 72)⟩,⟨⟨(R u20 Z1218 20),Z6866,(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u45 Z2336 45),Z3675,(R (R Z4985 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4991 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1292 93),Z6946,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2365 109),Z3715⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z5476 u102 102) u112 112),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z7653 u88 88),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u113 Z2714 113),(R (R Z4111 u12 12) u76 76)⟩,⟨⟨Z722,(R Z5982 u88 88),Z722,Z722⟩,(R Z1627 u16 16),Z3017,Z4552⟩,⟨⟨(R u20 Z1009 20),(R Z6719 u88 88),(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z2171,(R u64 Z3268 64),(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5015 u12 12) u76 76) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1344,Z7128,Z1344,Z1344⟩,(R u113 Z2506 113),Z3774⟩,⟨⟨(R Z374 u16 16),(R Z5618 u102 102),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u93 Z1492 93),(R u120 Z2817 120),Z4251⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6148,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z1759 u100 100) u102 102),Z3044,Z4664⟩,⟨⟨Z1116,Z6796,Z1116,Z1116⟩,Z2224,Z3397,(R (R Z4918 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5044 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1383,(R Z7501 u88 88),Z1383,Z1383⟩,(R u113 Z2550 113),(R Z3998 u72 72)⟩,⟨⟨Z503,Z5750,Z503,Z503⟩,(R u93 Z1527 93),(R u113 Z2921 113),(R Z4384 u100 100)⟩,⟨⟨(R Z933 u84 84),(R Z6456 u88 88),(R Z933 u84 84),(R Z933 u84 84)⟩,Z1838,Z3093,(R Z4707 u112 112)⟩,⟨⟨(R Z1147 u88 88),(R Z6820 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2259,Z3506,(R (R Z4953 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5219,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1409,(R Z7573 u88 88),Z1409,Z1409⟩,(R u113 Z2604 113),(R (R Z4071 u12 12) u76 76)⟩,⟨⟨(R Z561 u76 76),(R Z5855 u112 112),(R Z561 u76 76),(R Z561 u76 76)⟩,(R u29 Z1566 29),Z2985,(R Z4496 u112 112)⟩,⟨⟨(R u20 Z993 20),Z6561,(R u20 Z993 20),(R u20 Z993 20)⟩,(R u104 (R u103 Z2010 103) 104),Z3183,(R (R (R Z4739 u12 12) u72 72) u76 76)⟩,⟨⟨(R Z1198 u88 88),Z6845,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2320 109),Z3594,(R (R Z4972 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4999 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1309,(R Z6975 u88 88),Z1309,Z1309⟩,(R u45 Z2385 45),Z3724⟩,⟨⟨Z340,(R Z5500 u112 112),Z340,Z340⟩,⟨(R u29 Z1473 29),Z7734,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2754,(R (R Z4118 u12 12) u76 76)⟩,⟨⟨(R Z747 u16 16),Z5996,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u49 (R u1 Z1669 1) 49),Z3029,(R Z4584 u100 100)⟩,⟨⟨(R u29 Z1057 29),Z6735,(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z2182,(R u64 Z3276 64),(R Z4901 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5020 u12 12) u76 76) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1353,(R Z7215 u88 88),Z1353,Z1353⟩,(R u113 Z2512 113),Z3854⟩,⟨⟨(R u65 Z434 65),(R Z5701 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1497 93),(R u120 (R u103 Z2821 103) 120),Z4322⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6354 u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u103 Z1808 103),Z3048,(R Z4676 u112 112)⟩,⟨⟨Z1120,Z6803,Z1120,Z1120⟩,Z2238,Z3455,(R (R Z4923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5049 u12 12) u76 76) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1388,(R Z7507 u88 88),Z1388,Z1388⟩,(R u113 Z2554 113),(R Z4039 u72 72)⟩,⟨⟨Z510,(R Z5786 u100 100),Z510,Z510⟩,(R u93 Z1531 93),(R u113 Z2939 113),Z4414⟩,⟨⟨Z962,(R Z6488 u88 88),Z962,Z962⟩,Z1934,(R Z3100 u128 128),Z4724⟩,⟨⟨Z1160,(R Z6826 u88 88),Z1160,Z1160⟩,(R (R (R Z2294 u76 76) u100 100) u112 112),Z3531,(R (R (R Z4957 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨Z244,Z5300,Z244,Z244⟩,⟨Z1413,Z7583,Z1413,Z1413⟩,(R u113 Z2614 113),(R (R Z4079 u12 12) u76 76)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5866 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1580 93),Z2989,Z4510⟩,⟨⟨(R u20 Z997 20),Z6580,(R u20 Z997 20),(R u20 Z997 20)⟩,(R u103 Z2022 103),(R Z3208 u128 128),(R (R (R Z4744 u12 12) u72 72) u76 76)⟩,⟨⟨Z1203,Z6851,Z1203,Z1203⟩,(R u109 Z2328 109),Z3615,(R (R Z4977 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5003 u12 12) u76 76) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1327,Z7082,Z1327,Z1327⟩,(R u109 (R u103 Z2419 103) 109),Z3741⟩,⟨⟨(R u103 Z344 103),Z5521,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u93 Z1484 93),(R u120 Z2771 120),(R Z4154 u102 102)⟩,⟨⟨(R u80 Z758 80),Z6016,(R u80 Z758 80),(R u80 Z758 80)⟩,(R u113 (R u65 Z1695 65) 113),Z3033,(R Z4599 u102 102)⟩,⟨⟨(R u93 Z1082 93),Z6741,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2187,Z3327,(R (R Z4907 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5027 u12 12) u76 76) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,(R Z7341 u88 88),Z1358,Z1358⟩,(R u113 Z2517 113),Z3875⟩,⟨⟨Z459,(R Z5722 u102 102),Z459,Z459⟩,(R u29 Z1502 29),(R u103 Z2830 103),(R Z4350 u112 112)⟩,⟨⟨Z908,Z6388,Z908,Z908⟩,Z1821,(R u64 Z3059 64),Z4691⟩,⟨⟨Z1131,Z6809,Z1131,Z1131⟩,Z2242,Z3462,(R (R (R Z4928 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨Z148,(R (R Z5056 u12 12) u76 76),Z148,Z148⟩,⟨Z1394,Z7516,Z1394,Z1394⟩,(R u113 Z2558 113),(R (R Z4051 u12 12) u76 76)⟩,⟨⟨Z551,(R Z5800 u102 102),Z551,Z551⟩,(R u93 Z1535 93),Z2965,Z4422⟩,⟨⟨(R Z983 u84 84),Z6536,(R Z983 u84 84),(R Z983 u84 84)⟩,(R Z1947 u40 40),(R u45 (R u29 Z3115 29) 45),Z4730⟩,⟨⟨Z1170,Z6832,Z1170,Z1170⟩,(R u45 Z2312 45),Z3564,(R (R Z4963 u12 12) u76 76)⟩⟩,⟨⟨⟨Z263,Z5311,Z263,Z263⟩,⟨Z1420,Z7612,Z1420,Z1420⟩,Z2626,(R (R (R Z4088 u12 12) u76 76) u102 102)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5956,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1590 93),Z2994,(R Z4534 u112 112)⟩,⟨⟨(R u20 Z1001 20),Z6596,(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u109 Z2115 109),Z3237,(R (R (R Z4749 u12 12) u72 72) u76 76)⟩,⟨⟨(R u20 Z1212 20),Z6863,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u45 Z2332 45),Z3639,(R (R (R Z4981 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5009 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1332,(R Z7107 u88 88),Z1332,Z1332⟩,(R u109 (R u103 Z2423 103) 109),Z3761⟩,⟨⟨Z354,Z5540,Z354,Z354⟩,(R u93 Z1488 93),(R Z2785 u102 102),Z4227⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z6048,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,Z1712,Z3038,Z4651⟩,⟨⟨Z1107,Z6769,Z1107,Z1107⟩,Z2211,Z3339,(R (R (R Z4912 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨Z88,(R (R Z5039 u12 12) u76 76),Z88,Z88⟩,⟨Z1370,Z7494,Z1370,Z1370⟩,(R u49 Z2525 49),Z3885⟩,⟨⟨Z478,Z5742,Z478,Z478⟩,(R u29 Z1507 29),(R u120 (R u104 Z2872 104) 120),Z4366⟩,⟨⟨Z929,Z6412,Z929,Z929⟩,Z1828,Z3086,(R Z4702 u112 112)⟩,⟨⟨(R Z1143 u88 88),Z6814,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2247,Z3467,(R (R Z4934 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z5160 u102 102) u112 112),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1403,Z7532,Z1403,Z1403⟩,(R u49 Z2577 49),(R (R Z4062 u12 12) u76 76)⟩,⟨⟨Z557,(R Z5805 u102 102),Z557,Z557⟩,(R u29 Z1556 29),Z2978,Z4467⟩,⟨⟨Z988,Z6548,Z988,Z988⟩,(R u104 (R u103 Z2004 103) 104),(R u109 (R u93 Z3150 93) 109),(R (R (R Z4734 u12 12) u72 72) u76 76)⟩,⟨⟨Z1193,Z6841,Z1193,Z1193⟩,(R u109 Z2316 109),Z3575,(R (R Z4967 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5459 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1440,(R Z7641 u88 88),Z1440,Z1440⟩,(R (R Z2678 u84 84) u100 100),(R (R (R Z4102 u12 12) u76 76) u112 112)⟩,⟨⟨(R Z695 u16 16),Z5974,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u93 Z1594 93),Z3005,Z4544⟩,⟨⟨(R u20 Z1005 20),Z6664,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z2156,(R Z3261 u128 128),(R Z4799 u72 72)⟩,⟨⟨(R u29 Z1255 29),Z6867,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2337 45),Z3677,(R (R (R Z4986 u12 12) u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4993 u12 12) u76 76) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1293 93),(R Z6947 u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R (R Z2381 u102 102) u112 112),Z3716⟩,⟨⟨Z300,(R Z5494 u112 112),Z300,Z300⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z7654 u88 88),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,Z2731,(R (R Z4114 u12 12) u76 76)⟩,⟨⟨Z724,(R Z5984 u88 88),Z724,Z724⟩,(R u80 Z1638 80),Z3018,(R (R Z4556 u100 100) u102 102)⟩,⟨⟨Z1042,Z6724,Z1042,Z1042⟩,Z2176,(R u64 Z3270 64),(R Z4857 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5016 u12 12) u76 76) u100 100) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1347,Z7131,Z1347,Z1347⟩,(R u113 Z2509 113),Z3799⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5638 u112 112),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u93 Z1493 93),(R u120 Z2818 120),Z4252⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6272,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z1760 u100 100) u102 102),Z3045,Z4667⟩,⟨⟨Z1117,Z6797,Z1117,Z1117⟩,Z2230,Z3451,(R (R Z4919 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5045 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1384,(R Z7502 u88 88),Z1384,Z1384⟩,(R u113 Z2551 113),(R Z4002 u72 72)⟩,⟨⟨Z504,Z5751,Z504,Z504⟩,(R u93 Z1528 93),(R u113 Z2927 113),(R Z4402 u112 112)⟩,⟨⟨Z934,(R Z6460 u88 88),Z934,Z934⟩,Z1871,Z3094,(R Z4708 u112 112)⟩,⟨⟨Z1152,(R Z6822 u88 88),Z1152,Z1152⟩,Z2271,Z3527,(R (R Z4954 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5244,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1410,(R Z7575 u88 88),Z1410,Z1410⟩,(R u113 Z2605 113),(R (R Z4074 u12 12) u76 76)⟩,⟨⟨(R Z562 u76 76),(R Z5856 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u29 Z1567 29),Z2986,Z4504⟩,⟨⟨(R u20 Z994 20),Z6564,(R u20 Z994 20),(R u20 Z994 20)⟩,(R u104 (R u103 Z2013 103) 104),(R Z3205 u128 128),(R (R (R Z4740 u12 12) u72 72) u76 76)⟩,⟨⟨(R Z1199 u88 88),Z6846,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2322 109),Z3595,(R (R Z4973 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5000 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1310,Z7020,Z1310,Z1310⟩,(R u45 Z2386 45),Z3733⟩,⟨⟨(R u103 Z341 103),(R Z5502 u112 112),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1474 29),Z7735,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2756 u56 56),(R (R Z4119 u12 12) u76 76)⟩,⟨⟨(R Z748 u16 16),Z6004,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u49 (R u1 Z1675 1) 49),Z3030,(R Z4588 u100 100)⟩,⟨⟨(R u93 Z1070 93),(R Z6736 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2183,(R u64 Z3277 64),(R Z4902 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5022 u12 12) u76 76) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1354,(R Z7308 u88 88),Z1354,Z1354⟩,(R u113 Z2513 113),Z3861⟩,⟨⟨(R u65 Z440 65),Z5705,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1498 93),(R u120 Z2822 120),Z4326⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6356 u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u103 Z1809 103),Z3050,Z4683⟩,⟨⟨Z1121,(R Z6806 u88 88),Z1121,Z1121⟩,Z2239,Z3456,(R (R Z4924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5050 u12 12) u76 76) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1389,(R Z7508 u88 88),Z1389,Z1389⟩,(R u113 Z2555 113),(R Z4044 u72 72)⟩,⟨⟨(R Z511 u76 76),(R Z5787 u100 100),(R Z511 u76 76),(R Z511 u76 76)⟩,(R u93 Z1532 93),Z2942,Z4416⟩,⟨⟨Z980,Z6496,Z980,Z980⟩,Z1943,(R Z3101 u128 128),Z4726⟩,⟨⟨Z1161,(R Z6827 u88 88),Z1161,Z1161⟩,(R u45 Z2299 45),Z3533,(R (R Z4959 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z5302,Z247,Z247⟩,⟨Z1414,Z7588,Z1414,Z1414⟩,(R u113 Z2615 113),(R (R (R Z4083 u12 12) u76 76) u100 100)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5867 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u93 Z1581 93),Z2990,Z4527⟩,⟨⟨(R u20 Z998 20),Z6584,(R u20 Z998 20),(R u20 Z998 20)⟩,(R u103 Z2029 103),Z3209,(R (R (R Z4745 u12 12) u72 72) u76 76)⟩,⟨⟨Z1204,Z6852,Z1204,Z1204⟩,Z2329,Z3617,(R (R Z4978 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5005 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1328,(R Z7083 u88 88),Z1328,Z1328⟩,(R u109 Z2420 109),Z3756⟩,⟨⟨(R u103 Z345 103),(R Z5527 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u93 Z1485 93),(R u120 Z2773 120),(R Z4156 u102 102)⟩,⟨⟨Z776,Z6020,Z776,Z776⟩,(R u113 (R u65 Z1701 65) 113),Z3034,(R (R Z4603 u102 102) u112 112)⟩,⟨⟨(R u93 Z1083 93),Z6742,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2189,Z3328,(R (R Z4908 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5028 u12 12) u76 76) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,Z7381,Z1360,Z1360⟩,(R u113 Z2518 113),Z3877⟩,⟨⟨Z465,(R Z5724 u102 102),Z465,Z465⟩,(R u29 Z1503 29),(R u103 Z2833 103),(R Z4351 u112 112)⟩,⟨⟨Z926,Z6396,Z926,Z926⟩,Z1822,Z3060,(R Z4698 u112 112)⟩,⟨⟨Z1139,Z6811,Z1139,Z1139⟩,Z2243,Z3463,(R (R Z4930 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5097 u112 112),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1395,Z7517,Z1395,Z1395⟩,Z2574,(R (R Z4052 u12 12) u76 76)⟩,⟨⟨Z554,(R Z5801 u102 102),Z554,Z554⟩,(R u93 Z1536 93),Z2973,(R Z4450 u112 112)⟩,⟨⟨(R Z984 u84 84),Z6542,(R Z984 u84 84),(R Z984 u84 84)⟩,(R Z1948 u40 40),(R u45 (R u29 Z3121 29) 45),Z4731⟩,⟨⟨Z1171,Z6833,Z1171,Z1171⟩,(R u109 Z2313 109),Z3566,(R (R Z4964 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,Z5312,Z267,Z267⟩,⟨(R u20 Z1424 20),(R Z7633 u88 88),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R Z2649 u56 56),(R (R Z4095 u12 12) u76 76)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5960,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u93 Z1591 93),Z2996,(R Z4535 u112 112)⟩,⟨⟨(R u20 Z1002 20),Z6632,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u109 Z2121 109),(R Z3258 u128 128),(R (R (R Z4750 u12 12) u72 72) u76 76)⟩,⟨⟨(R u20 Z1213 20),Z6864,(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u45 Z2333 45),Z3671,(R (R (R Z4982 u12 12) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5010 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1333,(R Z7111 u88 88),Z1333,Z1333⟩,(R u109 Z2424 109),Z3762⟩,⟨⟨Z356,Z5541,Z356,Z356⟩,(R u93 Z1489 93),Z2787,(R Z4236 u112 112)⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R Z6056 u88 88),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,Z1723,Z3041,Z4652⟩,⟨⟨Z1108,Z6770,Z1108,Z1108⟩,Z2212,Z3385,(R (R Z4914 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5040 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1380,Z7495,Z1380,Z1380⟩,(R u49 Z2528 49),(R (R (R Z3974 u12 12) u72 72) u76 76)⟩,⟨⟨Z491,(R Z5744 u112 112),Z491,Z491⟩,(R u29 Z1508 29),(R u120 (R u104 Z2878 104) 120),Z4367⟩,⟨⟨(R Z930 u84 84),Z6416,(R Z930 u84 84),(R Z930 u84 84)⟩,Z1832,Z3087,(R Z4703 u112 112)⟩,⟨⟨(R Z1144 u88 88),Z6815,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2248,Z3496,(R (R Z4935 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z5163 u102 102),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1406,Z7546,Z1406,Z1406⟩,(R u49 Z2579 49),(R (R Z4064 u12 12) u76 76)⟩,⟨⟨Z558,(R Z5806 u102 102),Z558,Z558⟩,(R u29 Z1557 29),Z2979,Z4471⟩,⟨⟨(R u20 Z990 20),Z6552,(R u20 Z990 20),(R u20 Z990 20)⟩,(R u104 (R u103 Z2006 103) 104),(R u109 (R u93 Z3151 93) 109),(R (R (R Z4736 u12 12) u72 72) u76 76)⟩,⟨⟨(R Z1195 u88 88),Z6842,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2317 109),Z3579,(R (R Z4968 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z5461,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1443,(R Z7643 u88 88),Z1443,Z1443⟩,(R u49 Z2682 49),(R (R (R Z4103 u12 12) u76 76) u112 112)⟩,⟨⟨Z696,Z5976,Z696,Z696⟩,(R u93 Z1595 93),Z3006,Z4547⟩,⟨⟨(R u20 Z1006 20),Z6668,(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z2157,Z3263,(R Z4802 u72 72)⟩,⟨⟨(R u93 Z1281 93),Z6894,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2338 45),Z3708,(R (R Z4988 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4995 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1304,(R Z6959 u88 88),Z1304,Z1304⟩,Z2382,Z3718⟩,⟨⟨Z308,Z5496,Z308,Z308⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z7667 u88 88),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,Z2734,(R (R Z4115 u12 12) u76 76)⟩,⟨⟨(R Z745 u16 16),Z5988,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u80 Z1644 80),Z3026,(R Z4564 u100 100)⟩,⟨⟨(R u29 Z1044 29),Z6725,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2178,(R u64 Z3271 64),(R Z4858 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5018 u12 12) u76 76) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1348,Z7139,Z1348,Z1348⟩,(R u113 Z2510 113),Z3817⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5640,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,(R u93 Z1495 93),(R u120 (R u103 Z2819 103) 120),Z4314⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6350,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z1761 u100 100) u102 102),Z3046,Z4671⟩,⟨⟨Z1118,Z6799,Z1118,Z1118⟩,Z2236,Z3452,(R (R Z4920 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5046 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1385,(R Z7505 u88 88),Z1385,Z1385⟩,(R u113 Z2552 113),(R Z4007 u72 72)⟩,⟨⟨(R Z508 u76 76),Z5752,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u93 Z1529 93),(R u113 Z2928 113),(R Z4403 u112 112)⟩,⟨⟨Z936,(R Z6472 u88 88),Z936,Z936⟩,(R u109 (R u103 Z1911 103) 109),Z3098,Z4722⟩,⟨⟨Z1154,(R Z6823 u88 88),Z1154,Z1154⟩,(R (R (R Z2290 u76 76) u100 100) u112 112),Z3528,(R (R Z4955 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5265,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1411,(R Z7576 u88 88),Z1411,Z1411⟩,(R u113 Z2612 113),(R (R Z4075 u12 12) u76 76)⟩,⟨⟨(R Z563 u76 76),Z5861,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u29 Z1568 29),Z2987,Z4506⟩,⟨⟨(R u20 Z995 20),Z6574,(R u20 Z995 20),(R u20 Z995 20)⟩,(R u103 Z2016 103),(R Z3206 u128 128),(R (R (R (R Z4741 u12 12) u72 72) u76 76) u100 100)⟩,⟨⟨Z1200,Z6849,Z1200,Z1200⟩,(R u109 Z2323 109),Z3613,(R (R (R Z4974 u12 12) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5001 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1315,(R Z7041 u88 88),Z1315,Z1315⟩,(R u45 Z2395 45),Z3735⟩,⟨⟨(R u103 Z342 103),Z5506,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1477 29),Z7748,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u120 Z2762 120),(R (R Z4120 u12 12) u76 76)⟩,⟨⟨Z750,Z6008,Z750,Z750⟩,(R u49 (R u1 Z1678 1) 49),Z3031,(R Z4593 u102 102)⟩,⟨⟨(R u93 Z1076 93),Z6738,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2184,(R u64 Z3280 64),(R Z4903 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5024 u12 12) u76 76) u102 102) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1355,(R Z7320 u88 88),Z1355,Z1355⟩,(R u113 Z2514 113),Z3868⟩,⟨⟨(R u65 Z446 65),Z5706,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1499 93),(R u120 (R u103 Z2823 103) 120),(R Z4332 u100 100)⟩,⟨⟨Z883,Z6380,Z883,Z883⟩,(R Z1815 u100 100),Z3051,Z4684⟩,⟨⟨Z1127,Z6807,Z1127,Z1127⟩,Z2240,Z3458,(R (R Z4926 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5054 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,(R Z7509 u88 88),Z1390,Z1390⟩,(R u113 Z2556 113),(R Z4047 u72 72)⟩,⟨⟨Z512,(R Z5788 u100 100),Z512,Z512⟩,(R u93 Z1533 93),Z2946,Z4418⟩,⟨⟨Z981,Z6512,Z981,Z981⟩,(R Z1945 u40 40),Z3102,Z4727⟩,⟨⟨Z1167,Z6829,Z1167,Z1167⟩,(R u45 Z2303 45),Z3536,(R (R Z4960 u12 12) u76 76)⟩⟩,⟨⟨⟨Z261,(R Z5306 u112 112),Z261,Z261⟩,⟨(R u20 Z1415 20),Z7590,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u113 Z2616 113),(R (R (R Z4084 u12 12) u76 76) u100 100)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5868 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1582 93),Z2991,Z4531⟩,⟨⟨(R u20 Z999 20),Z6588,(R u20 Z999 20),(R u20 Z999 20)⟩,(R u45 Z2084 45),Z3211,(R (R (R (R Z4746 u12 12) u72 72) u76 76) u112 112)⟩,⟨⟨(R u20 Z1207 20),Z6853,(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u45 Z2330 45),Z3619,(R (R Z4979 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5006 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1329,(R Z7095 u88 88),Z1329,Z1329⟩,(R u109 Z2421 109),Z3758⟩,⟨⟨(R u103 Z346 103),Z5531,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u93 Z1486 93),(R u120 Z2775 120),Z4211⟩,⟨⟨(R u80 Z806 80),Z6024,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u113 (R u65 Z1704 65) 113),Z3035,(R Z4611 u102 102)⟩,⟨⟨Z1091,(R Z6752 u88 88),Z1091,Z1091⟩,Z2199,Z3333,(R (R Z4910 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5036 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1368,(R Z7489 u88 88),Z1368,Z1368⟩,(R u113 Z2519 113),Z3881⟩,⟨⟨Z469,(R Z5738 u112 112),Z469,Z469⟩,(R u29 Z1505 29),(R u120 Z2867 120),Z4358⟩,⟨⟨Z927,(R Z6402 u88 88),Z927,Z927⟩,Z1826,Z3080,(R Z4699 u112 112)⟩,⟨⟨Z1140,Z6812,Z1140,Z1140⟩,Z2244,Z3464,(R (R Z4931 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5099,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1400,Z7522,Z1400,Z1400⟩,Z2575,(R (R Z4054 u12 12) u76 76)⟩,⟨⟨Z555,(R (R Z5802 u102 102) u112 112),Z555,Z555⟩,(R u29 Z1554 29),Z2975,Z4462⟩,⟨⟨(R Z985 u84 84),Z6543,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1949,(R u109 (R u93 Z3141 93) 109),Z4732⟩,⟨⟨Z1173,Z6834,Z1173,Z1173⟩,(R u109 Z2314 109),Z3572,(R (R Z4965 u12 12) u76 76)⟩⟩,⟨⟨⟨Z281,Z5420,Z281,Z281⟩,⟨Z1426,(R Z7637 u88 88),Z1426,Z1426⟩,(R u120 Z2659 120),(R (R Z4099 u12 12) u76 76)⟩,⟨⟨Z671,Z5964,Z671,Z671⟩,(R u93 Z1592 93),Z2997,(R Z4536 u112 112)⟩,⟨⟨(R u20 Z1003 20),Z6656,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u109 Z2122 109),(R Z3259 u128 128),(R (R Z4759 u72 72) u102 102)⟩,⟨⟨Z1215,Z6865,Z1215,Z1215⟩,(R u45 Z2334 45),Z3672,(R (R Z4984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5011 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1335,(R Z7112 u88 88),Z1335,Z1335⟩,(R (R Z2457 u16 16) u40 40),Z3763⟩,⟨⟨Z359,Z5574,Z359,Z359⟩,(R u93 Z1490 93),(R u120 Z2815 120),Z4243⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),Z6080,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,Z1736,Z3042,(R Z4655 u112 112)⟩,⟨⟨Z1111,(R Z6794 u88 88),Z1111,Z1111⟩,Z2215,Z3393,(R (R Z4915 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5041 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1381,Z7496,Z1381,Z1381⟩,(R u49 Z2530 49),(R Z3990 u72 72)⟩,⟨⟨Z492,(R Z5745 u112 112),Z492,Z492⟩,(R u29 Z1509 29),(R (R u120 (R Z2888 u88 88) 120) u128 128),Z4368⟩,⟨⟨(R Z931 u84 84),Z6428,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1833,Z3088,(R Z4704 u112 112)⟩,⟨⟨(R Z1145 u88 88),(R Z6818 u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2253,Z3500,(R (R Z4936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R Z5164 u102 102),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1407,(R Z7567 u88 88),Z1407,Z1407⟩,(R u113 Z2602 113),(R (R Z4066 u12 12) u76 76)⟩,⟨⟨(R Z559 u76 76),(R Z5815 u102 102),(R Z559 u76 76),(R Z559 u76 76)⟩,(R u29 Z1564 29),Z2983,(R Z4494 u112 112)⟩,⟨⟨(R u20 Z991 20),Z6556,(R u20 Z991 20),(R u20 Z991 20)⟩,(R u104 (R u103 Z2008 103) 104),Z3158,(R (R (R Z4737 u12 12) u72 72) u76 76)⟩,⟨⟨(R Z1196 u88 88),Z6843,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2318 109),Z3589,(R (R (R Z4969 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z5463,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1446,(R Z7645 u88 88),Z1446,Z1446⟩,(R u113 Z2708 113),(R (R (R Z4104 u12 12) u76 76) u112 112)⟩,⟨⟨(R u80 Z708 80),Z5978,(R u80 Z708 80),(R u80 Z708 80)⟩,Z1606,Z3009,Z4548⟩,⟨⟨(R u20 Z1007 20),Z6717,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z2158,(R u64 Z3265 64),(R Z4815 u72 72)⟩,⟨⟨(R u93 Z1286 93),Z6903,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2361 109),Z3710,(R (R Z4989 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16031 ok16031)
