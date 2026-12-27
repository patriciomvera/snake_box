import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s40631 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 115457101795695841518534718) (lf 7231862344203410636812) (lf 90117)) (node (lf 7046733833) (lf 1008913530458210348) (lf 1044942872669454404) (lf 7046733833)) (node (lf 17114325175) (lf 9371729710346070769708) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 1062934733740933134) (lf 942181) (lf 942181))) (node (node (lf 13490004103) (lf 3506473) (lf 6789194534027151147028) (lf 13490004103)) (node (lf 105015240155303) (lf 918839882200670272) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933166948361) (lf 8265060175009817395246) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 1130500274633703462) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1946329107) (lf 3359067) (lf 8560036937906308562980) (lf 1946329107)) (node (lf 103916265447589) (lf 1144046255204073539) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716473473078755400) (lf 8265105215404137693238) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192058031) (lf 1130537660042870852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10551816850382935736334) (lf 711654507528044572) (lf 7231952430489609371686) (lf 10551816850382935736334)) (node (lf 499755) (lf 8855401011470265925660) (lf 499755) (lf 499755)) (node (lf 15101272265) (lf 698134917183275016) (lf 15101272265) (lf 15101272265)) (node (lf 16443547829) (lf 6789140484234552836104) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597579) (lf 7584096321) (lf 828739302619283468) (lf 1597579)) (node (lf 15772016811) (lf 1008901980485607470) (lf 1062968266563715152) (lf 15772016811)) (node (lf 614467) (lf 9298023798844391161900) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1044920335634071572) (lf 1892547) (lf 1892547))) (node (node (lf 11610988677) (lf 3359031) (lf 6125057705276382412822) (lf 11610988677)) (node (lf 35737416622125) (lf 1144021520621748288) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044953874296258756) (lf 8264961099116549947444) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726059) (lf 1071947981182058534) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832447049751) (lf 3309923) (lf 828752496758816804) (lf 47832447049751)) (node (lf 31339772698647) (lf 6641602571436743295004) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482261) (lf 7896125303430559924288) (lf 16443482261) (lf 16443482261)) (node (lf 62129856946225) (lf 127553751547984) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1843357) (lf 1008892084880957468) (lf 8707836071577133973542) (lf 1843357)) (node (lf 1564827) (lf 7084333437505344225310) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 891797947497889800) (lf 1728715) (lf 1728715)) (node (lf 17114783975) (lf 8707610875103090622472) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 6125057700878335901710) (lf 13221568645)) (node (lf 130304007577771) (lf 1008905279020490804) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490495621) (lf 9371909854331165917228) (lf 13490495621) (lf 13490495621)) (node (lf 7852564517) (lf 1044920335768289302) (lf 7852564517) (lf 7852564517))) (node (node (lf 1215997190170861574) (lf 3473729) (lf 8781397859094644441110) (lf 1215997190170861574)) (node (lf 12953460909) (lf 1008918479804039244) (lf 12953460909) (lf 12953460909)) (node (lf 59928551661581) (lf 7896125296833490157620) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 1062946279485440048) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3825393685) (lf 3195253) (lf 7969885242734605287460) (lf 3825393685)) (node (lf 135802505339063) (lf 9371729701549977747484) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 8855355999663247949896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7583965233) (lf 1130534364192292972) (lf 7583965233) (lf 7583965233))) (node (node (lf 125905692565637) (lf 864777994370547742) (lf 7969885249331675054128) (lf 125905692565637)) (node (lf 8389107765) (lf 8855256897381701435422) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 1130481581190922252) (lf 15101304989) (lf 15101304989)) (node (lf 16577798361) (lf 8560117987306438590472) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 972855590743834638) (lf 4764917767)) (node (lf 1433647) (lf 963870386754863158) (lf 1433647) (lf 1433647)) (node (lf 8486466154191170060422) (lf 8855256906177794457646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1130512369127571492) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171593) (lf 3375437) (lf 7969876227838769135638) (lf 1171593)) (node (lf 31339638579221) (lf 1144031961552699459) (lf 31339638579221) (lf 31339638579221)) (node (lf 16040648847) (lf 7527136373262611120182) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007368016167116) (lf 1062950677531951160) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1286299) (lf 3416479) (lf 9076770951952484466724) (lf 1286299)) (node (lf 35737953558581) (lf 8265006121918684200988) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 8855446073854818779212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16309182643) (lf 6493920521460625080328) (lf 16309182643) (lf 16309182643))) (node (node (lf 8486322024707295297670) (lf 1144003926154002462) (lf 9002893914660080746552) (lf 8486322024707295297670)) (node (lf 4362592311) (lf 8265060166213724373022) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 137998105182220) (lf 17114603743) (lf 17114603743)) (node (lf 2089211) (lf 1098953083654373384) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1148555360443547838) (lf 8560027917512914272268) (lf 77978150488493595035746308)) (node (lf 7046897673) (lf 1135001672419401772) (lf 9002983993249698086980) (lf 7046897673)) (node (lf 9371810785588483047582) (lf 8855247897879028072492) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942187) (lf 747682760227078164) (lf 942187) (lf 942187))) (node (node (lf 11476770955) (lf 3506477) (lf 8707655917696434176020) (lf 11476770955)) (node (lf 131403519221903) (lf 1008911876090232867) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729796874249) (lf 8265105211006091182126) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 882796796832153638) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12147925139) (lf 3539291) (lf 6789194542823244169252) (lf 12147925139)) (node (lf 134702591025301) (lf 1144052856904466556) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728659) (lf 8855446061760190873654) (lf 1728659) (lf 1728659)) (node (lf 17114718443) (lf 138001997496390) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546511) (lf 819740898585133084) (lf 8560118003799113007142) (lf 10671546511)) (node (lf 1007679) (lf 9298167905236374257692) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 698139315229851656) (lf 1007711) (lf 1007711)) (node (lf 16980549813) (lf 7969732104954111623176) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1089541) (lf 3187075) (lf 972854491232206860) (lf 1089541)) (node (lf 24741897609229) (lf 1135002771931029550) (lf 1108015258624950352) (lf 24741897609229)) (node (lf 1663171) (lf 8265042159511796252716) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1130493676490096662) (lf 1925283) (lf 1925283))) (node (node (lf 13758734477) (lf 3506487) (lf 7305649325995941199894) (lf 13758734477)) (node (lf 62126769446959) (lf 963880277192015907) (lf 62126769446959) (lf 62126769446959)) (node (lf 1044953874296258696) (lf 7379562419573154644020) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1941613) (lf 828759098861748272) (lf 1941613) (lf 1941613))) (node (node (lf 118209782145171) (lf 3309929) (lf 8781478931584518651940) (lf 118209782145171)) (node (lf 65424633159703) (lf 7527046286976412385308) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854691476) (lf 9371864829330008408128) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7584211025) (lf 138004682096720) (lf 7584211025) (lf 7584211025))) (node (node (lf 319523) (lf 1080971123422527516) (lf 9076861025044543668262) (lf 319523)) (node (lf 2056371) (lf 9297942726354516951070) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 972862740790706184) (lf 1663131) (lf 1663131)) (node (lf 16577781943) (lf 7305703361494888349704) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 3260687) (lf 7305649321597894688782) (lf 11074183301)) (node (lf 130304007577765) (lf 1080971125033140276) (lf 130304007577765) (lf 130304007577765)) (node (lf 1630279) (lf 9298239971626505338924) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 747687700647411739) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222791) (lf 3178821) (lf 7969786155846221561878) (lf 11745222791)) (node (lf 1080969475564880044) (lf 1135019267223158860) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306960629957) (lf 9371864822732938641460) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 1098975076504469552) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5973155863) (lf 3162487) (lf 9002902910864219226148) (lf 5973155863)) (node (lf 100617327796375) (lf 8855247889082935050268) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 8855401035659521736776) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856689) (lf 1108016360619688046) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1026919682161262724) (lf 918821190502998046) (lf 1044931877553176624) (lf 1026919682161262724)) (node (lf 12953559221) (lf 7527136360068471586846) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 1130493675819008012) (lf 16980353229) (lf 16980353229)) (node (lf 16443580601) (lf 882780299124572168) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 7969669061156398088212) (lf 11208302727)) (node (lf 26941189316623) (lf 1008913531129298998) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259987013) (lf 7527136368864564609070) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1044925280483049499) (lf 7986798631) (lf 7986798631))) (node (node (lf 11879424137) (lf 3178833) (lf 972859988790345750) (lf 11879424137)) (node (lf 31339638464533) (lf 1080987063388209219) (lf 31339638464533) (lf 31339638464533)) (node (lf 130855441318030) (lf 9298023804341949300790) (lf 130855441318030) (lf 130855441318030)) (node (lf 9298226494919463764140) (lf 1107986673805738040) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1286173) (lf 3359103) (lf 9076843009546522525732) (lf 1286173)) (node (lf 4362543159) (lf 7527172387765978988572) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 9372026965513663807564) (lf 5973401673) (lf 5973401673)) (node (lf 1675407238955417652) (lf 666607517010395144) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 7046750245) (lf 810742501865848876) (lf 1044936275599687736) (lf 7046750245)) (node (lf 4228309039) (lf 8855401012569777553438) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 1130533258238197772) (lf 2089183) (lf 2089183)) (node (lf 8389566573) (lf 8707908112678497615880) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1335429) (lf 8523849825) (lf 9076536751577721241612) (lf 1335429)) (node (lf 10920940896786848202760) (lf 1144021519279570988) (lf 1044943972181082182) (lf 10920940896786848202760)) (node (lf 12953575609) (lf 8264961094718503436332) (lf 12953575609) (lf 12953575609)) (node (lf 106994141370981130044981282) (lf 1130500273425743892) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888517) (lf 3457327) (lf 9076626827968315326484) (lf 24740957888517)) (node (lf 7010555477762724118670) (lf 1080969474624847936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 110514274869385) (lf 8855446057362144362542) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145189) (lf 91269867634726) (lf 16175145189) (lf 16175145189))) (node (node (lf 12147925125) (lf 3440993) (lf 7969786163542802956324) (lf 12147925125)) (node (lf 6936804533563976614036) (lf 6715326497336932417564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443400389) (lf 9372026953419035902006) (lf 16443400389) (lf 16443400389)) (node (lf 140203773452463) (lf 1130531063107223622) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14966841503) (lf 878307490923020316) (lf 9076626837863919976486) (lf 14966841503)) (node (lf 94905178124558540946620442) (lf 9372080982320913285148) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 747682759421771784) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 9002749773083725561864) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1107962482066587660) (lf 1409392645)) (node (lf 59926403915789) (lf 864790088797028387) (lf 9076897092324469669996) (lf 59926403915789)) (node (lf 11953832472922519257092) (lf 7896125292435443646508) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 1130504671606538262) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 3440955) (lf 8781388851895389683734) (lf 7527046286980775231620)) (node (lf 7583834161) (lf 1080973874818842696) (lf 7583834161) (lf 7583834161)) (node (lf 13758980235) (lf 8855301945472603127860) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 891809493645049904) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782145159) (lf 3309933) (lf 882795692287361060) (lf 118209782145159)) (node (lf 93696104703966975552176150) (lf 9297933718055750565916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 9371909865326282195008) (lf 1761367) (lf 1761367)) (node (lf 62129722695761) (lf 1062968269717995608) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1400995) (lf 1144003926019784732) (lf 7969822198936891752496) (lf 1400995)) (node (lf 9224227824150015983770) (lf 8264952079822667284510) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 1062934733338279944) (lf 8389402717) (lf 8389402717)) (node (lf 135805995245751) (lf 8707655911099364409352) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1105927) (lf 3408153) (lf 8707601871202370748430) (lf 1105927)) (node (lf 130304812884133) (lf 1144013272338382900) (lf 130304812884133) (lf 130304812884133)) (node (lf 12027736542807803314182) (lf 7527082325669036064814) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 792723704772952100) (lf 15906676901) (lf 15906676901))) (node (node (lf 1433743) (lf 3293509) (lf 9002803823975835500566) (lf 1433743)) (node (lf 7717953587) (lf 1144026468625399884) (lf 7717953587) (lf 7717953587)) (node (lf 1062962225558880396) (lf 9371909858729212428340) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057823917) (lf 1130511270958104632) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5973155849) (lf 3277175) (lf 1062939679261327396) (lf 5973155849)) (node (lf 135801968320663) (lf 7527091322972686172188) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 9298167929425630068808) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507124990128) (lf 630578719991365640) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6912598055) (lf 1008895937332641822) (lf 8707836077074692112432) (lf 6912598055)) (node (lf 12685058221) (lf 9298023791147809767454) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 792718755963994124) (lf 6510338135) (lf 6510338135)) (node (lf 135256306679992) (lf 9002893888271801679880) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 7231862348601457147924) (lf 13355835527)) (node (lf 25841409253391) (lf 1135007172595253302) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453641) (lf 9298023799943902789678) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1062939679260966939) (lf 15638257863) (lf 15638257863))) (node (node (lf 1204243) (lf 3359063) (lf 8781695096670051434518) (lf 1204243)) (node (lf 64324987297813) (lf 1135030264486920288) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 8855337975369133785142) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291503) (lf 138001863278660) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10478164998020038606868) (lf 3473791) (lf 6789194543922755797030) (lf 10478164998020038606868)) (node (lf 466997) (lf 9298059818845317169180) (lf 466997) (lf 466997)) (node (lf 14564384969) (lf 9371954913417183887446) (lf 14564384969) (lf 14564384969)) (node (lf 2007283) (lf 6124994647185017716744) (lf 2007283) (lf 2007283))) (node (node (lf 3825524745) (lf 900814494413422636) (lf 9002983986652628320312) (lf 3825524745)) (node (lf 8523341871) (lf 9298167906335885885470) (lf 8523341871) (lf 8523341871)) (node (lf 6510338129) (lf 1130493675953225742) (lf 6510338129) (lf 6510338129)) (node (lf 139104664527037) (lf 9003083039456151584776) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1335431) (lf 8523620417) (lf 8707610877302113878028) (lf 1335431)) (node (lf 11745468587) (lf 864786796906020910) (lf 9002983994349209714758) (lf 11745468587)) (node (lf 12953526449) (lf 7379562415175108132908) (lf 12953526449) (lf 12953526449)) (node (lf 1876163) (lf 891797948303196180) (lf 1876163) (lf 1876163))) (node (node (lf 10537246859) (lf 3391797) (lf 891794095449096212) (lf 10537246859)) (node (lf 8781505959783715618958) (lf 1135012667535679552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906181) (lf 9372026949020989390894) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 1044926383417786406) (lf 1925227) (lf 1925227))) (node (node (lf 5838659603) (lf 3162467) (lf 9002803831672416895012) (lf 5838659603)) (node (lf 9002857884217955877012) (lf 8855148809891132719132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564237461) (lf 8265042170506912530496) (lf 14564237461) (lf 14564237461)) (node (lf 1974385) (lf 1130537660177088582) (lf 1974385) (lf 1974385))) (node (node (lf 1581215) (lf 918820090991370268) (lf 972868784883367974) (lf 1581215)) (node (lf 1548443) (lf 8855211861385427648542) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 828747552714588168) (lf 1827027) (lf 1827027)) (node (lf 113039213249465437307715638) (lf 7231871349203642138632) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 6051207674188580175886) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 900827139937992756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758963909) (lf 9371864818334892130348) (lf 13758963909) (lf 13758963909)) (node (lf 7852630117) (lf 85222218137622) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448981879698046982) (lf 3350935) (lf 6789149499130388987926) (lf 9961448981879698046982)) (node (lf 132503030849709) (lf 1144024269602144328) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928820162629) (lf 8265042163909842763828) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630988) (lf 972874286937866288) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 963870385950048390) (lf 3285391) (lf 8781532974780047196196) (lf 963870385950048390)) (node (lf 101717107957911) (lf 7527055294175667142684) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907527) (lf 9298239982621621616704) (lf 65427317907527) (lf 65427317907527)) (node (lf 62129722499121) (lf 1130533264412213352) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3020201989) (lf 810737553727979550) (lf 7969876242132420296752) (lf 3020201989)) (node (lf 4362575901) (lf 7084369466302363254814) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 1098963530357309448) (lf 8389369885) (lf 8389369885)) (node (lf 9372058511608756486326) (lf 7231952413996934955016) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4764803079) (lf 3391773) (lf 6494001589552452780046) (lf 4764803079)) (node (lf 8707655931444491223180) (lf 864791188510081078) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15503794375) (lf 9371756733043346669614) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 1130504672546062372) (lf 1892455) (lf 1892455))) (node (node (lf 11745353871) (lf 3227975) (lf 8560117995003019984918) (lf 11745353871)) (node (lf 16308953267) (lf 1080981571400237142) (lf 16308953267) (lf 16308953267)) (node (lf 16040681671) (lf 9298239976024551850036) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590605) (lf 138001057972280) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1261056277933637640) (lf 3187075) (lf 8560262117887677497380) (lf 1261056277933637640)) (node (lf 9076626847213796245654) (lf 9371765730346996776988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 9372081006510169096264) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913395) (lf 8559928836122088685576) (lf 7986913395) (lf 7986913395))) (node (node (lf 819750800901554310) (lf 1080971123556745246) (lf 882806687403638840) (lf 819750800901554310)) (node (lf 16980091053) (lf 8855337962174994251806) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 1130511268005314572) (lf 6376054815) (lf 6376054815)) (node (lf 134155989614776) (lf 9002902895471056437256) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1122313) (lf 3326247) (lf 8560027921910960783380) (lf 1122313)) (node (lf 91277957943850287122169894) (lf 1144014369366499382) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933703852101) (lf 8855337970971087274030) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 1130534359360454692) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3539287) (lf 7231871364596804927524) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 1135039058432458864) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1513262256791060552) (lf 8265060179407863906358) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16175194347) (lf 1062957274601717828) (lf 16175194347) (lf 16175194347))) (node (node (lf 12684861589) (lf 3244417) (lf 7969786164642314584102) (lf 12684861589)) (node (lf 12953526455) (lf 8855355975473992138780) (lf 12953526455) (lf 12953526455)) (node (lf 14564384969) (lf 9298240000213807661152) (lf 14564384969) (lf 14564384969)) (node (lf 16980549861) (lf 8707538817509052563464) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288637449) (lf 963864884029186092) (lf 7969885260326791331908) (lf 3288637449)) (node (lf 12953575583) (lf 9372080983420424912926) (lf 12953575583) (lf 12953575583)) (node (lf 15101305049) (lf 882790748645785614) (lf 15101305049) (lf 15101305049)) (node (lf 1139548160517701820) (lf 6789077436038792790028) (lf 1139548160517701820) (lf 1139548160517701820)))))) (node (node (node (node (node (lf 286725) (lf 140204310388927) (lf 7305649320498383061004) (lf 286725)) (node (lf 3825606665) (lf 1080958479508570156) (lf 1062957271447371844) (lf 3825606665)) (node (lf 12819226783) (lf 7084360466799689891884) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 1130533258372415502) (lf 827427) (lf 827427))) (node (node (lf 13490004101) (lf 3375405) (lf 7305703368091958116372) (lf 13490004101)) (node (lf 97318524477583) (lf 918841539252813888) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259970569) (lf 8855355985369596788782) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 828753601303609382) (lf 1908841) (lf 1908841))) (node (node (lf 3557007381) (lf 3391835) (lf 8707610890496253411364) (lf 3557007381)) (node (lf 103916265447573) (lf 1144046259834699888) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 8855401025763917086774) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 1107993270875504708) (lf 17114734831) (lf 17114734831))) (node (node (lf 10551960965571011592206) (lf 774708756574732316) (lf 7305739406784581795878) (lf 10551960965571011592206)) (node (lf 516147) (lf 9298122869240100470812) (lf 516147) (lf 516147)) (node (lf 778333) (lf 1130480481410842632) (lf 778333) (lf 778333)) (node (lf 2007221) (lf 7231862342004387381256) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1335443) (lf 1729451534465237088) (lf 8707691942095406694412) (lf 1335443)) (node (lf 8633859947400709554314) (lf 1008913530592428078) (lf 1098997064119550032) (lf 8633859947400709554314)) (node (lf 680003) (lf 9371810775139363586092) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1062934734143586324) (lf 1892515) (lf 1892515))) (node (node (lf 13758472325) (lf 3408183) (lf 6493992586751244533782) (lf 13758472325)) (node (lf 62125695688749) (lf 918844280247222307) (lf 62125695688749) (lf 62125695688749)) (node (lf 972888033719779464) (lf 8855256909476329340980) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 1130534359494672422) (lf 16040943819) (lf 16040943819))) (node (node (lf 84023517546408279781031942) (lf 3178857) (lf 7969822192339821985828) (lf 84023517546408279781031942)) (node (lf 65424767508519) (lf 6715389547731715719196) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443285653) (lf 8265060184905422045248) (lf 16443285653) (lf 16443285653)) (node (lf 7584211049) (lf 138004279394384) (lf 7584211049) (lf 7584211049))) (node (node (lf 1843393) (lf 1008913529384468508) (lf 9002983976757023670310) (lf 1843393)) (node (lf 2056383) (lf 7379481342685233922078) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 1130512367248523272) (lf 2056403) (lf 2056403)) (node (lf 17114783959) (lf 9002758780282980319240) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 10000375941) (lf 3162383) (lf 6493992582353198022670) (lf 10000375941)) (node (lf 130303739125925) (lf 1008913530995081268) (lf 130303739125925) (lf 130303739125925)) (node (lf 15369609413) (lf 8855446056262632734764) (lf 15369609413) (lf 15369609413)) (node (lf 6778560549) (lf 1071941933532561430) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480971) (lf 3506497) (lf 9076545764274534137878) (lf 10671480971)) (node (lf 132504104607917) (lf 1080976068271767587) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344827939109294114947140) (lf 8265060178308352278580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873101) (lf 1130533260654116912) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5972877333) (lf 3228021) (lf 8560181053094384680996) (lf 5972877333)) (node (lf 101717107859607) (lf 7084360458003596869660) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 9298077857433082495048) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192107241) (lf 1108015261108060268) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 810742502000967812) (lf 878307491057238046) (lf 8707755012281399296048) (lf 810742502000967812)) (node (lf 4094009373) (lf 9297978755151535980574) (lf 4094009373) (lf 4094009373)) (node (lf 1810637) (lf 698139315498287116) (lf 1810637) (lf 1810637)) (node (lf 16577798329) (lf 8707691939896383438856) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 9076861011850404134926) (lf 4765048839)) (node (lf 26941189349415) (lf 963877534855512118) (lf 26941189349415) (lf 26941189349415)) (node (lf 1646665) (lf 9297978763947629002798) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 90170356006948) (lf 7986864231) (lf 7986864231))) (node (node (lf 11879440521) (lf 3391821) (lf 8707745990788493377558) (lf 11879440521)) (node (lf 64325255864371) (lf 1144031966183538774) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040845455) (lf 7896071254737473241142) (lf 16040845455) (lf 16040845455)) (node (lf 9298240007368016167084) (lf 1130533261190987832) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1302683) (lf 3473789) (lf 8707908128071660404772) (lf 1302683)) (node (lf 3825655861) (lf 8855301932278463594524) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 9298167931624653324364) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 6789068426640514777096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3288653861) (lf 1144001175226966046) (lf 8560181064089500958776) (lf 3288653861)) (node (lf 4362592303) (lf 9298077834343338311710) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 1044920335097200652) (lf 1827031) (lf 1827031)) (node (lf 2056435) (lf 8560262102494514708488) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1106053) (lf 1148555359906676926) (lf 8707601870102859120652) (lf 1106053)) (node (lf 10920724719606016802824) (lf 1135014320024813612) (lf 9076861041537218084932) (lf 10920724719606016802824)) (node (lf 1581121) (lf 9297969755648862617644) (lf 1581121) (lf 1581121)) (node (lf 876611) (lf 1130494775867523092) (lf 876611) (lf 876611))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 9002803822876323872788) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 1008911880586788928) (lf 131403384971431) (lf 131403384971431)) (node (lf 57730333745161) (lf 8855401021365870575662) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145191) (lf 1130511269750145062) (lf 16175145191) (lf 16175145191))) (node (node (lf 99516339626117) (lf 3318163) (lf 7231916400593078714404) (lf 99516339626117)) (node (lf 103915996881045) (lf 6346391615862070296604) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 9298167919530025418806) (lf 16309215443) (lf 16309215443)) (node (lf 140203773485231) (lf 972886381565771846) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12819095703) (lf 878301993364799516) (lf 8707691956389057855526) (lf 12819095703)) (node (lf 417835) (lf 9371954881531346681884) (lf 417835) (lf 417835)) (node (lf 680011) (lf 698140414741495816) (lf 680011) (lf 680011)) (node (lf 16443547829) (lf 8560027915313891016712) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 872488965) (lf 3195139) (lf 1044912086343876620) (lf 872488965)) (node (lf 26941055082509) (lf 1144009973803499566) (lf 9076861052532334362712) (lf 26941055082509)) (node (lf 1728707) (lf 8855337969871575646252) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 747682760361295894) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049477) (lf 3522871) (lf 738672807629848598) (lf 95118293049477)) (node (lf 4362477613) (lf 963880284506996808) (lf 4362477613) (lf 4362477613)) (node (lf 1044953874296242312) (lf 7527136372163099492404) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792478797) (lf 1130504673351368752) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615985488007) (lf 3342697) (lf 9002839860469435924516) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 7895981168451274506268) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098997070428668052) (lf 8265105220901695832128) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7584210993) (lf 138005084799056) (lf 7584210993) (lf 7584210993))) (node (node (lf 417827) (lf 1134996726765027356) (lf 7231952435987167510576) (lf 417827)) (node (lf 1400987) (lf 9371729702649489375262) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 1130522262853320712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577650871) (lf 792708306576998408) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221666949) (lf 3293455) (lf 738668409583337486) (lf 13221666949)) (node (lf 130304812916909) (lf 1135006073083625524) (lf 130304812916909) (lf 130304812916909)) (node (lf 47833655336967) (lf 9372026947921477763116) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638241445) (lf 747687708499165220) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171591) (lf 3195205) (lf 8560081966206000955414) (lf 1171591)) (node (lf 1466419) (lf 1135019269370642508) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 8265105214304626065460) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1107982275759226928) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825377289) (lf 3211639) (lf 9076689887159191650340) (lf 3825377289)) (node (lf 135801968418983) (lf 9297969746852769595420) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415255) (lf 9298122893429356281928) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990184) (lf 6051162634893771505672) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 8412526040113556504708) (lf 963859941058854942) (lf 1062946276331094064) (lf 8412526040113556504708)) (node (lf 12953559213) (lf 7896071241543333707806) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 747674506507804684) (lf 14832738461) (lf 14832738461)) (node (lf 16443449529) (lf 7969876220142187741192) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 6125057704176870785044) (lf 13355786375)) (node (lf 61026184060967) (lf 1080963977066709046) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 7896071250339426730030) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1044925283906158628) (lf 6912794663) (lf 6912794663))) (node (node (lf 1450125) (lf 3211601) (lf 1044917583902015510) (lf 1450125)) (node (lf 64325255864357) (lf 1080987068958376032) (lf 64325255864357) (lf 64325255864357)) (node (lf 130856783528078) (lf 9371810780636921724982) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298240007367613317292) (lf 891820488761327684) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 33537050976269) (lf 3383707) (lf 8781713118765142343716) (lf 33537050976269)) (node (lf 466999) (lf 7896107269240841109532) (lf 466999) (lf 466999)) (node (lf 6510288969) (lf 9372081008709192351820) (lf 6510288969) (lf 6510288969)) (node (lf 1675403390463279156) (lf 7969660047360073564168) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 3825606695) (lf 864785697394393132) (lf 1062950674377605176) (lf 3825606695)) (node (lf 4228309023) (lf 9298122870339612098590) (lf 4228309023) (lf 4228309023)) (node (lf 1826975) (lf 1130537656284774412) (lf 1826975) (lf 1826975)) (node (lf 8389501021) (lf 9003056017858387312648) (lf 8389501021) (lf 8389501021))))) (node (node (node (node (lf 1597573) (lf 8523849793) (lf 6494001588452941152268) (lf 1597573)) (node (lf 10920940896786848186376) (lf 810743601377476654) (lf 1062958370958999622) (lf 10920940896786848186376)) (node (lf 12953575601) (lf 8855256905078282829868) (lf 12953575601) (lf 12953575601)) (node (lf 1892581) (lf 828747553519894548) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3506479) (lf 7305793440084505690132) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 1080969471201927232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668906183) (lf 9298167915131978907694) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 137999850012710) (lf 15638241481) (lf 15638241481))) (node (node (lf 810733704834072708) (lf 3490145) (lf 8560081973902582349860) (lf 810733704834072708)) (node (lf 9002857885867424759972) (lf 7379409283991684235292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14161584277) (lf 9372080996614564446262) (lf 14161584277) (lf 14161584277)) (node (lf 16040911023) (lf 1130533262130511942) (lf 16040911023) (lf 16040911023))) (node (node (lf 8191210140077751713934) (lf 900805692213190684) (lf 8707745999584586399782) (lf 8191210140077751713934)) (node (lf 1564861) (lf 6641602572536254922782) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1130494775062216712) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386390102) (lf 9076536749378697986056) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 9076861010750892507148) (lf 2483134469)) (node (lf 90671650296583557193433100) (lf 864790095440904244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 882790749182656534) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3473723) (lf 9002749780780306956310) (lf 1171471)) (node (lf 11216124835161333678124) (lf 1135017068199903304) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1925323) (lf 9298023803242437673012) (lf 1925323) (lf 1925323)) (node (lf 62129722466349) (lf 1130512369932877872) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 819742003734659206) (lf 3342701) (lf 7969876235535350530084) (lf 819742003734659206)) (node (lf 93696104730989123407757334) (lf 9371720694350722990108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 8855446067257749012544) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722695729) (lf 1130533263338471512) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1466531) (lf 1144000075715338268) (lf 8560118009296671146032) (lf 1466531)) (node (lf 1548349) (lf 8855247890182446678046) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 1130533257969762312) (lf 6510321693) (lf 6510321693)) (node (lf 140204310323415) (lf 8781442887394336833544) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 8781388847497343172622) (lf 1006706695)) (node (lf 130303739076749) (lf 1144013269854871604) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 8264952088618760306734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 1130500274499485732) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222795) (lf 3342661) (lf 9076590800270807924758) (lf 11745222795)) (node (lf 12282405043) (lf 1008923970718318659) (lf 12282405043) (lf 12282405043)) (node (lf 1062970472097464460) (lf 8855446060660679245876) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091597) (lf 891813891691561016) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1261038683465875464) (lf 3309943) (lf 1071946878650286116) (lf 1261038683465875464)) (node (lf 7010591510958326464662) (lf 8264961085922410414108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 9371954905720602493000) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507124957360) (lf 8707493781512778776584) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 88859811120685952352403462) (lf 1008893184392585246) (lf 8707908134668730171440) (lf 88859811120685952352403462)) (node (lf 12685058205) (lf 9371810767442782191646) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 1130500272888872972) (lf 8523620447) (lf 8523620447)) (node (lf 135256306548920) (lf 891787498379329544) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 11208417415) (lf 3326245) (lf 7305649324896429572116) (lf 11208417415)) (node (lf 61026049810447) (lf 1135007169977540662) (lf 61026049810447) (lf 61026049810447)) (node (lf 57730333745223) (lf 9371810776238875213870) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 1062939682415673380) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 3408215) (lf 9076861016248450646038) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 1144037461594194016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843418185) (lf 9298059833138968330294) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995246) (lf 1130522266879852612) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10478164998020038606860) (lf 3506559) (lf 7231916401692590342182) (lf 10478164998020038606860)) (node (lf 532537) (lf 9371846795140289593372) (lf 532537) (lf 532537)) (node (lf 1777879) (lf 9298239994716249522262) (lf 1777879) (lf 1777879)) (node (lf 16443662517) (lf 6493929528659879837704) (lf 16443662517) (lf 16443662517))) (node (node (lf 7046897703) (lf 900827139401121836) (lf 8707908139066776682552) (lf 7046897703)) (node (lf 8523341855) (lf 9371954882630858309662) (lf 8523341855) (lf 8523341855)) (node (lf 6510321753) (lf 1130494775464869902) (lf 6510321753) (lf 6510321753)) (node (lf 1139548161054703836) (lf 6051171644292049518604) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1597575) (lf 8389533793) (lf 792710505600253964) (lf 1597575)) (node (lf 11611234443) (lf 864786790463569966) (lf 9076861042636729712710) (lf 11611234443)) (node (lf 869299194305118384) (lf 7896071249239915102252) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 85222083919892) (lf 1876131) (lf 1876131))) (node (node (lf 11610988683) (lf 3424565) (lf 8560181044298291658772) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 1135014321366990912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119310502109321) (lf 9372080992216517935150) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 1130531060959739942) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691241495) (lf 3195235) (lf 9076590807967389319204) (lf 3691241495)) (node (lf 9002857885867424645268) (lf 9297870667660967264284) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449493) (lf 8855337980866691924032) (lf 16443449493) (lf 16443449493)) (node (lf 62129856946281) (lf 1130538759688732742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1843359) (lf 918841536836894748) (lf 1044926379995037734) (lf 1843359)) (node (lf 2056381) (lf 9297933719155262193694) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1130504670667014152) (lf 1827019) (lf 1827019)) (node (lf 17114783987) (lf 747672310303211528) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 6124994650483552600078) (lf 9463472261)) (node (lf 90673421238057828838834188) (lf 963869287243235380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 125907840344261) (lf 8265105209906579554348) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 137998776270870) (lf 7315693637) (lf 7315693637))) (node (node (lf 1215988393071165446) (lf 3375425) (lf 747680006884605974) (lf 1215988393071165446)) (node (lf 12953460911) (lf 963882476215304259) (lf 12953460911) (lf 12953460911)) (node (lf 44535388872717) (lf 8855337974269622157364) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824881924623630630956) (lf 1130522265537675312) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 963870386419851398) (lf 3309935) (lf 9002893903664964468772) (lf 963870386419851398)) (node (lf 135802102669491) (lf 8264925057125391384604) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 9372026958916594040896) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584161873) (lf 1071984265065775208) (lf 7584161873) (lf 7584161873))) (node (node (lf 88255274414894044026257412) (lf 819741998096760862) (lf 8707746005082144538672) (lf 88255274414894044026257412)) (node (lf 8389140541) (lf 7379517371482252951582) (lf 8389140541) (lf 8389140541)) (node (lf 1843421) (lf 1130537656016338952) (lf 1843421) (lf 1843421)) (node (lf 16577896681) (lf 7305739390291907379208) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1543626759) (lf 3440925) (lf 6789149494732342476814) (lf 1543626759)) (node (lf 8707709976289488486540) (lf 878307492667850806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490512007) (lf 7084369475098456277038) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 882795697320525860) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722761) (lf 3260743) (lf 8707691947592964833302) (lf 9597722761)) (node (lf 8929043885775664726162) (lf 1135024764781297750) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13624729743) (lf 9372026952319524274228) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590573) (lf 972878684984377400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1261056277933621256) (lf 3219847) (lf 8707836070477622345764) (lf 1261056277933621256)) (node (lf 9076653869361651826838) (lf 7379562406379015110684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 8855401037858544992332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 5534689829625983565832) (lf 16577896691) (lf 16577896691))) (node (node (lf 1035927981531652258) (lf 1134996726899245086) (lf 7969876246530466807864) (lf 1035927981531652258)) (node (lf 16980091037) (lf 9298059819944828796958) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 891797947766325260) (lf 8523603999) (lf 8523603999)) (node (lf 1024123) (lf 972852292208951304) (lf 1024123) (lf 1024123)))) (node (node (node (lf 73735) (lf 3408169) (lf 6494001592850987663380) (lf 73735)) (node (lf 91277957943850287122169870) (lf 1144021519950659638) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874309) (lf 9298059828740921819182) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1107975678689460260) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 3178841) (lf 7305658340891777351716) (lf 14161207443)) (node (lf 101716973740197) (lf 1135039055815114819) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513271052884082760) (lf 8855355989767643299894) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507192090799) (lf 1130533261996294212) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14832345237) (lf 3309953) (lf 8560081975002093977638) (lf 14832345237)) (node (lf 12953526453) (lf 9298077833243826683932) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 9372026976508780085344) (lf 15101272265) (lf 15101272265)) (node (lf 2072821) (lf 9076473698983914684424) (lf 2072821) (lf 2072821))) (node (node (lf 7046832165) (lf 963877534184423468) (lf 8560181070686570725444) (lf 7046832165)) (node (lf 17114341567) (lf 7527055302971760164908) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095064) (lf 1130511268139532302) (lf 123709958095064) (lf 123709958095064)) (node (lf 9335178535360133824700) (lf 6125057699778824273932) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 90119) (lf 1148555360443678942) (lf 738667310071709708) (lf 90119)) (node (lf 7046897713) (lf 1080971124496269356) (lf 8560262135479863541828) (lf 7046897713)) (node (lf 17114325167) (lf 7527082324569524437036) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 698140415546802196) (lf 942183) (lf 942183))) (node (node (lf 109960357789828) (lf 3391789) (lf 7969786154746709934100) (lf 109960357789828)) (node (lf 131403519221927) (lf 963875884313002048) (lf 131403519221927) (lf 131403519221927)) (node (lf 57730333810761) (lf 9298077843139431333934) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274569) (lf 1130504672680280102) (lf 7047274569) (lf 7047274569))) (node (node (lf 99516339626131) (lf 3440987) (lf 8781397866791225835556) (lf 99516339626131)) (node (lf 101716973625493) (lf 1144052854756982908) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761491) (lf 9298122883533751631926) (lf 1761491) (lf 1761491)) (node (lf 140203907735727) (lf 1130538759554515012) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10551960982613777399830) (lf 783715955829489692) (lf 828753596270444582) (lf 10551960982613777399830)) (node (lf 516139) (lf 9371909845535072895004) (lf 516139) (lf 516139)) (node (lf 761939) (lf 698136016694919176) (lf 761939) (lf 761939)) (node (lf 16980549861) (lf 7305649318299359805448) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597587) (lf 1729451533659799616) (lf 882782498147827724) (lf 1597587)) (node (lf 1417261) (lf 1080959579020197934) (lf 1062977062656868432) (lf 1417261)) (node (lf 1614019) (lf 7527172396562072010796) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1071941933398343700) (lf 1990891) (lf 1990891))) (node (node (lf 11611119757) (lf 3424567) (lf 6789140491931134230550) (lf 11611119757)) (node (lf 4362477615) (lf 918844286085726280) (lf 4362477615) (lf 4362477615)) (node (lf 1044945627757707400) (lf 9297978767246163886132) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 1107976778201088038) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615985488019) (lf 3211625) (lf 8560118002699601379364) (lf 100615985488019)) (node (lf 65424767508503) (lf 7084324429206577840156) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269854691524) (lf 8855355995265201438784) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 62129856913489) (lf 129752774836304) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 123158188507292) (lf 1080953531236483100) (lf 8707908129171172032550) (lf 123158188507292)) (node (lf 1466539) (lf 8264925058224903012382) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 85221278613512) (lf 1728667) (lf 1728667)) (node (lf 17114783927) (lf 6789194527430081380360) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074117765) (lf 3211535) (lf 6789140487533087719438) (lf 11074117765)) (node (lf 103915728511141) (lf 1080962877555081268) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758931077) (lf 9298167914032467279916) (lf 13758931077) (lf 13758931077)) (node (lf 15906709733) (lf 1098963531296833558) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222795) (lf 3522881) (lf 6789194535126662774806) (lf 11745222795)) (node (lf 16174686381) (lf 1080976071694614604) (lf 16174686381) (lf 16174686381)) (node (lf 100344827939107644646129676) (lf 8855355988668131672116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873069) (lf 1071953478740197424) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3825393673) (lf 3277173) (lf 8707755005684329529380) (lf 3825393673)) (node (lf 135802102669479) (lf 7379508363183486566428) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 9371864833728054919240) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192107185) (lf 1130538762238869612) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1026919682631049378) (lf 900806791725080606) (lf 9002902917461288992816) (lf 1026919682631049378)) (node (lf 8389107757) (lf 9371765731446508404766) (lf 8389107757) (lf 8389107757)) (node (lf 2072797) (lf 698140415009931276) (lf 2072797) (lf 2072797)) (node (lf 16577667257) (lf 9002839845076273135624) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 6493929535256949604372) (lf 9597689991)) (node (lf 26941189349391) (lf 1008906383028650038) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120453701) (lf 9371765740242601426990) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 137999715794980) (lf 7449927751) (lf 7449927751))) (node (node (lf 1450127) (lf 3457357) (lf 891795194960723990) (lf 1450127)) (node (lf 64324987412517) (lf 1080987063388209187) (lf 64324987412517) (lf 64324987412517)) (node (lf 130856783528134) (lf 8265006136212335362102) (lf 130856783528134) (lf 130856783528134)) (node (lf 8855504637150434525356) (lf 1071957876786708536) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269907) (lf 3506557) (lf 8781695104366632828964) (lf 1269907)) (node (lf 3825655861) (lf 9298023790048298139676) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 9371954907919625748556) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 7231790284410349322248) (lf 2007157) (lf 2007157))) (node (node (lf 3825524773) (lf 1144021518340046878) (lf 9002902921859335503928) (lf 3825524773)) (node (lf 4362592287) (lf 9371864810638310735902) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 1130531059214909452) (lf 17114587351) (lf 17114587351)) (node (lf 2056427) (lf 8707836055084459556872) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1138821) (lf 9408965512754617893054) (lf 8781388846397831544844) (lf 1138821)) (node (lf 10920940896786848202788) (lf 1144008874291871788) (lf 9003083072441500418116) (lf 10920940896786848202788)) (node (lf 4362543153) (lf 9371756731943835041836) (lf 4362543153) (lf 4362543153)) (node (lf 942147) (lf 792718756500865044) (lf 942147) (lf 942147))) (node (node (lf 1155085) (lf 3408175) (lf 9076590799171296296980) (lf 1155085)) (node (lf 131404458746023) (lf 1008911876090257472) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502125765) (lf 9298122879135705120814) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789404873) (lf 891803996086911014) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10537312389) (lf 3375457) (lf 7305703376888051138596) (lf 10537312389)) (node (lf 134702859460757) (lf 6420178592157042720796) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 9371954895824997842998) (lf 14430134419) (lf 14430134419)) (node (lf 16040943791) (lf 1130522267014070342) (lf 16040943791) (lf 16040943791))) (node (node (lf 14966579351) (lf 864780749122306076) (lf 8781478932684030279718) (lf 14966579351)) (node (lf 417819) (lf 9298239962830412316700) (lf 417819) (lf 417819)) (node (lf 104576584825608356753915930) (lf 738675560167014408) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023543) (lf 8707601867903835865096) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1062926485121794060) (lf 1409359877)) (node (lf 59926672416805) (lf 1144009971319988270) (lf 9076861061328427384936) (lf 59926672416805)) (node (lf 1613893) (lf 9298059827641410191404) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 792718756635082774) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093893) (lf 3359035) (lf 7969732112650693017622) (lf 112710479093893)) (node (lf 7583703085) (lf 1008916280780783688) (lf 7583703085) (lf 7583703085)) (node (lf 1679563) (lf 7896071253637961613364) (lf 1679563) (lf 1679563)) (node (lf 68726792478765) (lf 882802294390292528) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118208171532423) (lf 3195245) (lf 9076626836764408348708) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 8264916049926136627228) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269451923604) (lf 8855401031261475225664) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 62129856716849) (lf 138005219033168) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1351843) (lf 1134992876326379548) (lf 7305739412282139934768) (lf 1351843)) (node (lf 2056363) (lf 7084360459103108497438) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 1044920334828765192) (lf 1810525) (lf 1810525)) (node (lf 140204310421719) (lf 7969786148149640167432) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221798021) (lf 3326223) (lf 7969732108252646506510) (lf 13221798021)) (node (lf 130304007577741) (lf 1135006070465912884) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027736550504451858498) (lf 9372080991117006307372) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443613413) (lf 747687706351681572) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745353871) (lf 3227973) (lf 8707655918795945803798) (lf 11745353871)) (node (lf 3691421747) (lf 1144026466477916236) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472097464516) (lf 8855401024664405458996) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091621) (lf 1130538758212337712) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5972860937) (lf 3228023) (lf 972867685371740196) (lf 5972860937)) (node (lf 135801968418967) (lf 9371756723147742019612) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 9371909869724328706120) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085498367919587504) (lf 6124949611188743929864) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1368103) (lf 963857187447791646) (lf 1098975073886928944) (lf 1368103)) (node (lf 12953559197) (lf 8265006123018195828766) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 747682759690207244) (lf 16980353181) (lf 16980353181)) (node (lf 15638143161) (lf 8560172030501967134728) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 6493992585651732906004) (lf 10134610055)) (node (lf 34637904994319) (lf 1080963973643788342) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933703852103) (lf 8265006131814288850990) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 1044925281758674980) (lf 16040927463) (lf 16040927463))) (node (node (lf 1450121) (lf 3244369) (lf 1071939182068891670) (lf 1450121)) (node (lf 64325255864341) (lf 1135030262339436640) (lf 64325255864341) (lf 64325255864341)) (node (lf 130856783495310) (lf 7896107283534492270646) (lf 130856783495310) (lf 130856783495310)) (node (lf 1957999) (lf 1130512371275055172) (lf 1957999) (lf 1957999))) (node (node (lf 10478020865789331144716) (lf 3408255) (lf 9076861023945032040484) (lf 10478020865789331144716)) (node (lf 4362543157) (lf 8265042150715703230492) (lf 4362543157) (lf 4362543157)) (node (lf 1549291054346977352) (lf 8855446079352376918102) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1675407238955302964) (lf 8707529810309797806088) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 3288653833) (lf 864785690951942188) (lf 1098979471933440056) (lf 3288653833)) (node (lf 8523341879) (lf 9371909846634584522782) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 698140415144149006) (lf 17114587295) (lf 17114587295)) (node (lf 114852565098911132447113276) (lf 9003074032256896827400) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138823) (lf 8523751521) (lf 6789149493632830849036) (lf 1138823)) (node (lf 1400875) (lf 819750794189783086) (lf 8560262136579375169606) (lf 1400875)) (node (lf 12953559225) (lf 9297978762848117375020) (lf 12953559225) (lf 12953559225)) (node (lf 1925349) (lf 828743703551475732) (lf 1925349) (lf 1925349))) (node (node (lf 9887652997285959254020) (lf 3244337) (lf 882786896194338836) (lf 9887652997285959254020)) (node (lf 8781442908838841073806) (lf 1080971125838446656) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119310502125705) (lf 9371954891426951331886) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175145161) (lf 972868789379727398) (lf 16175145161) (lf 16175145161))) (node (node (lf 1237015) (lf 3514795) (lf 8707655926492527198244) (lf 1237015)) (node (lf 9002857885867424759956) (lf 7526983236581629083676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443400341) (lf 7527172407557188288576) (lf 16443400341) (lf 16443400341)) (node (lf 17114718383) (lf 1071965573368102982) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302685) (lf 900805692213452828) (lf 9002893904764476096550) (lf 1302685)) (node (lf 1548467) (lf 7527046288075924013086) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 792718755695558664) (lf 2056413) (lf 2056413)) (node (lf 13798732086116386390070) (lf 6494001586253917896712) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 6051198666989325418510) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 878307492533633076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 11953940559313576148996) (lf 8855355984270085161004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 1130511268676403222) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603750411) (lf 3506491) (lf 9076536757075279380502) (lf 25840603750411)) (node (lf 106114751783085) (lf 1135017065582231619) (lf 106114751783085) (lf 106114751783085)) (node (lf 1663115) (lf 9371810779537410097204) (lf 1663115) (lf 1663115)) (node (lf 68726792429613) (lf 96767425773616) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 963857191810515078) (lf 3162479) (lf 8560172045895129923620) (lf 963857191810515078)) (node (lf 93696104730988573316399126) (lf 6715398554930970476572) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106488855) (lf 9298167925027583557696) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584194641) (lf 1071975468972752984) (lf 7584194641) (lf 7584194641))) (node (node (lf 1351717) (lf 1144021518205829148) (lf 8707691961886615994416) (lf 1351717)) (node (lf 4362575925) (lf 9297969747952281223198) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 1071941932593037320) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323383) (lf 9002803816279254106120) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1543577607) (lf 3490073) (lf 9002749776382260445198) (lf 1543577607)) (node (lf 6936768500368374268044) (lf 1144021519816441908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12027736550504384708614) (lf 8855247898978539700270) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 828752495148040219) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480967) (lf 3162439) (lf 828744800177422358) (lf 10671480967)) (node (lf 12148170899) (lf 1008923977362178134) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 9298167918430513791028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 1130512370469748792) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1261056275651919880) (lf 3342711) (lf 1098968476817162276) (lf 1261056275651919880)) (node (lf 9076653869361651925158) (lf 8855256896282189807644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 9298239987019668127816) (lf 135804116066455) (lf 135804116066455)) (node (lf 132506990739632) (lf 6051171642093026263048) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 100617059360903) (lf 1008913529518686238) (lf 9076861030542101807152) (lf 100617059360903)) (node (lf 16980091061) (lf 7896107270340352737310) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 828747552983023628) (lf 6510338079) (lf 6510338079)) (node (lf 1108019664322756792) (lf 7969885227341442498568) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 13355901063) (lf 3227943) (lf 738671708118220820) (lf 13355901063)) (node (lf 61026049777679) (lf 1135014320695902262) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166964745) (lf 7527172397661583638574) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 1130533259848810532) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 3424599) (lf 6494001601647080685604) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 1144037459110920259) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 9371846809433940754486) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584176538450182190) (lf 1044942876092203076) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 85837127663780156267462668) (lf 3539327) (lf 7305703377987562766374) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 7896125283639350624284) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509769) (lf 9372026971011221946454) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549875) (lf 6789077433839769534472) (lf 16980549875) (lf 16980549875))) (node (node (lf 7046750217) (lf 918828892922937388) (lf 9076861034940148318264) (lf 7046750217)) (node (lf 12953575607) (lf 9298239963929923944478) (lf 12953575607) (lf 12953575607)) (node (lf 6510288977) (lf 1130500273023090702) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054703804) (lf 6051198665889813790732) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1204363) (lf 8389533761) (lf 8707655913298387664908) (lf 1204363)) (node (lf 15772000427) (lf 963865983540813870) (lf 9003083073541012045894) (lf 15772000427)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 137998642053140) (lf 1925351) (lf 1925351))) (node (node (lf 13758472331) (lf 3473717) (lf 1044916484390387732) (lf 13758472331)) (node (lf 1450033) (lf 1144019869408149568) (lf 1450033) (lf 1450033)) (node (lf 128106595131529) (lf 7379517383576880857140) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1062940781927301158) (lf 16040960235) (lf 16040960235))) (node (node (lf 5838725143) (lf 3228003) (lf 7231952429390097743908) (lf 5838725143)) (node (lf 1499191) (lf 9371657643955939688476) (lf 1499191) (lf 1499191)) (node (lf 16443482309) (lf 9298059838636526469184) (lf 16443482309) (lf 16443482309)) (node (lf 7584211053) (lf 118757658394704) (lf 7584211053) (lf 7584211053))) (node (node (lf 15101075615) (lf 963856087936163868) (lf 1062940778772955174) (lf 15101075615)) (node (lf 1564851) (lf 9371720695450234617886) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 882790748243132424) (lf 2056415) (lf 2056415)) (node (lf 16577880279) (lf 7969741112153366380552) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 6493929531958414721038) (lf 10000343173)) (node (lf 90673421238059478307602444) (lf 963877534721294388) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713432342661) (lf 8855401020266358947884) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 972862741730230294) (lf 7315693605) (lf 7315693605))) (node (node (lf 1215997189164187654) (lf 3408193) (lf 7969741119849947774998) (lf 1215997189164187654)) (node (lf 132504104607919) (lf 1008918477656555596) (lf 132504104607919) (lf 132504104607919)) (node (lf 59929625501773) (lf 9298059832039456702516) (lf 59929625501773) (lf 59929625501773)) (node (lf 110016382146554406048989228) (lf 1044931880975925296) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 9076680879959936892964) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 8855220867485170778140) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 9372081002112122585152) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584161841) (lf 1130534363923857512) (lf 7584161841) (lf 7584161841))) (node (node (lf 99517413499013) (lf 878301993499017246) (lf 9002893910262034235440) (lf 99517413499013)) (node (lf 4094074925) (lf 7527091324072197799966) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 1107970729612066824) (lf 15101305037) (lf 15101305037)) (node (lf 16577896665) (lf 828737103596027912) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 2617368583) (lf 3473693) (lf 6789194530728616263694) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 900827140072210486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503909063) (lf 7896026214343152943150) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 1130511269615927332) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171597) (lf 3293511) (lf 8781478923887937257494) (lf 1171597)) (node (lf 1482805) (lf 1135024762163740739) (lf 1482805) (lf 1482805)) (node (lf 16040845511) (lf 9372080995515052818484) (lf 16040845511) (lf 16040845511)) (node (lf 130307497500845) (lf 1044936279022436408) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 237595) (lf 3375485) (lf 8781623046772594769956) (lf 237595)) (node (lf 9076653868811560468630) (lf 7527136358968959959068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 9298122895628379537484) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880275) (lf 6051198663690790535176) (lf 16577880275) (lf 16577880275))) (node (node (lf 1035923583015338118) (lf 1134993975838007326) (lf 8560172056890246201400) (lf 1035923583015338118)) (node (lf 9298023808193998979228) (lf 9371846796239801221150) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321431) (lf 1130512367516958732) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 1044909887320621064) (lf 1040507) (lf 1040507)))) (node (node (node (lf 73733) (lf 3424553) (lf 6789149498030877360148) (lf 73733)) (node (lf 97318524510375) (lf 900827140743299136) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535120437257) (lf 9371846805035894243374) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1130538757407031332) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 3211609) (lf 747687703466000420) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 1135039060579942512) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513271053890756684) (lf 9298077847537477845046) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 140203907735783) (lf 1071964473856475204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8117414155484147122316) (lf 131954482479139) (lf 8707655927592038826022) (lf 8117414155484147122316)) (node (lf 105565532897460) (lf 9371864809538799108124) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843417) (lf 9372081019704308629600) (lf 1843417) (lf 1843417)) (node (lf 16980549813) (lf 6125057697579801018376) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825508361) (lf 1008900885470511148) (lf 8707755023276515573828) (lf 3825508361)) (node (lf 12819292335) (lf 8264925065921484406828) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 137998239399950) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 6493992581253686394892) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 286727) (lf 1148555360443678910) (lf 7969732107153134878732) (lf 286727)) (node (lf 7046832137) (lf 1135001675037114412) (lf 8707836088069808390212) (lf 7046832137)) (node (lf 17114325151) (lf 8264952087519248678956) (lf 17114325151) (lf 17114325151)) (node (lf 843811) (lf 738675560972320788) (lf 843811) (lf 843811))) (node (node (lf 1006739467) (lf 3457325) (lf 8560081965106489327636) (lf 1006739467)) (node (lf 131404458762415) (lf 963875879145463872) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933703852041) (lf 9371864819434403758126) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161865) (lf 882796790993436699) (lf 7584161865) (lf 7584161865))) (node (node (lf 10537312403) (lf 3490139) (lf 9002758795676143108132) (lf 10537312403)) (node (lf 134702591025317) (lf 1144052852273938499) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990867) (lf 9371909859828724056118) (lf 1990867) (lf 1990867)) (node (lf 16175194287) (lf 108862053679174) (lf 16175194287) (lf 16175194287))) (node (node (lf 10551960982613777399822) (lf 819744752848519196) (lf 7969822193439333613606) (lf 10551960982613777399822)) (node (lf 516123) (lf 8855446047466539712540) (lf 516123) (lf 516123)) (node (lf 1007709) (lf 1130481580922486792) (lf 1007709) (lf 1007709)) (node (lf 139104664461493) (lf 738665111048454152) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 891789697402585100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1135002774548742190) (lf 1071986461069115472) (lf 26941055131685)) (node (lf 1630403) (lf 7896107278036934131756) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 738675561106538518) (lf 1925315) (lf 1925315))) (node (node (lf 13758603405) (lf 3473719) (lf 7231862349700968775702) (lf 13758603405)) (node (lf 7583703087) (lf 918844288233209928) (lf 7583703087) (lf 7583703087)) (node (lf 8560262138234951729288) (lf 9371765743541136310324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 1130538757541249062) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118208171532435) (lf 3228009) (lf 8707691955289546227748) (lf 118208171532435)) (node (lf 30239992635415) (lf 7379472334386467536924) (lf 30239992635415) (lf 30239992635415)) (node (lf 990910679371776148) (lf 9298077853035035983936) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 62129856913457) (lf 138004547862608) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 303139) (lf 1080949679992627228) (lf 9003056034351061729318) (lf 303139)) (node (lf 1466523) (lf 8855220868584682405918) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 137997836746760) (lf 2056395) (lf 2056395)) (node (lf 16577781975) (lf 7231916385199915925512) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221601413) (lf 3244303) (lf 7231862345302922264590) (lf 13221601413)) (node (lf 97318390243469) (lf 1080962874132160564) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412634141899923931268) (lf 9371954890327439704108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1107970730551590934) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171595) (lf 3547567) (lf 792716003158392854) (lf 1171595)) (node (lf 16174817457) (lf 1080976073842098252) (lf 16174817457) (lf 16174817457)) (node (lf 130305886871749) (lf 9298077846437966217268) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 1130534360165761072) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5972877321) (lf 3309941) (lf 8781541981979301953572) (lf 5972877321)) (node (lf 135802102669463) (lf 8264952078723155656732) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 8265105225299742343240) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192074417) (lf 1099009161364930670) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1026915284114751620) (lf 900827138461597726) (lf 972874282441506864) (lf 1026915284114751620)) (node (lf 8389107741) (lf 7379562407478526738462) (lf 8389107741) (lf 8389107741)) (node (lf 1810589) (lf 738675560435449868) (lf 1810589) (lf 1810589)) (node (lf 16443580633) (lf 7305793433487435923464) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 6789077440436839301140) (lf 10134560903)) (node (lf 61026184060971) (lf 1008906378532118582) (lf 61026184060971) (lf 61026184060971)) (node (lf 48933166964805) (lf 7379562416274619760686) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 972867689868099620) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155209) (lf 3539277) (lf 7969885235038023893014) (lf 1155209)) (node (lf 64324987412501) (lf 1080987066810892384) (lf 64324987412501) (lf 64324987412501)) (node (lf 122059348295822) (lf 8855301946572114755638) (lf 122059348295822) (lf 122059348295822)) (node (lf 9298240007368015970476) (lf 1098979474550980664) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1269899) (lf 3539325) (lf 9003056033251550101540) (lf 1269899)) (node (lf 4362543159) (lf 9371810766343270563868) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 9298239989218691383372) (lf 6510288983) (lf 6510288983)) (node (lf 1675407238955417700) (lf 7305577260705321746440) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 2617548809) (lf 783720904101576748) (lf 972878680488017976) (lf 2617548809)) (node (lf 8523358271) (lf 8265105202209998159902) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 1062934733606715404) (lf 14967038111) (lf 14967038111)) (node (lf 2072701) (lf 9002983960264349253640) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204357) (lf 8523849841) (lf 9002749775282748817420) (lf 1204357)) (node (lf 10920940896786177097736) (lf 1144008871808360492) (lf 972886377069412422) (lf 10920940896786177097736)) (node (lf 11806208975238779568176) (lf 7084369473998944649260) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942115) (lf 792714906532446228) (lf 942115) (lf 942115))) (node (node (lf 24740957888523) (lf 3440943) (lf 7969822183543728963604) (lf 24740957888523)) (node (lf 131403384938639) (lf 1008913531800387648) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147973) (lf 9371909855430677545006) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 1130512369261789222) (lf 15638257865) (lf 15638257865))) (node (node (lf 12147990677) (lf 3408225) (lf 792723699739787300) (lf 12147990677)) (node (lf 134702322458773) (lf 6641539521041959993372) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 9298239977124063477814) (lf 16309182611) (lf 16309182611)) (node (lf 17114718439) (lf 1044943975603830854) (lf 17114718439) (lf 17114718439))) (node (node (lf 12819095695) (lf 864776894858919964) (lf 9002839861568947552294) (lf 12819095695)) (node (lf 1007667) (lf 9372026939125384740892) (lf 1007667) (lf 1007667)) (node (lf 1827037) (lf 1130493675550572552) (lf 1827037) (lf 1827037)) (node (lf 65428660084791) (lf 8781388844198808289288) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 4630585349) (lf 3227907) (lf 1071933684510752780) (lf 4630585349)) (node (lf 59926672416781) (lf 819754099167117364) (lf 9076870070726705397868) (lf 59926672416781)) (node (lf 11953940561512800755778) (lf 9371846803936382615596) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8929278100447367282850) (lf 828747553654112278) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552966797) (lf 3391803) (lf 8560027923010472411158) (lf 112711552966797)) (node (lf 62126769446957) (lf 1080973869248479299) (lf 62126769446957) (lf 62126769446957)) (node (lf 15772262603) (lf 8265006135112823734324) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 1130511270421233712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782210711) (lf 3244397) (lf 7305793448880598712356) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 8855211860285916020764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854576788) (lf 9298122889031309770816) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7584194665) (lf 1044953871208480856) (lf 7584194665) (lf 7584194665))) (node (node (lf 1368227) (lf 1135014318951071772) (lf 828759093828583472) (lf 1368227)) (node (lf 2056347) (lf 7527082316872943042590) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 1130531058946473992) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421687) (lf 8560081958509419560968) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 7231862348606289805445) (lf 3277079) (lf 8560027918612425900046) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 1135014320561684532) (lf 103915460010125) (lf 103915460010125)) (node (lf 12027664485213765386246) (lf 7084360467899201519662) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676933) (lf 1130494776941264932) (lf 15906676933) (lf 15906676933))) (node (node (lf 1302671) (lf 3260741) (lf 8781442895090918227990) (lf 1302671)) (node (lf 3557187603) (lf 1144026463994478659) (lf 3557187603) (lf 3557187603)) (node (lf 990904631520952460) (lf 9298122882434240004148) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823949) (lf 882806692436803640) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5973155861) (lf 3252619) (lf 1044925280483409956) (lf 5973155861)) (node (lf 105015642742935) (lf 7084369465202851627036) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 8855446071655795523656) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587504) (lf 6493884492663606050824) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3691372583) (lf 963877533244899358) (lf 8560262124484747264048) (lf 3691372583)) (node (lf 16980123837) (lf 8855301933377975222302) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 1130494775330652172) (lf 1826911) (lf 1826911)) (node (lf 135256306680024) (lf 8707745983091911983112) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 6789140490831622602772) (lf 11208351879)) (node (lf 61026184060943) (lf 1080971125167358006) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874311) (lf 8855301942174068244526) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1130531060825522212) (lf 16577798375) (lf 16577798375))) (node (node (lf 96766553849992) (lf 3293521) (lf 8707836062781040951318) (lf 96766553849992)) (node (lf 33538661720085) (lf 1135030259721961539) (lf 33538661720085) (lf 33538661720085)) (node (lf 1071978770662473870) (lf 8265042165009354391606) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826572574767) (lf 107762542051396) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478164980977407000588) (lf 3441023) (lf 9076870031144286797860) (lf 10478164980977407000588)) (node (lf 4362543157) (lf 8855337961075482624028) (lf 4362543157) (lf 4362543157)) (node (lf 15101272279) (lf 9298167937122211463254) (lf 15101272279) (lf 15101272279)) (node (lf 16980549875) (lf 6051207670890045292552) (lf 16980549875) (lf 16980549875))) (node (node (lf 7046832167) (lf 878307491996762156) (lf 8707836081472738623544) (lf 7046832167)) (node (lf 4228243487) (lf 8855446048566051340318) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 738675560569667598) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 9076861008551869251592) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1204359) (lf 8523751489) (lf 747674509326467084) (lf 1204359)) (node (lf 3154485291) (lf 878301994572759086) (lf 8707836089169320017990) (lf 3154485291)) (node (lf 12953559217) (lf 9371765739143089799212) (lf 12953559217) (lf 12953559217)) (node (lf 1990885) (lf 1130504671472320532) (lf 1990885) (lf 1990885))) (node (node (lf 9887797121270128132100) (lf 3375413) (lf 8560172037099036901396) (lf 9887797121270128132100)) (node (lf 8781505959783715651726) (lf 1135012670153392192) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595147913) (lf 9298239972726016966702) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 1130522264866586662) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2080563219) (lf 3539297) (lf 8781442902787499622436) (lf 2080563219)) (node (lf 9002839869819446395028) (lf 8264852999531353325596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443449541) (lf 7896107289032050409536) (lf 16443449541) (lf 16443449541)) (node (lf 9372026984762366017710) (lf 1130534361642156102) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12953313437) (lf 900827138327379996) (lf 9002902911963730853926) (lf 12953313437)) (node (lf 1548459) (lf 8264916051025648255006) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1130500272620437512) (lf 1810587) (lf 1810587)) (node (lf 13798700558169410289718) (lf 6789149491433807593480) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 6789068429939049660430) (lf 4630683653)) (node (lf 90673421184014633310388236) (lf 900818892459933748) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 11953940561512599404548) (lf 9298077842039919706156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 891797948437413910) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603750407) (lf 3522875) (lf 6494001593950499291158) (lf 25840603750407)) (node (lf 11879702701) (lf 1135017070347386952) (lf 11879702701) (lf 11879702701)) (node (lf 1679437) (lf 7527172400960118521908) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 138000521101360) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851410) (lf 3244399) (lf 8707745998485074772004) (lf 963870386419851410)) (node (lf 101717107957927) (lf 7379481341585722294300) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254295) (lf 9371954901322555981888) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584194609) (lf 1062977065811017832) (lf 7584194609) (lf 7584194609))) (node (node (lf 3557138469) (lf 783713201077731358) (lf 882802289357127728) (lf 3557138469)) (node (lf 4362575917) (lf 9371756724247253647390) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 1130534357481406472) (lf 6241755165) (lf 6241755165)) (node (lf 140204310192311) (lf 9076590792574226530312) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617319431) (lf 3375389) (lf 9076536752677232869390) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 864791194952532022) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430052551) (lf 9297969756748374245422) (lf 14430052551) (lf 14430052551)) (node (lf 15369543845) (lf 828752501791981604) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222791) (lf 3211591) (lf 7969822184643240591382) (lf 11745222791)) (node (lf 16308936883) (lf 1080981565829988419) (lf 16308936883) (lf 16308936883)) (node (lf 1062970472097415308) (lf 9371954894725486215220) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057627309) (lf 101165472284728) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1261056277933637652) (lf 3449251) (lf 1107975676206120996) (lf 1261056277933637652)) (node (lf 9076653869361651925142) (lf 9297978754052024352796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 9372026963314640552008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1990771) (lf 6789041405042750504968) (lf 1990771) (lf 1990771))) (node (node (lf 127005875364007) (lf 1080950779504255006) (lf 7305793459875714990136) (lf 127005875364007)) (node (lf 12684992669) (lf 8265042151815214858270) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 882790748511567884) (lf 8523604055) (lf 8523604055)) (node (lf 135255501242552) (lf 8560181037701221892104) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 13356032135) (lf 3260711) (lf 7969732111551181389844) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 1144014371850010678) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259986953) (lf 8265042160611307880494) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1071946881670430756) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 3490135) (lf 6789149506826970382372) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 1144037463741677664) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192777) (lf 7896125297933001785398) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 1130531062973005892) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537312397) (lf 3211649) (lf 792724799251415078) (lf 10537312397)) (node (lf 12416639157) (lf 8265060165114212745244) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 9372081014206750490710) (lf 15101272279) (lf 15101272279)) (node (lf 139104664576181) (lf 7969669054559328321544) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825606693) (lf 918841537910636588) (lf 891820483728162884) (lf 3825606693)) (node (lf 12953575599) (lf 9372026940224896368670) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 828747553117241358) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054572732) (lf 6051207673089068548108) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1335435) (lf 8389402689) (lf 7231952416195958210572) (lf 1335435)) (node (lf 11745452171) (lf 1008901984982138926) (lf 1044953867785797712) (lf 11745452171)) (node (lf 581699) (lf 8855301941074556616748) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 972862741596012564) (lf 1990887) (lf 1990887))) (node (node (lf 10537246853) (lf 3506485) (lf 9076861015148939018260) (lf 10537246853)) (node (lf 3288719405) (lf 1144019866924638272) (lf 3288719405) (lf 3288719405)) (node (lf 128107668906121) (lf 7527091336166825705524) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 1130533259983028262) (lf 15906726091) (lf 15906726091))) (node (node (lf 5838921751) (lf 3260771) (lf 7305739405685070168100) (lf 5838921751)) (node (lf 31339772796967) (lf 6420241642551826022428) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832672917) (lf 9371846814931498893376) (lf 14832672917) (lf 14832672917)) (node (lf 62129856946257) (lf 138003205521488) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1581213) (lf 1008895937198424092) (lf 8560262118987189125158) (lf 1581213)) (node (lf 1564843) (lf 6715398556030482104350) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1130511267736879112) (lf 1826971) (lf 1826971)) (node (lf 16577880247) (lf 8560036922513145774088) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074084997) (lf 3195149) (lf 8781325797102559870990) (lf 11074084997)) (node (lf 97318390292645) (lf 1008905283517022260) (lf 97318390292645) (lf 97318390292645)) (node (lf 15369576645) (lf 9298122878036193493036) (lf 15369576645) (lf 15369576645)) (node (lf 7852564549) (lf 1130522263792844822) (lf 7852564549) (lf 7852564549))) (node (node (lf 1215997190170861578) (lf 3440961) (lf 8560036930209727168534) (lf 1215997190170861578)) (node (lf 16174686383) (lf 1008918473160097859) (lf 16174686383) (lf 16174686383)) (node (lf 59928820162573) (lf 9371846808334429126708) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623227781164) (lf 1130531061630828592) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1543675913) (lf 3178869) (lf 891802891542118436) (lf 1543675913)) (node (lf 105015777091735) (lf 9297942725255005323292) (lf 105015777091735) (lf 105015777091735)) (node (lf 103366625961301253300994070) (lf 8265060189303468556360) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129454063665) (lf 1130537662458789992) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 125906229502117) (lf 864780749256523806) (lf 891809488611885104) (lf 125906229502117)) (node (lf 4094074909) (lf 8264961087021922041886) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 1130538755527983112) (lf 16980386013) (lf 16980386013)) (node (lf 16577896633) (lf 7969822176946659196936) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4764852231) (lf 3490077) (lf 8560117990604973473806) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 918834384642531382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430036103) (lf 8264961095818015064110) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 891802896575283236) (lf 7047274567) (lf 7047274567))) (node (node (lf 11879440525) (lf 3342663) (lf 882787995705966614) (lf 11879440525)) (node (lf 31339638579237) (lf 1144031964036055126) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966907023) (lf 7379562420672666271798) (lf 14966907023) (lf 14966907023)) (node (lf 139104127393965) (lf 1130531062167699512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 253979) (lf 3391869) (lf 9002983975657512042532) (lf 253979)) (node (lf 1515577) (lf 7896071240443822080028) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 9371909871923351961676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880243) (lf 6124985639985762959368) (lf 16577880243) (lf 16577880243))) (node (node (lf 1035927981061849222) (lf 1135014319085289502) (lf 8707746009480191049784) (lf 1035927981061849222)) (node (lf 1564735) (lf 7896125284738862252062) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 85221547048972) (lf 1843423) (lf 1843423)) (node (lf 2072827) (lf 1062924286098538504) (lf 2072827) (lf 2072827)))) (node (node (node (lf 598025) (lf 3457321) (lf 8560036929110215540756) (lf 598025)) (node (lf 131403519221931) (lf 918839888039215168) (lf 131403519221931) (lf 131403519221931)) (node (lf 57730333745221) (lf 7896125293534955274286) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 792724804284579878) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 3277145) (lf 7969741127546529169444) (lf 1220629)) (node (lf 99517816152213) (lf 1144046257687216240) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513271053890756680) (lf 9371864823832450269238) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175194343) (lf 1130534361507938372) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302559) (lf 734173611149213724) (lf 9002803832771928522790) (lf 1302559)) (node (lf 499763) (lf 8265105201110486532124) (lf 499763) (lf 499763)) (node (lf 1777865) (lf 9372081028500401651824) (lf 1777865) (lf 1777865)) (node (lf 2007269) (lf 6493992579054663139336) (lf 2007269) (lf 2007269))) (node (node (lf 7046897701) (lf 1008900880973979692) (lf 972885277557784644) (lf 7046897701)) (node (lf 12819292319) (lf 9297942734051098345516) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 1130531059349127182) (lf 876645) (lf 876645)) (node (lf 8523800687) (lf 6789140486433576091660) (lf 8523800687) (lf 8523800687)))))))
set_option maxRecDepth 524288 in
private def p40631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44849a290fd03da443c3a491570cd2015c0d487c922aa1d643e6914d083e4cec29988d711ba23644ad890b129e246c4a988470c221e4c3cb86990ffa1ffc18e81cf0652454c85593438e2e0a2482580c102fe05349a153458f9a4d148a64451a6c6455c32281f1040643f488781af0ce6077c0ee8749063a0a0c34b904b00a64d4c99c91530cc6124c3e3913f22aa107c22887ff0eb223749a78794a6c71f043e1933ca6b7256c48d86108f33199c20f93270a7623743cc934f9216254a9a0c1af03bd09f6732915126b619c413e9157268243f433481f103da448488787c922aa1d643f493652262123c324869726c64c343a381cf22a64d3c3ff8c7ca6cb00bc9958767106320c446853638eb2109c23085310ece1e5c49f936192b225229a0d34126b54d3e33882bf0d2d09f633884271cca1f0c89081f1040643f488781af03be077499c87ab0f3e09f42308693269e18ba9add151227e107c9ad86590ce619b433790fd22a6455c0d481f10d3644843e687c9229a455429987ff0eb24c3a9adc05926b645340a891210f861f248ab915526761d643f488d712b625043b3535b80b2107c3e087cd22ae448433381f1040643f488781af03ba4ce4130915308a21a6c9ad535f91ae4ba29aec14722994d6e46e890b12761c743795359868a077a9abc41d005e10d29a6c55521554d069a6914d0ce24d549a09120a6ab4d349a9c15122994d4642c8864a69f12cc353534da69a1f34890534d8ce2109c24984610a924d2e0a290aaa69319cc95753478a3210d489853458ce64d029a1d28520e94d06957933f828e42aa99ed14d02a2448299dc41f0cce14cc2295339850a4a9299bd10f050a0772996d32d0d114cd693588d6a65f23749978688a667166c26652f9a5f22322998c6250e2d4cbe4858928a65b4b9c96b8922a657107431f84348abf05e4375444f883e113a2aec55d0b32157a994c5050ab5194e3ad86530c5d4c9e333853b08a54c960c692fea647019c042435b8cf601ac230435986b20e741ad532180b6021c004531f807e4c760358084a63721d498cc94f108d4c5e2a48460a62b003c0058132a627002c09a484f9272213a18dc7a30f4a04da18bc31b072a0c5a988c5e308ae155a934c07724d14c3e30887931236256c4a5530d8bd21c0c4025279880a49e2985c3bb076a0edc605413b8b2a163c2008808826f04ec00b8136a6131e949565307835a01140e15305895a139a375c0f502251b9e37586150dcd221e49e8886a607085c13d53018cae072a289c5130b550d0634e871686770d0419d83b083c30ffc20181e0a5ff03d409a52fd8c26185438b52fb8c9e496a97cc95911aa4b9a97bd25307621d7c16d49758cfa078245bc9750722231c45b52f5865e4bce4b788a592ae2292978c5070ec54bbe46b92ed92b62502975c1b10436009a974c66b25cf107c22852e592722512971c1af0cf218ba970c67900d2077244ac94f112923be48588eea5bf4b5c47452dd891211bc6d152db84320a423aec62f0fc61d742d552d9872222ec4b588ac88671074219444d883e113296bc95911a94b562cb85a9099d4b4e20e863708f610ca968c7890fed202e2f6840710154b3e2e18439099d1ede3f085e50f6e2022966c15f07d6046c0c252cb8d2a1d52964c3fb0fc21e6c40447758eea18ba3fcc7e107f617844048675079e16fc3fc869d256d4b1e2f092c58fc20fec40552c38a824b0641b8866a57f2fcc4078beea57b4af469b8d33101e34d295ed2bd1af6204c6bc52bd902e20746be52bb8b921fe295cc4b30fca17a4384880b073e1a9a95bc7df0fee1fe43ad864d0c5d4ad60d6803f0caa0c1c0e4482d801220b4415485392ae214a959c40510194ac63258696a55f06bc1a181dea55b100440352ab8a8e1182954c5110a3a16aa953c67303bd4a960d7867303b94a8e16c83b0a543170c269529f85a60d5294ec0f5027120363f0880ca53710940d6804d004d4a662e185aa926b256449a48319062251a94bc657009a111a439c90b11a120d641a8872a52b059c0454281850209f41d848ff927223fa949c5bd24ff12b42674863a4fe218a948c6510dc94a3e3f0880aa51b1f840f086790cfa2032945c67d03bd4a260d781e0a50f03e4099528581ea04ca941c81b18e14a0606c8296a4ff25ac486527d821a041c013527b84320a5a93cc7e10bd21c544055277835e19fc0f052758b7a133a939c6a9046949c64668841929e2102497c94f125d25e64a78978a4df0f54936c7df0ff149ae4ad88caa4d319fc0ef5267925e253c4665265921a23c64b588f0a4c72164487488592c2221247bc91511ed20de41b88f4a4c30f2c928525f9136255c42d52398c2248e446448078fc2201a92ec8cb12b6249292dc69d0dc5496610c82928a2b14542d552579072259292ac37f065d494e0d881b30761494610c825a918b0f84462524f917a21664b08858a49b22f444cc9611131492e214842b0b5549261699244a48f0eec1dc8b70a48b08641e883b0a48705742dc8170923303fc0ab48c5859a0cba41dc83b118920a641489190c21224649e8890911725ac445524181ea009a91fc5050a51257e4b0895ea47b22ec91dc96b10c521ae48a886a92d325ac4b4523992b2246241cc83910bd48de0af85d507ca061291ac6a7075616aa919c4b309c9) (q (ReplayFast.packedGroup 6 0x112c8a8914e915b192445645518aa24d1248fc075262d22b648f814d20e9137e26f85aa889722b42259075007a014413e8463263a22b2225c44b229a053c890492d8b8614a2304c6f30c121e5a225d121089643f4028914f0ce209f42318427115a01ac230934d0a624aac8ab86690f8e45543ac87971296256c4a0939b270e44c483a82ed274522b689080511f0e22b47c39121229e4d54028491f8096111c28f84ec915b01d49a5444ba242014413e8463115a4534225939500ee4e1a456c051229e09f4231807722424c5c85588ad229e247c028444b88963e1a48fc07726a9112e8a7805100ee4d548904051a29e44fc20f844b00a224b47c3806700d242ac87e866b123e44843e687c30f9245348ab91550a6a0ca44a253478e8e1a5a48fc92d1f0e4d1c48f914ca68f112c4968f8700d243f403390ab064244fc3358051083e453c3e087c722ae455429d89458eb21e5c9cc8950925b44fc13e914f08ea11ac8a691310f9a14649c4491f8896019c0a490aa90ef256c496444ba27e09f4231914f08961f349cf444ba27e112c13e914d08ce44c4231847527363e1a276c4ad0b55112e890913f04fa118c8a787c10f8e455c8aa86670eb24d1c7c3844b221e4e1c83a82ed273644c49d1893f12b2252427686730cda43f48a9832326dd13b63e3915505da44fc3e091570cce107c27690fd00c60c8c0d487c122ae1f1c8aa87590c7e4e8c4a2893f1272256448f8877129218440e9936f0f2a1a6413091530ffa1d1c38b44eda6d64ce4274c4e90b3613b2225d14f03d643f4339914f0f82455c3e391550eb209f423181af03ba077c9c3831d20ea0bb4225939d274718fc3b5444ba29e1f1c8aa827d08c609843e091570eb2199c4a2893f12722564424894926de1e5c8a985310a76112c14790ab010a412c00780c1274305fc09a539fa29a11d42338f87273b44c49cdc04101094e6649c88db08a94e5e05e884392b2210a49bc94f126d4e2e117863b09824db29a3d12104fa11ac8988519268d4e269a39120a69f17a49255347829641d2953c0d103b922b69c48f8685fb25ac4568390850f118c042427da29e09f4143807500d642ac7c382fd22a31f349ae42fd80d63e1c03a9150850f09f4028914f227e4a9c143806700d242ac87e866b0f9a1f0c3e4914d22ae455429a933b0eb20ca49a74287a29e09f4953913f1cca398c7c3934721fa19ac3e687c30f9245348ab9155123614cc3ac88dd1216254c3cb8793063a1ff43ff915303da19b48878747029a41d420c837d05fa0c0c9c58287272709fc1d8538b8e2e0b24352869d01d609729bbc5df0bf51aee3f486baa68f3e1c03990ab268e4d729bad37f08a14d1e3e692a7a54e01a49bb52a79f0e44848a8807303e243f24a3c6450d3a1d0c37248fda6ce4d1a468c5fd25cd14be0a190aa84fb09f47c3914f0a5e109c338849708c214c495387cd0f861f248a6915722aa1d649c99349010a43f402093750cd244c446888cb0c7e242c4ad894712a623f43b3938b0f254e4e8a690ab010a00f40a19074a54f125c89092a7262e4e5a98dc1af24d14a9e8908497271242aa47dd31b017923563d583588a5f09f47c3914f227e14bc3e687c30f9245348ab91550cce14cc3ac92a721564d2487e80632676235c46e88d512b6242c4ac88cb1282254c47d879326ea021424e91310c7e1d9c9c5c8110ad94dd60148041265644c2953c667083e018499388dd1216254c3cb831d065243f40d792a68a5f44fc890938b27261a3c24f914d27324dd487e452b8a5616442975399835e077c0ee835104c2455c073900501c2412c02f9383810e4e0a9c9d13f22424e4c9cbd14d010a00f49cac14f20e94e4e20f87c10f8e455c8aa8759010a00a4020803d226241d431f82ed086a4e46418876aa7174484855938b093e05248a6538f81da443a9c6c3cb04a94e2e85591212713050483a9387807a02129c2c7ab0ab94e0e9bf933aa7034b9c9bfc0bd26fb4c6446c537b8b42166c2ab537981c2412a9bbd0fd22424dd607681eb221d4d7e465895b00c64d7a9b1c425008e4d8a9a7c8dd269e1e5a9b3c5190a364d9c898454b8a960d1c09b537386060bf41d85371895a13aa9b7c7c10f8e455c8aa87ff0eb21e529a6c32306424d348ab536d8d361af291cc69b24714c5e338842709264c5a9b5c28325494da63108623004d0ce619c83b0a6c7132c22353458a9a16aa9a1c5e30b554aae213866f09264aaa8a8d34b224124868a984518cca4b9a13ed14f04fa17f4300863126c6455c490915108a244843e687c9268a45348aa90fd0c7e015c89893430ce219b489f9153267614cc3ff9368a68707b4887874900ae1a5c247913f267614cc46e88d91216253c4a988470f2e1e4c18e81cf06521ff43ff90ab22a61a749a1536991ba4d3c3c953678c7e455299ec79b0c5d248631c91550f8e1f2499e491b80b24cea13ed14f04fa19149b1915708a244843e687c9229a45543ac934521fa06a433481ed221e1d244909131123644fc3389353891e1a5a48dc27d26c6455c2289121268a43f433480570f9245543ac87cd229a4cec299891b11ba19b4485915312a61ffc3c949219cca398c20e802f26564d940a388d10fce42ac4858921128e18443b5869905ba1b8c125824108320df419c833f0761246e13e936308a2) (ReplayFast.packedGroup 6 0x209a308c91d0c211636484858c920324042c648b5920e1632459c9030b190e4645a8390916322c41c848af91660e42417c8af072100264178008904f209c004483390660022228c05f08a10d6e213835a923711d448d41e1835e0782802c1ad26013e1e0d792e09ccb1f8c9784e638fc24c324aac06325d1254e3ef92ba929301cc957492b8ce64ac207ec16501f91d8e3f18762844706c411148058fc22012404c7e1101107760d781dc83b706bc0ed417d82c205f20e5c1ad039507260d681c8838b06b40e241c7835a071a0ecc1af03b11a9e3f286a68fef1f7c3fb47f58fbe1fd23f9c7df0fe51186213846085b706cc16d41c3835a070a0c9c16303251fee3ef87fa888f1094223490580e6241213ec5e904f921360399348901701bc9b547b788021eda2afc7e11015153e03b9276861b109494b41df80be018c820407d874a0e7c1aa405180fa014489f81df00be4de212fc0270c4207720bdc1af026e03340ec408b861a157a028c07d04be019c2138949128244840458495229a053c83a80f5035e00f4013867f08ae12d497f932503120144275408b80fa097c4a091210cfe06bc21380671cc6399423085490a9e154c8a6814f20ea00f407a802701c2039c25a85ab011605ec1d283970dd61484189443590862322061c0c3004d01460d7807d04be019c0288205266d097e03e90ab129201a421a9121028241d49c38435224242ac0a4914d00fa118c24a892b00c244fa12cc259072e097a415c59309d5183e40c8cda886b01f44a48069035e42ac02893a522ae197421a914d12a6077c213867f24d212540ee831d270e0214230826101a241d40148041007614c482580f322624014043841d017a2114426895b117220ac4aa860f2641254e03e894900d206bc855806100b644fc825867f254d10d603e90ab086a016c9bc443580fa252403490ab03be050c83a938708c6124421a4949a1fa01f4076895291971c6c344443580a244c431b841d03be06bc03e936324d20c74495914d21564e948ab85370cba039c80280e1006a412c0438435022e3e1c492892312b6256441589490012183e3078796886b01f40ef806b01ce4014070904b010e00d40288637083a06bc33f81dd04c202e4422895b119610d29b1c92b229a42ac0a49120a567021c05e52498e0e1d4a8aac037249d24ae028939f00fa01440ef854722ae197424a806b21fa06bc33f81dd010a098401d80d1200a412c04380bd109a22e449591548a8f1254213854706b5454e34e86e0a21f062c099495380a207bc88741df80fa4e3c02881ef03bd217e32793628a5f0ff492441df80a244fc03e90fd00d2077c23184692739112e42f8391122a22d20efd0fd0a5e41d49d381df11ba242c494895326ce01f49c7807d00a244fc9d29157229a14cc32f807d00d206bc028873d25661a248a986010cf2112c3cb536783be2374485892900a244fc32f93671f0d4c5e03481af25c219e4145828d272914be03e90fd00d206bc028913f0cbe4e9c9d2915703be2374485892912a645548a685330a5e4c5a8aad0fd00a245547c3c689035e01f4028873d0e46443c8a9828525c1077e03e93a522ae01a40d78051227e197c20f8453264e14c4855834303be076433c8f8722a5455602886350c6e455428b9130a74f01f49c79121040a01429d2c069115921e645c8878a73f07bc88780ed00f94e560ef833707614d7625684d2a697010424d93228a5f0d0c297531783be19e48a992b38e461ffc34486010f254a2e39186889f0f098409b817f019a412c22888d926320302490c5e5256524160d783512515211e2d0856080fb01447c38209224201f402c8905227d01f67c38051041244840fa90fd00fa211c98b914c908f3e1c02881f521fa01f403b867f084e15cc2bf846080fb01447c381f521fa06bc1049121227e107c32f847700fa14c422988d9129e211c4909075269645340a390ab068601cc942818903b205fc825826101814d5613080bca6973e1c028892120ea44fc32f841f08ee01f4298939508a54cfe3cb86010d1124867c3805103ea43f40d7820922424cfc8879355269642aa03ec0511f0e44fc23b81f521fa06bc1049121267e443c03e834300e6076449088d9129e211c99f910f00a23e1c0fa90fd00e606bc104912106860764141904b11fb098409b817f018101f67c390ab26ba01447c390ab26aa41d489f8477083e0824890807d0f8a455c99388d712b6232c47e5399835e0d1433e81daa72b235c4ad88cb00fa23f29c4c0e509d14dbe25684e4a6b306bc0ef81dd066e0a029aac13f1f0d22b60d788aca49f107431b8434928b493c207451f883e2512289c51f0a254d3620e8434a6970d0c03992af03b219e414184e892eb01cc0d7835112e924861428920a68b197c973533f9f0e081c028531792824cfa955c177022525060d78940a2a3034c013514f8b7617ea4a2c53508a5241602b8945035e43f247ac58d11ea255c482494580ae015487e90ab12830d0c93448ad8cfa4d62225c31d03bd09f638a92b280a309f4231844b00a225048558075229e22b47c393870f9a1f2404280410a5522b68a7844b0f9a45347318e6504fa118c02884270ce225048558075090244c4230854f0bc622b24a0c44b229e1f348a6805104fa118c0a1907512823e1c03593869283))) (q (ReplayFast.packedGroup 6 0x44ba8abd0a1214607ac3e690a4a0eb0104324844691f743e428c814120d511560a0906c85db0d6c4ab816b00a20bb402d915724ee41d495780e701da23ec94b930d010e09a40f780bd2632236422a853b0f8a45a283ac0ed20e949de330866b2285455e87d846f22012586169831291f74024237900286b705ac028806b06b6253c95884610cb2258402d8085008200ec93b92e1010e455c13a88fb22d211ec89e5157a2ca11ec89c4961a7364ed24abc05112c2255c8ab904d271611b4824496192c201044c9c0690109255e028816b26ca4f1c4ab899300b603b407393bd26f2021c3e193c908da43fc8b0866b04d214ec05e937d08a94f263e1805b21f609a49e4914b11f70ca447d53c98cd21f0c8a5536580a24f1c0769364a78f25849e2c04126394f0e85290a103d6428a9e0d0a1215e07bc85153bfa23e119488e53bda22211b488653bba0ea449487b81ef22114ee68548465214d4ede98c8008a76b42bc23d90a6a76700d432f8e69266a114a9d8c5c30a4e4ebe2d084cea75b00d4734865f25f14eae034904aa7533fdc85790a9214e197c02f803525f239a29d3c5350a6e452a968c8ed119925864b0806b129e4b44899847b22b14e7e436858ca73b3fdc29a9006a72b256c27d538f8c9e4d729c5c06b129d4de6801846d200d4d969b2934708da44440f590fea6d717b40c953678bc217ea9b2d11f08da448a4c9d0ad08da42a243ace5f1cc216aa176d0af08de42a20b5c05100ce4c8c0078029008200ec01e816b05da04d409c817f063a21d4076819926c63fcc82390430976077c81a884d208a053c82687c71325077e0ef904112aa19ac46c88df11da21e427d82a703a54d8e02f93212692241433981dd04c20304422931924d6236497385fd0cce44f480884bb08654d2602f8ffb21f24bc404380bb266f211498c926b11b22346468843290eb4c8c0078067026a05fc09c82ed02d6253c01d8041005201448249003225e021c25d80ed10ea19cc0ee82610862232442180be946319143a1869690eb44348249003010e0c7487d934700ba09a41a380b922964c64334887485db019c0b5894f264600f401d80410052003c0288961026a05fc99b80ed033206543e687c7062e014488293490ce607741309363083e119402f911d200241c4885913b0182021c20682ed108a28c45a1810110594d8e18b8051200644bc839911f221a452425d840d05da4c146555349a68e119488e910b03d643e29a3d0fb223e07ac88653378b32163c934c7c70a5944168248465208d05ae88280512646003c020803b24d200a4033816b209e41247f99047097639a446488cd25ae23b44aa84fb2082414e39f87252086412c8295327904e23220b5c0672646003c09c813502fe44140288041007649a401e802909d224f40769327120a0d0c33c81dd04c243f402f816b0182197c98c88d925cd43f687e911ea64f4c3402f93211ff643e488080871cd210d405d532180be255446c93190176030404382691ff94c368a190fb03de4432882c0512646003c020803b24d2019c4a892b1026a04e41ff85eb01da13ac14c84ad220a413c820930183de410a882d30125e2441487a826f18e94c0698681ef04d244d49809008a61b445c8858ffd04ea4c0625d8c74a4d3019c94692e104da021c23089510cb249dc02e8135027205fc18e80ed017649a498c826910eb21d40e952f19ff612ec87c52e9a23a12ec7ff426d84da450c23d912ea5c3402423d9000a5a3121423c9134a58f12dc27d52bba46a2552958c67708c14abe892846f223d4a9e827846f20914a5e886846f22254a36827847b208d49de880847b21f149a6889847b221548d696f84fea2af4134242904e9cdb1cfc396916493270c5c4c990549cd312ec969499385da103465448338fb21d6c3eb453986d23282136c46f08ca44d20d5d2ed0ed505ae20f81152226413c7348e6d22d2402483c805f0cce021c01892e711b2237c98c80bd01760994136817f026a03c441981ab155214e40c28865105e0ecc0b5817d132545563278446a29b00c4416513fa282053c83951318f821f1c3b1862ea24316642d084e6a15742ac88850fda21a08148a140998132009a4abc957228211bc8ac50ab8a66446a83ad075222607ac880507583e6081487a504b850a25ae33c81dc92c325848a084652265258623c846d225d24f62c7893c91f723ec0e9495ba21a1cfc8a14959863a04da4abc48508da450a4a8c67f08c1253e3388460927b164c273417b80e605ea49cc48126c91e660308798923b06bc94649158fca48d2489c66d268d242e390938a8ca710943294909883e4c9a483c7df25a11fe63fc92c682e305740b8418182be06020c3c15f030d1fb63ed87ec8377069c0dd417382ba05ca0bac15d02e905b60ae816c82df05740b7442f883a10ba218c41d086110de20e8436918b0d84462418582be06120c1c15f0305074e0d481d288a7107c22948018fba200222ac41f08a9231e23f91549157231c455486d918e21b2430c8c710c122d648a88b4917324544894855922a2152419c8b91065237648588dc9097242c42548e5927a239243fc93d10fd226e4ab889a90fb255c43e48b392c222ca417c961105d238e4b088e2920325ac48048a192d62282481c93912a123b64a788ec907f256c41f482792b2) (q (ReplayFast.packedGroup 6 0x14d422788d711b220fc98c88ed03a6127407390f91ff64bc4043803509f6025c15180bc83a702d42318bd500a2017c08b80ed21ea0d6c8508535089e236447691010e7e074a1adc46300ce039c1ad849d105a44021adcffb00be43e4978803506b610c430392f8905b017c32f873f25ce236447681d38bea13fa08bcbd500be02d4231895511be21e4335811704d2074c46c93190182046c5ea805f016a118c4aa88df10f219ac08b826911b24c6405e800112b2453424e88d724d603b49e190a726561f24859411797aa03b405a846321f6428c8a6849d2216039c4aa88d70352017c20f93211ffa021c01a81171059453605a846317aa255446f887911b24c64335805f01da453413480c103a6256408d93c0a29b03b405a846317aa01444aa911325ae248c335914d2222126c94b910aa29b03b405a846317aa014487d93c10a6a118c4aa88db11fe17d42b650fb92aa235c0d4805f083e019c07393211ffa05fc04392ff026a41b4078914c92b325640604bd581da02d4231805117aa43d487d84970922440407390f90e7e4bc47fd92d189f64b44107530d8c76021c01a822f24e3025c938843297ab014405a80ed266e4c3424e912f221a118c5ea884584d20174422533788c6125c24880e7266e07bc134805d226a4024422c087006a12ec05e8845108620fc4748097055a13ea99bd11322163ff43309113041e49ac4929296a66b17bc0d2495982fe25640e9528da4d6017c20f9071200203cc043928d10594c9e25c92d2a6034b4427d40b9a602125405c5301a282124489952e18b7a17ea957c40107614a9e39a84faa52f18dc953528d841e00c4838524f8b7e1fca8abc64f0dc139a631987310d112eee7fb81431fe90bb646382ec86130c24292435b883a021c25d835b177533b6480885697772324218435b9086209c05d80f127410bb61078ff482d716ec29340b9893644ba05ac05102d60bb405a806912a202e481c904900c202140148041007600f48238ff3206a12ec5dd904f06b605043e3904520aa4e9431f9057086e4cd44844bbb80c24eb205cc05102d60bb405a806912a202e40428029008200ec33981dd04c22aa401e80ed17760d6c3e387cd00b60984028831719da39a47ff92e9010e10d605e8435086139a602883710e8213a43838cba99db455c88e435b86b61f24295435b86b641bc0a191229777016c8858ffd251a021c25d87c7017a4464422863f24d610da554d0a9214e3fdc02f80870976077e99b80bc817302d4034895105da05ac02881df00b602140148041007600f405c80ed11022aa45dd93a519da39a4804913522d212ec48491058e824b7c27d4e698cbe1cfc97392d712461f2c34486350c6e44ea676cced1cd24564839c14320f139a632f92e711ae49ac9274ceda0e2050c8994bbba24a3ffc9d6911c955308140a090789103444c88593ad1ff902e602d9143225e400c839841d041e12ec04380f311922334421882710822aa404b811d017203b414f910c8213042407e420f806a39a20efc06912a20214020803b2751046620d839506a502d605a80ed208644149c59049208205ac81c82ed00a2255446c88ed01ce3fcc08c81df09f60c7408f82b11776066468b4119896e12ec83a9046816b441434182ed02d601e402880ed252e107c02f80b5214243d40738ffb010e33b4107888110aa4abc05d884526322364973844f0c0e14d408c882d0062056a957c08700be107c08b811d1552113c46b88d9105a4c644768035017a43e415392c720e933b67fd808700be014420f8149028243fc676906a816b4a5c02f8051083e05ac176910501da4e2c0d4866b12aa235c46c88df11da21e495780e72642046c08b84e903a619b413480b51ffa20b401a910b0c9241d434b84b70e3213ea957c95511b24c6402f90a304d202f404380e71fed4a5e882938b21f603b4886826902d642a402d805105da4abc07391412006021c94b80bd108623a493bc5f509f133b628c90f925e200d43a0934909f6045c08e88eb155220b25eac0e720052eee5dd8bd5023633b25ddc11f023a2eea882d1052082413c0769300a20b0bb40b58051220a03b407393c100b64c3493b91011ff643d432f80870e7e4b9c46c931911da02ec05e84fb023a0a7c25b92f1097e3524613804122061b442235277883e016c0d4927712aa4c8446b88df25ae046c08b811d10f2248c0e98269016a444c7fe882d276600c4885906d0a46446431a92a78e761a22882c2ed02d6014403592b1010a00a4020803b007a03b49e08753254e39b488252a780b6444c87a910b1ffa41b40d4841d010e39a40799326a51b44440a1906ca20b352408f811d19e22f644abc5eb11f70ffc0c9435b8282052483b42ed85da255c028835b0f9a0bb4028895702d640e41ad938b220a146481a814120890d6e95393c525190bb64ab816b00a20bb4034895106b602149c3804127721f349df88fb08ca455e0a0907091f70504839435b85da01a44a88051273609b2176c95705da1f341ad445587260d721adc05112ae0d6c176816b01da455c957846508aa23ec87b445580a2255c1ad82ed02d603b40739157255e119422a93bf03d6442a22ac41f01da1464970845522114b860d4805b04d207ac7ff906f010e03cc01893b701794abe07687cd268d4a5e25b84bb20ea) (ReplayFast.packedGroup 6 0x40e4030808b209a14d405c93a520ae242446d884f11fe13a46f88def00d219e498b9341063a050c81a803d060610540bc81130ada03c42f78123017705fc0d240b98002020c81c808b209a0524822408b800202d424d9047093e413c028811708c602e2041c001017a41246f88def022e01a405a846300a2241407390571fe6199c05d904d0a6602fc339849d109a07749a09047208a0c741fe8349006a020c0ef9055029e40d4060808b10f1077e3ac932b0f2e240c46740bf8002045c05e8051016a02ec03484a1008213a482689051be237bc33c81dd26820a34145834906860ec4822814f0faa022c81a40bb88c6127c24d80ba817b000408b80b508c6014424b84910177413c82380b980d2039c7f984bb041e2334476905309f5000608b80b900d2039c33981dd04c202d424e8497093e118c028851b00be02fc05d8001200e021c25d803503bd0006034867303ba098407380bb00be0bb49ce8ff7089e235c46c926b263202f4000932b201e05243e48ffe85db017c0438035017a2aa498c853511b2113a05dc05f017643ec9be844e817f146c02f8051022e02e403480e70ce6077413080b5093a127c231884d120a0bb499c80bf200e45840438667270102fe02f85210bfe4bfc0bf80bf26c64c6401a88d9267640422ffc5ff1ffe053c7fa45ff80be10d2290c05f20024e0c89e40c180d206bc01e80f5264a4bfc0768163032a0a5c3758397075a087c18980270852030228dc117017202d424e8497225e01a4073900300a212ec043867303ba098423184e926720a2c886851b2152016c05e884311d21d0427d451b80d2125c7308e5f0ce607749a083fd093e21344828349223e0ec4041913f01161f4a176c0b50172125c27440bba26614d485340b9822e02d423180b90892017c17693a501ce02ec8b490090cce021c97388d9263202f41308f8709d102ee02880b900be02d4231865f25ce4b5c49188d92632235c176811700d2039c22488fd0176126c9d485210d12039c30186350c6e44ec28d928c8a43039c07685208177014402f84630cbe4b9c46c931901ce4e9407685210c12017c32f92e725ae248c46d890311b224dc98c93a500d21a242ff8601208202ec33c8f872682098418e80bd010e40449ce87968177017c97388db1206236498c916f201a45748588533010e1e5c08d80ba8c13017c32f92e725ae248c46d890311b24c6403490ab22363ff434480870c0202f43cb8261063a0762290c73f0a423ff47c3808726a910d60438035086917f60438435897610d2176c05105da02d423180b90bfa126c304913500be212449d80e72011256e1fa841a927700d425d888091bf221c457488189f623ac474926b25ae2342424c05105da02d423180b90bfa126c30487412225182602f865f25ce4b5c49186090e7e1a2431b82052239182607388808bfb0bb405c805f022e01a405a84630bfa456488980e72012021c30391650cf207749a08261017a4c6446c844f267614d48b48351215d181e02f845104de4dfa2fec0b9016a0bb402f811700d2118c32f92e711b24c642fe867901ce077413080bd010e3ff41028ffe8bfb112427445218e7e1c9488b42ed8172112408b8069209613a20f0c2d3062103de33e81dc8173045c05a846300a203dc2b184950172181c0739003041e12ec46688ed272a01a482580e9228e400c392835a81ef01440768e6d01ee450c8a0895b022e039c8018087016a118c27493a52296197403486791f0e4d04130831d068642a402d93a7017a2124421890312464cfa07bc0b50106014407681171cda01a4073867f1282077413090fd022e01a433f93a503ba4c6c19b833d063a25040f080b50922109c02880e7035e118c49d87410a42136426e870705164a5401381650c120bb407b85fc85db01441769073215d182602885951b9239f47148e5d24fe12ec29b8d5a8bfb0ec42d5841502f216ec0d242ed8bfa0bb446688ed09f612ec5dd45fda0e2050c853452184c201440738521226a402401a85fc8a43039c9d2852121f618dc46f8925124649ac49a9361041e3fdc808900d0a6e197430450fd8172181c80390ad010e083c02d9397119117f680484bb0bf924ee49d91129cdb03b487e80ed016a39b43039123040a4442736c0b5092203b4231805101ce44e489a9113201200d425d874109f623ac93584308bfb459473684fb11d623a49358935086617fc2fe86f2a27302d4231805112761cfc102911d25d24b447ff50fba14e400402d92b29277442c7fe820f09762334476927690f30a2c1d8484b844218ba290c8431096248c49d88788a2b16642d084ea83c307844ac40c18a42145205fc0c1000a02fa87cc9250d1123f61a188fd03b142ce1a18136a143167c2d484e6a08309bc3794bd58c3a1b824acc5eb032520b632d88e911da24d4493882c90f321e431b88df8d12081432d865d22524e948b74879a272196c416c6f30bfe1a22303c6072286127c8a04607892a125c8ac435b841e12ec98041d3a4ba1a2208bc117208202d4076904306b6413424f81d286b7045c8208051016a03b41ad90492086118c3a085f525750d6e821849703a707bc827411781da02d4231805117aa017c08b90f503a643fc24f849b220243e432f873f0c6e4cb20e9c05101da045c87a8bd500be02d4231835b2142)))) (q (q (ReplayFast.packedGroup 6 0x48b228dc08d09a5143e0798fef213e143c28d402d805a12049a6451f808a071a287d09f0a1e48b402991a901e607d47f7405381e63fbc4c9922d00a6147a6f7c04911ad014e0798fef00a6080c8ea4bbb808a03ba554c5e91011264e0798fef00a6081c8ea430f8092195418781c8909f23cc29e483d8e0e077219ec2db0c2e0722029c0530cf203cc7f78f451e860a140ee81db002a002c41e8747245a082410091f522da0cf419b884f076208fc422c6a5044520f602982850cf2076c4c98053050a19e40ee80730016076c0798fef1e8a3d0c41e922d041208048fa916d067a0cdc422483da1e603cc7f7883d028a47d24c9c6150e2e17a4481c401101123f618381c889bf136c26f48d78c96202e18281c88a37052c8fa428b895e1a9a0e9c6710d2d0256169835680a748bc0798fef012a074c916828b00a640cc02288d68517002c007800d01e63fbc145920b08fa48a2145c0f31fde4a6c4c9916d03fa47d2029c1d3245a03cc7f7805323aa07b410181f9235247d48b6884d00920a2c879405383a648b400580f31fde014c8d481e703e245b48fa80491205143e07988fd1fdd014e0798fef10164a94831826100a6021c9ba921b01e63fbc28790f3028a051c28d91f48a1f03cc7f7884d123e47d40a8922a83a7002c0798fef03ea08241038201235247d48ea916d009a0124022920b213e40cc24181d32436016428790f306860764130828320c6021c9ba450f81e604fc7f741d381e63fbc10491f503ea46a44a0813f21e5025691781d32066143c04a49938a3603cc7f784872451143e079807f1fdd02560798fef012a48b428788d7a2da079c0fe91a90a3f47d4426851f21e5143e0798fef1e8a3d0c32581c911ae43cc28791a903e2264c8fa450f80e6143a4c9c0f31fde0c14481d09f11fb053428d48d781e63fbc0a2813f23ea0c1484f409581e63fbc0158f451e8607d41048207040246a48fa91d522da23f400b807700e601bc90d90f320c604fc0438451213e235c182883f0386044c1128169012923f642793590c2607240e382fb047e0a041d8833d03b1213e12283010385212633f81dc908b07240e38301047e0ec20e9c0f31fde074c8b6820103ce07f491691a923ea213441ed0f301e63fbc28fc1470a371f3491541d381e63fbc28f91f503a646a40fa81ed0a35147e0798fef0406082428dd1d5245a091c42141d381e63fbc7a28f4303a6146c8ea41d383a6091c0e393070c26185417d9359050200540ed8223067a0ec228dc207245a192c42681c921e60c14145c13f213d074e180851a81e7039c91480ed23aa074c14591f501e6010424d808500d246a40f787cd245903ce07691d52066147c879920b083a00d425d884901c2418c043805b01e601ac034921b2352119442240f38a3e43cc81980ed23aa4e1c042909f007e03cc8b681a70456209c41e80969093074c07691d508c6125424f921b245a018439f88808a3f40cc0e980ed23aa4d2c905851f08c6127c914922d0c1312ec107873f2601148647684fa8a3f03b48ea9323007e147c8b6428b81da475414581eb23510a2e07691d50516081491644d18caa0722145c0ed23aa3d147a1884f03ee45b2127c2d307fa0d5a0e9cf451e8614848b6803f051601ac42481d323524c6c127867f03ba14bc0e386550faa0a2c915852122da093c0e991a9060a250426841d39092074c91644358b1e156a127c28b11fa1244905852122da00fc0e48849245a184c0e180ed23aa48a4304806b1e8a3d0c10281ef23ea46a44a0931b03ba045c8798337067a098410c906300b60ec41278435206523f6145806b0a4245b401f808490f30f449284849851601ac290916d007e125c04246438152048a304c28b00d614848b68287807e0a1a145c0ed0c1248b4145852122da00fc8ea899303de46a2304d21b2456182423692288c13190c914852122da00fc32581c90c120a2c90d81ad01da039c424484f807e01a4287484980be0f448ea903304b6021c1d2821d0c0e48bc33686970e3224ec90584250c5e1e0c73246098516486c290916d007e48ac07691d501c2039c83192292066017c2368609245a210e32581c68c13197c39f92e71276236490588ed258e0c32145d21b0c120204290916d007e03b48ea8f451e861284287864b2352072414581eb23e90a2e304920b08c614848b692b5060a48c484f863f006e0a2a321c0e120c51826231852122da00fc07691d51e8a3d0c32b849d0392071c91683d101c2418c0739033040a07bc04391f52352181c98b922e8a4303b48ea85210a3e43ca301c505268514860738521036a03b48ea903304b208ac3019229278a0454915921b0aba14d42368c268c0703b48ea8521093a07ec91645ff8b864d72290d20b0072190c91580ed23aa03840739063245240cc23c822b0976021c938451f83f6078c0fb922d235221348fa451b849e070a268c4d121e5143e339864b268207740e4852f038d135e32b81c889a3050c84f4303873e096a176c657038d0a3e12381c6851b00fc0e1428ba6be4d320e9c1ef01da4752091c4d10b26135a08bc67f01a20772078d27f095a163c27240c1851e19e494440bf81ea030c97f40bd851e25aa05cc3ff06ad02d63dc850f0ebe03f2045c63703a6083a041c0610a3d00060008117016a118c05e90490106) (q (ReplayFast.packedGroup 6 0x165c70384d31b4a1ce425f80ef27424e546ce863d0096362470d886f125e1afc28b87e91b714e8611784bf0e7218ec9db846327414ede61284e108ca368270dc63d045e06ec0fb81fb05e236646d687c91b71381e9d68e07272a01040fd93b71de9381e2cb85a90082135401e803f045e13049dc8e071c361ce461a81e31c1220f633c883ca773010401e93a902c22ca4081878318094ede02093b5807a4ece3e393a8a75b3604020803f007a371c0fd8de327521f1c2cb85a50a4d4ea62cb85a50a594e8698084329e3b3c7439082071bc619b46f183990756096c0f681f9040637346e38dd52682192c1bb81c49e3b16a42cb84d3274208bc1cc83ab04b64ea478e87390eaa30d29d4c4bf1e3b081c7904f0b8202209a783cf1d1e0e121c7854f1d88e211d478e53a782c2040c59453a1a74201e49be8ddf07320eac12d81650b2e16940b3929b0092192c10193a726a614b29d3c1ed1d054e8603c8721017a03ba986c4c126194e764268e270f9a051c7334931926221cc219539b8f921d8a390c3ab07421c849cbc0d1052d4e569ca804d008236329cacd9d007e396a9bfc3432629370e70c814b1da52fee0b28163029604fc72b8e27068604ca390d37f0e422fec6e14f3b8096381a6e1cd8d26fa081c0ee86731cd52fee390937f26fa07e40fd81dd0ce636b2499cdc3027e3712390d37f0e42371c0fd81e31bc64a946e647218b2e16a46ef804109aa0e641d5825b26fe3cec9b180410e4224cc72d84c117f630d413593951c9524ce02081fb03c624cc2608ef5254a3a22499c1e30c7a00f4390869b0052058459486bd186a24cc41a93950376040c7044f3b9cee07ec0f18f3aa6ff377c01f937f1b6a07b41038f3b9d424a9479d537f8b2e16a40b38165253613546ef803f00520e641d5825b26fe36040f68dcd03ba19cc1038de2a6ff1c84117937f098218ec4858bfb186a24c4135887308664e546c8847d1d214e560ee938b8ce61d3a9bfcd9d03da3a240ee8673040e3bd212fc1af04bd4d8e9bf93631bcd4dfe115822f1ce5377e1cc83ab04b616a42cb8ddf1d8237449c584d31ca208c49bf84bf1d694e2e1cc83ab04b64d929c1c59f26eb109c273536582ca059c9c14ddfa6ea0e641d5825b26ca16a42cb84d31bbe37340f181ef1b8e210c6f14ddf82ca059c117937f1bbe12fc94d8e9103c601429c1c1c7035a1864013537f82ca059c4fa89f7004d377e6ef84bf0972375a6efcddf09823bba9bed37d03c607e46c8537d9c9607b46c65379a6f207ec0f78e4aa6f339ac0f18e98a6eb0e641d5825b26ca05940b38e9d26ea009c0d681e31ce54dd61cc83ab04b6379c2d48597084a135477c937926ea39ca9bcc619038d4d962d481650b2e059c0d78027084a186426a93651bce4de40e38e72a6f3109477c9375845627dc25d8f24a6cb165c2d4842509aa4d942cb85a9084a135411689f726ea375c25c8ddea6eb10949ba53658c3210949b2822f13ee4dd626084bf1ddd4d960e38dc6a6c708b46e34183823a060a9acc5c526ab0f544835353860e07129a4c09302e54d1e36186cf0c5d4d0e327864d0a494cfe1ed85cd25d249b43b78786a66f229445f46a38fca1a8c2d55331836206bc148532d8b66403a088c111025b1e0c2954127824e04b401353258ba61f740ae85b311654c8610f82968f0f1b34360862e8eef1ddc3c3862e847b17442e98d30846f08f41c08236908f178c42384eea63348047ee846b24214be6232847d1f754bc62e3877b25d30f6c3fb51398b9a44e2946c3b705424a32968cf8d22c607d488142998f461794404429585320e7c14a52c781a21c1c15f8296a5771e8c73152b38f4609f294bc29f251b085c11c52778da61332938c70524bb101494752579142225a920c67d03b548c622f9304a45f222c441522d879e49b2915c06f03b148a698d84e8a437226c17a520b896a4a528fac3c507862dc28eac651038d46a630f9330a2df089c179516d868601cc9425169a5e620028b2c2fd110608d28b0c77d062545762f492c4a29b01cc0ec514b8ca207128a3c7a51011450e4358892a28344f492b8174a27f085c1518238a27b1adc2da87eca2730f6c93651358716089c17a51338e0a4c22897c70701a213aa87ec4b5018e4a5287dc1cd0f1a0d62879c6d10d8a18ba839c3d920e542be05090aea163086415b80d10e2a101414b50af8136009a855c2d30629429e3bd90a6a153166c26950a787b216fc3fb509f914a219a839c5bf206941c60ed854f0e1e13a2831c67903b5415e0378296a0ab079c8bd50538ca20722826c5050ab1412622e862ea08f073c196504181fe0c5281cc891114d40d636a926ca0671b5c054825a915f0b340e788af2023224413c48b78fba1e4416688b697470fc41f98ba2a01f040c0b8500d874a095a803c5050a49400e1cf8256a0030c4c1868524916f22dc4004ff785ca08ea7fac67303b53fbe7f781529fe719540e24fef90b221427c3c5290a4a012c8aa4f458092070a7a1cf53201607f48114e6d8c960712730c1c50386184c00581dc9cbb192c714c03f038d37c624b938a91af19249a9450f80da4902060c06f018103ce2f08808817b01bc05e405381e63fbc02991a90a1e079c46b804922d9264e476873b09f5235e2878053235203cc7f781e703e207d48b691f511ae) (ReplayFast.packedGroup 6 0x251c77e81011cee3b946f78e24820300ac1d5839902c20e8409f814d184a128c0808b3916ba2de43a1841b0526209e4268e42820305940b1808f020210c44648827158615c43a181351c85309607f8d410e864ecc79a4b698b5205942cb816702c6378c6d68f211e1e11c49b18b69045639ac0d6929b099e12945538027009238840f68203027e3a647858edc96d3378c6d68f211e1e4d8c23885a902ca05842cb816703f239ac0d6929b099e12945b48c25154e009c02481bd1c42040c65b536382ca059c25d8ef5253644c60fc8e6a9e6300cc30493631b5a059c0b28427226206bc01381f91cd601247108f31027e3902798c16702ca109c0d7802703f239ac0248e2112823cc29b1d131009e4e849b153a78ede1d8a9d0c645084e1a7497187430cfe16a42cb83a70b4a4c6c46b879f099e1d8c3b786e0a70306bc9b441179092045c14b537f8f560d5a9b1d1310b3e16a408b84eaa2634d8c6c89131006605942cb85a502ce07ac9be8d99253637bc3e68526a6d319141d385a50d3a18bc3e487c30ec54d8e898803303da080c9be8e831bde1f34704814d1d2945b63b787f6a26318240198dad03da3a62798c14b1db93c761018edc9e174dfc7204eef805600bc6eb4eb983f2080c72b4ead86ee0c526efc7c90fed1d5e1cc85970ead021e04393808c1318240b281671bbe4a6c756848309123bba756cda508f636726efc033040e2e52304c033040e18226e8c6250dd135162d4859f09c9181e04386068c1336046a28d9d006618246d24d45806605940b3929b172b07ec6c6463d80961baa26ac05908a50c2634e92e280f705940b085970b4a0c24089403380663af46e8816300f618f4758865f09aa3654020803f1d5a394423481ff03d23aa473f8eb5274a083c9bf8ecb119238b496b80610a76114a26ac201041207d47288ea91cfe0124706816326fe135231ec07b00663af431e8d950402351472880491c1918f65ca807b00663af402785a907560e642cf83a10b2e010401f82551ca207a473f867f03ba0344963863d09d5351610481f51d5239fc4a084d4980b06f412a4b9580f600cc75e804f0c9e19443268e510b2e16941008d95007a14b249cc20904023aa44058e5080f700cc75e816502ce01ec01381ad035e39440f48e7e80f73ad40198ebd1ba21094756873b041e233447684bb08f613ea019cdd1009e16a40b2859702ce01ec0198027084a109c7568eb11d6a133c25d8465154e24e475c849f1b2a01645ca8743180a3b125caceb90c4e19141cc85970eae1b8249cc5631d6a167c2cb85fb0bea2b02438c4250b2e16943e485248eaf1f1c3fb403380663ae40d68e51035e39fc3e6893881071dec3fb403380f61d5c02786450b52167c4388d9500663ac424b86970e8603842754033806611b475a40338ac621c46ca8dd1035a394401981af1cfe020c46481e51d522e54756932b0f923b225cac5970b4a12743e493870a51020e0d78e7f00c619ac0d68e5102ca058c96b80832676114c7168ecb0a6204f41a3893983ca3aa2438c1ad1ca206bc0f38e7e8eaf05940b3936880f701ec75688711b2a2e5475c84810022004c02786451ba23ad496a84bb154635143a1869d0c5e1b843ab87e70ede3b2431f89389a8b351476286951d6a3ae42cf85970bf617d43948d609a8b3ad475c859f0b2e17ec2fa8d3e972b21c46ca807b1d5a00440098dd1009e16a42cf8eb508fa2e542498eb100b2351433684e49a8b19141d385a5180a3b1434e9130980b1ca449d4b9590e2365403d8ead009e3ad423e8dd109764b542cf83a1154628c43e08ec5251e3b2c594c7ff1a892a8e2d4859f0cda19c4272487180f621c49da8eb890e718743744871807a165c2d285630a4d18f634e84cf0dc901ee020804b1b2a383403d87cd165115d63fb86e6809f377c31e804f1d5a01340208e511b2a01ec10081fd1d7a1f3475444d5827e38b203dc04b1c1a01042ba8d94809f18f46e88ec11bbe0e641d5825b0b52165c216863b0982135402782311ca200fc0248d951c1a01ec2bac14d1d7101ee024842d0b2e169403d81c50caa14b203dc03f1b2a01241cc83a700f6120c75e87cd10e60c5203dc0491c1a00fc6ca841d0052058421988c90aea2a8c5b4807b011e3c2a2bac0491c1a00fc6ca816502c2058c09f814b1c5a3aa498a813506ea15d40d2404f8b2e16a421684d50c7a374476084c11bbe0e641d5825b009e00fc0248d951c1a21c4594c14b1d5121ce24087c71d7121c64388e0d060e4e9c6024871885a4ea2027c5970b5210b426a863d1ba23b04260863b1bbe0e641d5825b1ca221c46ca804f10e6365472881fd1d5121ce2608163172a01fc0f38c251cfe45b4716811d028e30c42b88eb890e339440b08b29005200f47068103037621c443984369c3702cc8504e078b3e139a31ec63d07320eac12d8ddf1c0e3be470d8db1007e00f471193630b2e16a426a8de71e4a12ec9dc4e1b8c7a0e641d5825b1c36081c79b4e1b83f239cc32581ed0406071474e8ee10ce60ddc9a04e07809a010473981f91b611afe0a68f308c7b377c31e86bf0b4a165c437c041007a149a35fc63d1bbe3c7435f93ac8e43021c04b46bf9b5208bc1cc83ab04b616a42cf859709a6369425f85fb0bea30ca31ec3990756096c6ef87211e3a4eb411780290b52))) (q (ReplayFast.packedGroup 6 0x379c489824703da3b023abc5a90b3e1d5c4a3c06f17f5244e02285a902c2165c0b380b105da13323abc04f1bce01140d685a902ca167c0b38027084e139c35fc04f01ba379a027c08d0d7e38043ab8e9d00de225402747578eae36c40f68ec10d7e03947004895850601bc82588948eaf1afc700808d128d1afe48985a90b2e023426986bf1b62167c05984e70eae3be425d8463092e3cdc10789931199244e2d48597011a134c35f8db10b3e02cc27387571df212ec035804f084e13ac4fd8e9d02ca16940b38aa5004e00f401f8e7303d23cdc48986470a592a9630d8aa5122611ec79b475780d601043ab84910c36111a4fdc6bf1b6202cc2d4808d0b3e01a402793ab09d51afe05985a9011a167c35f89fb000a2fee03b84e693f71afc05985a90b3e13ac05985a90b3e0a1442484e691fb23f40e483050a511afe74e81f113f6079c7708e731bde388c3e686be96d3106495e4b398bb6061a4fdce9d03ea3cda4a3c06501c6013a44ac5a90b3e212427248819102039444a493383d20142440c895110200140388d4492573b140f68ea0909301dc42448d1917a103a44ac727110316a42cf8745000a220441f80ee91031d14065800490eb21d473f82071d3121d60f681f51d7920fe03584e68e4f16a42cf84ea8ccb0dec20d4609819603ba280c2031d050d6e00c801b0cda4da204bc005012e032c6c240979b2a001404b8da100ee36441ad81ef1b590d6e6ca8005012e368403b8075075618246c5800b07320d6c28082548c1336440f58d988a031f346f78da909ab050c6c4435b90864df204bc0b3012d0ace34e867907420e9c322938125c61e7c1ab41178c8a1a5a043c1431c1101563938ab08067186430d8026800b013c02a8117010e001441f8f20800b001402a8087022e19e4019804f26820acc328803f039208141bb8ed68567021c01981fb00a1021e0028055035e1d5c43a8609010e11bc23d8eea810f182443a8055022e19e40ee82610cca1bb400281af0eae07341598eeb09aa197c02f80868567059c0b28055035e0d6c01386190c1200cc43a873f022e19e40ee8261268202f43328005073205842cf83a10b4a058c25d820f119a07ec44a88ed0a0217bc0d2840b08360acc456894906ea08942b081cb00010d6e01988750e7e013c02a8005035e1d5c08b883f06b61992304c03310ea1cfc0278055000a06bc3ab8117107e19940b28167084e009c01f888106b70d6c01f8608910311ec3044875809e01542d48597000a06bc3ab84cf022e20fc05e80330cca0eac0b2839902ce3bd425d90a1084e009c01f803d04aa39ac710822b277120fe05e85a90b3e20fa332c055022e013c2d4859f017a19946f1883fa742139a332c03300aa045c05e8005035e16a40b2859f02ce199401f9375004d19960fd8dc6822f01541d583a1022e3512304cef503f6396a02bc42709c9015602a803307560e6402b8255009e16a42cf85970cca186c31484eb0c124de2332c0050cca1d5e0b28167084a0104013466580660eac1cc805704aa013c2d4859f0b2e133c9bc894709d518263a180830dc5152e3838292812f16a42248e0680af00142d481650b3e059c0d6803f004e109c273805581c20012015c0e109cd00160028da51e6200cc2d4859f09ca139c0f680bd1d21001602780330c123cc45b485a9075605941cc859f02ce001425b802b09ca139c4a38255253602f402a84bb03da3a2202ac1ed03f2080c6e68dc71baa37bc42689328057001425b80330c123cc45b4804f0b520eac0b283990b3e059c6c084bb1b3a4a6c12a8056800b013c01986091e622da42d481650b2e059c0158d811b4201546c6929b099e36746a28947044a1d04232803509f624ec4758005107e025a02ac02b1e6216a42cf84e507320eac0da82551b0200cc115804f0c123cc45b4864502ca059c3a1866d128e4b542128697087a0154013402b809e00cc3048f3116d219141d581650732059c015847108fa3c1c775929b04aa152c78a869d0e861d5c371454b8b52167c37684e4805700cc3048f3116d205940b3802b1bb601640f681f9040637346e38dd5253624ac7778dd70e322202015c03303f200aa02ac741140500ae02a80330c123cc45b485a9075605941cc859f0b2e16940b3802b04aa21d49be8eb9035e21344568e270ac239ec29d89fb18622fec0138f3b25a900ae01986091e622da401581ed04061994746402b8066441401544d59dfa13546fc402b80aa00cc3048f3116d2080c01544d5817a3a22015c02b11a237bc02c816702ca4a6c0f684d5109a22b459c8e3312123c0a26ac16502c6382409f814d1c563a542a581351d4a14c433384d49673016459c492b92561f342514b398e822202468c05902ce059494d802b1d9e07b474188d111d62ce446688410e4237dc05e8ac31dc92ce60b38165253610c476748d1a4d62342561c72d09f5040677e8ee526564d4c7a34057928e139202ac033045608943048f3116d2040402c805700aa3a3472f8e3726ca21340248dc2820300cc11586091e622da40f6820302023a3472f86659da621346f78e37027e3862080c033055a0aac14f820303da08ac3048f3116d2013c0b28167083e13ec47492d725ce19643328101084a4a6c7258e772702395a080c033045608943048f3116d2013c2d48597099e) (q (ReplayFast.packedGroup 6 0x6b432283a70b4a1f1c3b1862f0d8a15fc08b404b808a3512019c83f005a00cc6ca8d8d03ee3664426883f03ee36646c5859f0742165c2d287cd0f86156c6d48dbd101214dc02587431b4a17ec6da85f50ffe35c2025c83f1b5214dc2cf859700963692019c83f005a00cc728939d1d71012e2fd87410bea35b2019c1fd03f23aa403d803307560e849cc9057115900ce1d0859f00f64a3c762884d1c5a069c33981af0c8a0e9c2d28ecb00661f2433187ff1d6215847648763083e14ec3ac8641009501ee33981af26d21f34438404ba61e2b8c34c862e80671f242cb85a5084e01dc3e689fb000a011c292402da6fa39fc72881e71b2900a6027883f005a01ec09e8dd70f9200cc025807b027a20fc6eb83a10b3e040401486ed101a1d241cc85970fee15d40e9859f0b2e17d42fd8b6883a73a540f38e66827b1d241cc8597154a0924022875703a61fdc09e41d38c8a09240e28aa50eae01143a4877d027b4b54373410180f620fc3e18dd70f762a9402481d2805301ec3a48645107e16a41cc859f0742165c014869d0cda045c0808dd70f9220243fb87170dc21b8c144824d09ce123c93f41018cda1a743a4864507320e9c0d68aa50492012400981c50dc64da43bb8314805301ec025864500663a844408f351e9207c455282490eae3b9401481c51dfa4d4c16e84811e8e04043ac8de680f701ec0ef80331e6a012c09e8e7703fa051c4138ee483bf19cc8258285003601cc15981da827b19143398aa50492002c0e2933926820ddc79a81511dc901ee2cf86ed1849016e71781471db5012e322883f074e169402581af112a36043398d8508c601ec3e1884d0f9236f46c5876300b604f418e931b2682076c6d0801b06b6098433389090c5e36d446c86990ffe24dc37a413d907e01ec3e18dbd00961f246dc8759109a362c6c08463112a04f403b835b1b4236d43ff879880f7012c41f889500f6362c039813da6721c9a03dc83f006636640a48da8809720fc0198da900f6362c26a883f00f6362c6c880331b521d241d5859f07420e9c2d288c71bae1f0c2ad835d1b7a19a419485371a06012c530835b1b6a203468386ef18ba035c14d404b907e1f0c6de80290096367409e81de80f720fc6c8863f00f6375c463c049154901ee41f803302ca058c3e18def1b7a363433488c7063a233c6ce807b027a00e400581350a62077e3e481df1b71233e0b2816100960ddc08948c78b3e16940b19285026e01d42ab463f907e00cc2cb85a50c7e1d5c6eb87c90a511d5e0268aa48c7f20fc6c480331b52367431f87c9029e366231fc13d107e362401b841d1b2206a43a486451b7218fc99588c9119e4b940e987c31b7a19a43ac93a30ece20a417887e70d3237546c641d3907e0e641d38dd7062a0924736413d907e00cc6d4846308ce074c6d0402d809e00cc41f816502c6231c48981b50ca22a94124804926a6002c01481c505ba00b409e93951b5a36a46c48db90c6e11fc9a688cf25ca050c9d18d8b0eb21d5c6de413d827a251c0a68e20928f07d40a68e08827b3cbc0fa8e94805b013c48986510492071416e88c726a600cc552804d0092002c41f813d115a251c6d88e411c66381471e8e471c8a18dc0168759272136c60a3813f1c3d251e6d48d890286362a489c83f0b52167c6e68895128e244a09ec1650b3e16940b18073120a0d0c4a085570279231e41f88c71b8636c46ed4dc39b32370c6d648c7907e371c01981b5154a0124005904b1bc64e546c48db51b5a36a431b88c70cb611fc93589252515378e6f18f2f02a23b726f1c2091c26053476d4033907e0e641d380331bc6194455282490092071418a87c71b8e22546fb4dc79b8e36b46c881f31b3137de2d48de3154a002c2cf89129bc700cc41f85a90b3e375c44a8df71b32370c6f18dac9bef20fc0198dd7112a16a42cf8df71bc6376a6fbc83f0066375c44a85a90b3e36c46f1cd810926139a6ebcde31b1a36440f28d9880671f34019800b154a251e41f85a90b3e251c6e648819d42079c73b457580a2079c748403382ca0e642cb81670066375c5528249008a4a6c9a98df7110215d26ebc7cd107e3734825859f184b16a444a84ea806720fc30986150c9e191432880331bee37340ee82bf056e30926e6cdd71b9a36b26fbc5a90b2e028c2674de790624e8a6eac2490dc5371e6e38dd49bc7378c0fe81f11c95378e74181e71cad376e76e82011cad36c61048db09baf375c74c81e71cd5375e0fa82011c95375676e81f51d0537366c881e91b19371e10481f11d31370e0ff82091b1936c66d681fd1cd536063a48673022d35163288253038d29860b2816714c2298c0134cb782863b6a618c7490c8a1b920e9c7490c8a074a019c16502ce00ca612c3990b2e1b9c372864d0fed20fe076883f17f7039c002483f8b52167c032883e954b09248ea4087810e3a523abc34702651afe3e68314809f3c9435f804f01ce379a35fcdb10eae1afa4fdc16502ce06bc03b80268d7f1afc85047578d7e1d5c73985a90b3e07e40f38ec11d3a01dc489d04b09d51d5e0278de70b5205940b0859702ce01143ab8e9d12264a6c26680b1048e3b044fd80db03da36c24fdc04f1bce059c02285a902ca244c0d69383004d244e0278de71226386c06e8e00932702cc273491380d636c43ab8e9d009e) (ReplayFast.packedGroup 6 0x2bda798d1a91e614a6e3f48fc49fdf0f1c7f7924285ff0bfc1d8528d9142215a945c1cf06d63e5a922c2d32489499e0338138807700ec12a52558f1a2002922c7a506a945468319241100d44f60349340a26b1e9431f4f47857208647a351318806491262ec6d118b93d1e2018f46a20b222c45082790ffe0cb2854c7ab025e0d5a83ac11b065d41c638187529b7b171c6de500da0c6403282ec5db2599211e0398846815f02bc82bc5cb26b940ce8908558a01f49042a781d900e61572806c54f245613a26c8c2d31d8214bc3f18d90a00b047c3c881de818317b420380c09dd73bac6854f498e0620327a3c70725013cee1dc83b716593cde36a86029b230b4c29783fd0fca36421c0c381081d3cd617683169e6319d43dc4f2f8f1a1bb44004f258d2a12a2790c7a502761fda78ec77d128d3c5636b82588663157c37b83309e1f1b5489c4f0b88ae128a13bc2770b12061a783d24b256d24760da8312818324740608dc29e0745c47fa91b29dfb1e347314ef98fc21f7c6be4ef58bd24dc2777c6d312a53bae0e78c929dcb115c2744ee192c6242276ec1b5062d3b6e93c8af69daf0ae410c84050e0a0d6c703867d24b13b4e0eb92589d9f13048ec4ecb8b1e42a2764c81319293b163f2821d07613b061e881bf0f020c4a13bc15f2476222c13b82fc9d7b178c9b84eb98f4a2aa26dac6b1042e08d206ac0af1b69030e06a80c281af035c8a84eb182ca0b549224ead8f021f52754d05d245645c2752d22b20e13a869468e9d910e217274cc7591bcd3a562e3924a9d231004746c5e90e064a3a744c07303b9042e93386bc820b041408580269cff10e4091491d92ea2474037831e984b15e461240c18182247403981929cf7047c0ab4e77839e0d9c8b84e73903a3892735c3a5072e0eac4254e67874a0e5c1894e5f9a0204745df4e5b85ae1d8a6f3cde7006d391618983150092071a721c9fd140218ba719c855118538965738aeb0c5d388e3588c329c4316d42dc8b7692431e8c4904e1f89661a9a6d0c7810fa10c9e6d0852484ef09dc19381809c37215c70cd23b030d36d62e5817c8f6b1ed46da4e078526381c14b4e0d895e12c4111484ba4a6212c1d84df987c637e2703c06f2681380634a87529bf30f8462f4df7884a109c2504ded8b8e05f202bc42900ad378e0df8258926724cc8ce4ddba47a103a00ec01d0271375e03481d89bab0e2c13c4dc7887213326e2c1bd04b10bee17d83b09b8717b4203880c9b7b043c0be4db98e2218ba6dac7af0c5d36b66d68cd49b631c0c3a54dad903a334a6ccc57f1b3136a61ff83b0851f01141474da5824217640c24da18b4213326cec2ed038e00fc2554d99887214aa6c8c62f1b0a075c1aa4d8d874a09726c2c79f0f5218ba6c0c0ff05960c5237cc6f90dfe18ba05cc2d3017135162f184ea98bb0f4415c81bf0432095a612c4570ab91bee37d87010c5d24ee232893a972b0ef489a48cb8f06232a438c5c710e1209e256882683a7196c0e941838bb2060a5b4c3bf201d2b8e1629032954b0f0c4954aa38bbe4dc2530c5df25c1180e1ea86028a030f1c28044ef8bd213ba4fdc65526a5235e33888d6806f00dc995495180ce4bfa484c3c5227901860308908910317ac44042ed809a0bb24a3c5cd25d124e603b8950926f0134802492b8b6e4d22489c5b7128a4d22481c30d10be0952467c10d02f9232e169810f1d59231e3cf87a9268d22562f089029103100c06c819290eb19ec2a6846090e3043c41fc7830a51209e9c784ce8f33046c91b47278e0a157a37ac12f12ad1a6696181848cd3176408e81848ccf4954207463f8bda101c40446038efa1fd22d4c7030abd15d61e8900d062514062dc817289df1c3c3d0880489ab1e8c40244c78dbe254a24bc7090c5d0d6e2028705100d0cce3d0933c8663101c2f6855f10121bf499e431f880e4daa159c38b07c2103c18f82768537131c26485aa83bf0ccc1c1833083a718cc46541a79be2178c24b90750b861414276413d8b86045e25686028203019c94e40978af21f5a03dc0dd0009016e081816c8067167c1d088088053013c014803300f621d404b804b000a01dc019807b012e012c002887500de016a04bc0971d7a08047284097840e44c202dc07b0b52167c02d84ee80f700cc41f80971b2a36b40258b9480b700cc43a867900b6252403d820703f2390473586510096001400581c9060a04fc710407b806638b475e82011ca219440258005001624e409f8e0c80b7016c10482071d51016e78e8ebc806700cc025883f012e045c03d81010f82016c10181451c59045e3e1807b820200cc0258005001619140e4883f012e01ec765820303da3ba4752835b0ce60ddc09e4101907e00cc0258097000a01cc080835b000a01d42d4859f00da13ba043c377026d01ee41f80330096025c00280871c5a371410181ed1c5e38ac1ad867300ee01bc721807b1c6e37b471e84750c0d021e5518033009600140058645039220fc04b859f0742169403d855b022e37bc1ad880906ee04f449587ff01de01c404381ed06523ac429d8d06827b0eac1d0806f052e076a08bc6450066012c002800b0392006c41f8097035a0eac1d083a70b4a0d5c080806f03b60a5c34e862f0ee61d8a080c1010a0239fa080c1ed03e23aa203dc0330096001400588430036))))) (q (q (q (ReplayFast.packedGroup 6 0x539e0db8c42a9cb3fcc8a587f4a9c70fb42ed811b27b74f6c0c254e18f5604d2a6fc3cf29370fd4a4d54dd842e22baa6dc3cf010553661da82f6a8d7100ca3554d786520612a6ac12f110153363ce94cca9a7142c2d554d18f3a142c2ab54cf8f3a1e9c87954cd8f4e4d1a3aec67b0eb951b64b6888d10021e34a3654cb90ce229483a54c987d60fcc68654c7842e0ef44175075859a0d9483a54c580f20562a61c3c10fd9530625986e4a97f0d9417b54bd910a20bc1728234a933496c34e9498a9771eac2b987d2a853388c6b18c450d6635e2711d4290d5e388aa14d429188545b61ec916ca9730d846ed545386c2514aa5bc2550d3a52d632886e0a96710042f494a50e1220329d1c4070fc2058c92993a324d952c63d19496a95f0d9419753a38d924e8aa56c3bf02ba225c44f82fd107252ae2c38b68a8ef040c1df815d294e0bcc2c39476a4bf497c5b454a996d20fa4225c2cd0895529e1df9449820651245b454a58bd218bc3da870f10191d863b0850d05b5528e16c8354a5eb204c5f8482b8b1e20aa8b4c3ed28121e4408f92f4866b0fb48b48334a663100c06c9330a92b0efca4a8d7880b70efc02d54098bae5022a50c6a9293f1d943f64117822e3402926c2cd06c24932a4ec3611a15131e1ec84c6a827504c576543fa87e3352a4dc3790835020e2e28082a8db0e2c165946ca933184c38b54978ae64ca2a4ac1032485524e36987f2a9230f841f38d0ca91f5204199548d902e2e2aa45c8171ac9486e90d88b0a9031724a4054898bb235c2a43c6a9245952162e287f6a907228417e832b042a073414854818db251fe3bc87f28eeb17244a987f70d8e1b643ba547d8ce218baa3dc39506ad51e63bd87f291bf205c66b42e185d20b8446f823285bf0ef416f513fa27e3a744955477913622c2a3ac6a90d66254c5bb5473a78e317c1f68c94a8e335b44078d709d73100475c53f1a7e2216aa37c3611a1922de1f486ef0bae22da16fc85710ba0bf444382dea8db0d540e6827885bf0e2c16f8232a8d7228417e82151102036408a8291039a0caaa34c57f0fb1519e1138390a8cb0f9420754578ca2515aa31c1d5052151861a48290a8bf095c022945d8c960722a2dc2d928b31dc47325457807e0722a2ac1031fdd413e0fe904ea8a74cdc46254518b722da299bd337081d1dfe3bf87d8a89f1d1c2af544d8d6244248a591b49b4b0fac6d253ff88064ffaa25c81319ad135e02684d6a893216c44d82f2a88f04842ec832f213e06129cec2bd27394936207924d05e9511644d8866a8870dac1b88ca0a8831ffc69b543f99ae204c657543da87a32841b68ce4a87b0d8c1b38caea8771dfc31753538b720f1c9a9850089a301142685439808a010c188476da0ba1da69a88aa48c031db43008768a86f0edc11a4db98e1636e228fc31500920c4a0bbc1770a3d50d69ee87f4a867176c1f9818496730fcc59c50418f064102a18c11526fd38ce7198158a85f0dcc1b58ce4a85b1c1c9b8539382c61f849c9855ea85736ec3f48db2a8531adc6b054278bda0364a12c4ad0e2a13aaa11c3e1081d50862b48d2aa067115c2f19032a83f1934374541d9152506e42a8158a82f0364a0b5419823e046c5f354178e0e0a52914d2290529505632686e2a8272a2c4098af2a8232a3c4098af6a417087c905540fa13e0caaa06c9d515ee4174534540b8ca21b8aa04c7911001501e38687130c5d187630e86e2a80b04ac0928026a7ff036444093ff00e60a42a01c3c9273950062e193d0a7ff0a5c14893fd8cf24d029fdd25327f5155618f855509d14fee2e6816122724e8c34e855ea7f317244a986c727454fde256870309d54fd628685aaa7e7219c9f8c85302ad412627584e909664122854c3ff21514fbe55e8ac1004d147e9f7851f062124763b2891ca28f10048a353ef8622195418a53ed87fe0d529f5c075027136a61698da8a7d3348c9f3cd63102635929f2cc1d27c731144098c46a57f4afc5f853e190d60e429efc6ed0ea54f7618986511c894f6e433885302a54f66376897310013cbe79787d0a7af1a543a542399d3a08e29eac65124b53b7676e8232a7a7085c11953d18ae648fa76ec0ff1db94f3e2f38192a79b1e941ab4ec99d92324a816c6b320594f2e2e184cca79317ac9b853c787d20fc468653c39d3a08ca9e0c1ff22f54d4e4309352a77f0fec20d53bd87de0fc45f953b987f63a329dbcf971efa07fc7cf53b58dfa201a9d9c5a30b2a149a9cac85d110e08da99cc66d26711a662ec8698a0ab4e5488990551f5d4e569ca81f5040243d29d6c1e7202d4ea64978926a7471f7c31f855f0bda19d478353a183b245c29cec3f70835400e801841aa72b3dfc0f48f94a7230fdc15a841a80770f440de803aa71f19e438b5383970e1bbc59d53818406081c0f691889f3307ac7cc5363a6c6219a9bec3c724854de634587d6a6eb142c3ce87731cb5387e8798e1f0c5d3dee3c8811f1ef54dae4828dc2a6d311a47e9536585a60d4a9b1c85302b1434686887e921994d4e4b387eca6933ed43f48fb09b373aac6cd82051b5d3aae6cb8eab04123afa99eceab1d0207c46cb53398cde2032995c457261f178c27252ff86d645c2974d2f320093d660e78d089eaf3d547ab81ff1eb14b9633e92c380de077224bc5e909de125c947529d901e) (q (ReplayFast.packedGroup 6 0x61217dc30105f54abe3f082d3255d44068809447288607a410093b6a88f440410481f3276d510e7c081f521ed4406880944303ca07f49db5443a312079c7e05101a24a44040f88f8aa87750eca2181e904023e72a21cf8903ea43faa1dd1591fc6079c8cf53f9a7f245c48bd82091f294fe69fc8faf03e63e929fcc1f503e246ca9cac06d00de4d929c1c4a10c9e1ba295fc5b10b5e349a057c6d7015d49ce0e79184a4bf164c27252438ad631ea196c3e10659411e1f49046a10b44b47d6814b210944fe8648fad027e4212896d1b11f4a0534840453d8ba214f200ec015003944a62c88762a1f70fbc0af94d69eb31dc4a1d4e9d895a02a49504e2d880e4fe26eac5c528f122de04986b3272a2a921a5c4ef0bd20d2c36392b8914f44a43ff912c9127176c91d8969111606144008279022a43ea3bac3e707ca2fca1a5c775291e0e4c404411781261acc89f4009801249e42f483fb1012066408b88930696301a449ccd318a60a9c1fd83cb0582106c9cc83fb06f20a6418d8ca11cbe073c85b434ba4f2314c2f492c50dda0fec8a38ca1053206645d883ef039e016c449886b059f36946654117801249e41fd811722a20b3c2f492c50e120664404878d0fc20d2c1e582c108360d7c18d82990f86397ca809447054e42dc8658e2d0e5e07a492990cd21461944199434b801249e42f492c50e1206641fd811722a20b3c40487e105321e34a2181371cbe5404153834b082e1054862434b8f1a510ca8081371cbe510c15388a7083638b485b87c30696432c0e181e92145229e20c80ed1c5e42e47ba834b03ce070c852488d87de19a2167c2cf033e2e1a167c00924f232442f492c503322fbc1f783fb10121e3437681171a123d641b182cd208e228c45388a110b2224402d8c430796542ca4a405b853e016a08bceb9001102de0b194ff032500260cf8008811f417443488910dde0a9c0e78dd52a0d00260048e9c80b7085c13c40098012066405b811700b62e2c5f98d0d29920d8c04783cb111a0b3408d82cf065522360e681cf192a0fdc06892da859f040c1df88a311422164a8592431af9023e62381b71a1a0b341b1819917e653245c583bf116e023c1fb80d10206046c17994a7112e161ca41405b911a0f2c04182cf00b6045a446c009059e1f7408b80b700b60f3c59683bd036e2d4c166836303322c5ca6488b7011e0fdc068811b2906225c17a876529090b3e08b80090332536ca2182cf2a224afa167c80f1a15023e04782a7055a2ff208bc0090332497a05bc00903320a7416082bb24be023ea399443011e2e2c6238c951a1a06dc10b82cd28ed023e0478b1716a62cb44468b3a811f22dc04780b727062e9205bc3bf0fba22dc3779273016e544460840b7859e1f7c1df81b7042e22bc05b86a9046a220c444923b107219a4a8685c9022d49ce5cb94dd177d023e04792732707544462f5273a4e6203c62252738dde0efc3ee880f042e22bc685525f9af62e1c5f78d09245f0d8ca88400980123a766698cd7101e536c66a4db585da452c572d30702450246917823480130dc400494df01210b3e2cb9487005102460488ae507960b3c00483791b6a311c6be81b7055a51326dac80f020631140db82ad22123d148404ae58012526a167c05b17150246004819929be024205bc3cf02060efc3fa922d0eca16b492f82f8812351c41ca949a80b7203c5c4400985760b0414e80091af632545c58c47077e06dc081805b29b635f202dcdb51d3a490a004c2bb05820a741fa8199116e1f74004805b162e2cec596938307e6176c10b81b7077a203c5c483cf28ea08d48b2888506f251b202dd4db03320a7416082bb0012023c2ed83f307ea22dc20c83bf101e324c62282170dde06dca82947716d2016c495946d0b5a02346b1888524e64d72047c80f17e1002615d82c103322b945748b8717de539c6488c4307e6085ca3b82cb059e51c41e794e5083203ac0728fff00a24114049808f012202dc27e88ed001151c61fa837928e154461668103288a541c0f394e2a88b0b341df810320ba5114179550787e6046ca83550f823a4fcc334550b90ae225ca85550d96a633e42db8b68aa170efc0818b6905ee16b43b287f6aa1348ec9665507a81e4172a6bd23b11420bf40c082710655223637785db02be0b341f687dd0546531c10b896d10ca2232a38cd7b170e2fbc6698d7907e6176ca4a8857247619a40c2943128e12236446880129ae09e2a82c3f10fba215c42c946d05f9540e16694c6a5ef06dc657434b801a003c11192f685030d2c1404f0782c23c1aa80cc53174a317ca048c889cbf506472f4f078b9a3c1aa65c3eb2995496e322925a95530fec55454ff81f20ec27accf5919215276a4e8cd4a9fb171c29353fb880e05843f083db27f50d362039135053204e207cc34d01f153ee1f09452a9f347ac39791e8a09f17949474f579eae0824827505fa08a417c1008f56a9ef06cc0118019026a0d72a7ac6db0ef21fd2a23c9d51486288c5348ad507de511aa79c3930fed4fe60b187e124a64fe2a23c2cd288d03e607c94f18ebe0b6aa04c2cd25e70faca2348cf87da1e44a0492f3208d22de0ae815f162d0b8610b88b685bf057416f82e102e903561eb80d48157171c1eb80ab119d53be1f69408a9db039c82a54eb8bce4ca2a74c947170d) (ReplayFast.packedGroup 6 0x47c46251ef86da1e34893881f10260b946a78d571a921e9467892f303362f628edc7c10f761f0c32586910c8a19241408dd51e665544aaa91db2aae47bc1b182eb19ce456c3d585691a5947be8f7901caaaf19146ea87e91e65476e8ed82eb0fd244daaaac371200d55463e087bb0f8619241b6900706da47c63e087bb0f8619143248dd51e6640743f491df23df11e48f551e7a3c2476e3f491dea03b468c8f75007a3e2478423c91ec9e670a0432486450d221a4c3e187bb0f8234e46aa807f06e63ccc7df91db23de401c80e8d66a00f12e48f34f338ad615a46bc90071ae50a0632486450d22192c34987c30f761f041408f32aa9316ec2924f8980fe3e2294dcfc91f36119c49c8fd29fa307947cd4f33aa7655247998d55185a0ab47e88f43197a47d60db837122113f4615d8c7b033e48248fa8b71022e350a799d5492a763ccc7e8929b034655447a19495055a302c03f83711f7d5546904954f09ee13cc6b1554f80a23f6c0fe91e6a537068caa4953b01da40747a1929b09ee471c39b9220a537311466a8d63036e457e27980509fa354ec0d1819900fe15ac2b48d6f17e21eac3d1852b1a1635f407f836b29c53ccea9d81a31af2553c2b5953b034635e41938d6709e201fc7ed4961a2be079479945658fd23f4489d81fd23c10a064b082810c921914348864b0d261f0c3dd87c12aa25524a9d83270aca068ca144565864e5524aa1881125361adc6a08d690aca1e8c6ad529b9856312c2b287a3187935266ab87a31a913f667ec955303ca4a6aaa9c7e91f213f663f48fd11f46119c49c8fd8aaa3192432586930f861eec3e0954f8a5600f40428017007a03b40cf8f43022555362d085930a49258614086490c8a1a4432586930f861eec3e08960aa8b16ec292953d8b3217ea613c05123d607f47ef4961aa7a258461381a301ce55141b88f432a9e55327a1c3c92a02106a4b0d53d0582068c076819f082e03ac7a1954506e20dacaa89553012630244b08c12aaa733144b08cfaaaa32d244b08b54aa9f331465d84f10ad64882aa6c37119a555168f791df23d6408c2fa84bb1ac154f6904953caa7f440c7c68fc303ca3e82881d53f03fa07c4881553fa24e079c8c5553da03a309e6138e23236a07e48934e23840607f488a4c279f1a3f0c0fb934885031924322864b0f860a047118c272a8a3de480ec0e70245309e71182810c92191432586930f761f04358953f0b7a407461485672a7a309aaa5c5c30a4940762b585692a7a30ea7f8c7e90e3a3f147c88ff103ca0a147d14e238c8a1a4432587c3203a068c40d8e232a930b048015193a3be07948c9501d8f86192c34986450c924074140554780d2077280ed5451ef2068c07680e7103640743a0805103ee47aa80ed1cb203a46ec25d84791a7d5516aa28151224d55160fe81e7231624140a390da9ef33e347e181e51f4224147bc52238f564c6a140c7bb0f82488c1405543a346457c0fe8fe6a2bf1fa48af51a38fd247c2799c7e923450a06322864b0f861eec33787c100523ccc8ad91ef2a8207940fb8fe723424744034934101ee105c14052238fd21cd49115541a2b607f48f750038796400aa9fc0a905820962904c0eb02450c9e2e18326a40f48243f492069ef305247bc4fe79fca1fa47f350078b76401a999d2630bed16f62de93330bf554f62e19006aa770f3c3fa523f8b7615bc91f5539a6fa4d440c2553796d24d4433455358da63752a47cdd50c7e1b1ca475533879e3bba3fdc405100d1e160db805085171b1c14546d98db21e143fd54f5877e05c282fc06f254935166a284e892af4b944ab4f579eae417a922c377248953961dc94e4a65b0f64a7a4e218b623882465c3d31195482e1df932c81a7034c9054399875600a4354839904b522be1f488ae817f01b405f49138786244aa98c3ed18b554be0fd81e3233551c6a389380aa5b5424486552b87ce0f8c1f08c64aa533f2c23d8fe2aa4f0c4c2918310aa4b0f0c0b9552387260d5aa72c3c329c954867d581e722ed3e667cc918103da3ee27ccc2031f31547e7d3917303e246aaa8ec5d30baa17445f6551b8b3a139aa8cc3e50cd1545e49c84e8aa2b16742d384eaaa27178c2ac550d80ea1182a85c67f0c5d35166a28460aa0b24142ab51e39f7211a47dd51dda3ba11ac8f14e1f8c5e087470f54c9a9463f2ca648fe292af24144ab9240aa030e741c98312a9ff078c0fc8f9aa9af06b4a6b4eab8afe12a217dd05505f63afc6cb81f51d01366e6cd8eaaa9cf16742d384e4a9cb0f1c6104dbd87a636f2084c50902114fe624191fe9b53058c6d44d9b9b36080c1038ede9f3f3e7c9fc54dd877205caa51d4a3240a11ac90a54d78362095aa64c4691fa9528e23b848323f152568d88fad03fa4442a43c6510dd152163548028a9073eac0f891768c8f191c3258312a8f304542ac547787de3192a3ac3c30556244a92fc58f24bd4e06888917903ce3eb27cfd3811f3e07bc1028f969f3f4e047cf81eb1f81374630b8dd0a8e351c47ce81e31f1151c60fc81ed21fd51b64ba855685ab369454240a38146009a084c2d5021151363288e2890e7184c43954438b6216cc2d78b7a901b01bc40653b7a6861ba2767cecf23d524ae1e2892a9d4b483c90f84771fb520362f48ea501ee100440647af88021ebca51430190c6))) (q (ReplayFast.packedGroup 6 0x1c946d585171b761dac4a1892f0d7a32ea49fc1ad11ce367c32b89271b261c7433b8db70b3a109c2ca87e50b4e0ebc3ae8dbf184e36bc6d381a90e3a196426b82dd090a36ac28b8dbb0eb21dac49f88290d3632ee6d981ef0eae365a64ecd9303de365a473c8e708f6120c231931f1b4d239e61388e71b5e118c98f4c27835a192c4694961805e4c9a493c7e50fc6109ca8546ab8d56000c9ad45218a42249a498c469006d242e39f8da6920f18dc241935691eb3c442388f2291cf11f479148d38fca1f8c213947c906b07cc74f4831898210ca39bc7371b563c342358ef28e6f1cdc6cf84751dd91cde23384811b4500ae2d3859d0055018e74980631e111c763f287e3035a109432b862e8c7318e425c842e8c8718dc31a8f008c03239c4308aa48b7b0dec9ce45758b864ebc296454d87ca0ed4166840f21f622ea29ac3a528c113ce1ea85bf120d13461fd8808886f046c966836527e50c9e256929885030c1c26841bb848e0bb20dcc8f50a89044626080351262242a01cc83500721924322864b0d261f0c3dd87c1022206e414081bb064e12047bc8fd92aa61eac0fb81e526921fa47f8900f1f450c9eaa195411fcd0a060dc811111a620d401c82810c921914348864b0f7619bc3e0832709e644f43d587a5086e37c490b87e9243113ce4b0915b03ca468221bd20708ca2074407881b257a298469486af24410c9e0dc811100720a0432486450c961f0c3dd866f101e20741938437226e464c48280692682438c3d587a51a6237c429a91fc886f1fa438e8737227646f490681e527564652193c11100722074407881b0372234c41a864b0f76119c19386af0fd21c7439b84372292471490e81e52756465a21bc2810d221f046f887a3257a29846944327906a119c23c81110072206c469864524260a0432486910f761f046f887a30a9a552495e41b98f761f0c322864902221f0480e883523ce11e48f587e923d90446469883500720a0432486450c961f0c3e0811103720c9c21b8830864f06e408888d3106a00e414086490c8a192c34987c30f8210dc193954e886f13dc2798d350b7a349a193c05103fa07947e4929b1f36119c3d5931b1fa506e6076811111a620d401c82810c8a192c3e181b9086e0ab461082590152349c279873723d506e608888d3106a00e414086450c9606e415681f718420964054915f1a4d06e608888d30502191432587c30f7606e4610857506e232ca0dcc64b0c9220d43e08645050200e44698111064e190c0dc8601196606dc1b1910b19d2119c3d58df1221906e632581b91efd190e0fe8481221518063e187bb0c96540473383170222234c41a82810c921a4c01e808500ca01ac033806905224d946388ce9039e45d42339172864f474439a91c68223234c01c86450f860ac419381110c0210dc1b38c150f4a205c6264601822200e446986450c961f0c3dd85750562180421bd1b50e6a46ba088c32711a620d401c86490c8a192c3e187bb0f8210dc0768821022220c427995450c86358a418d54f23b212047de411186da0d9caa28cd50222342a300c36d06ce329440b87a506da0d9c66e81111a2510deaa2882118890c9e01c82b111a620d432486450c961f0c3dd87c1193a06e421b86b32a8a2084193443781da309c27b84f32a8a0c9e1938d62837320d401c86490c8a192c31887c30f761f040dc91d1237646d4711846703ca3ec48e1917d244637c20dcc1b9036e1acc39a91cd236e10dc4188600993b32ec64e913708f2014265dd15b193b1cd402848d38c8a375241ac2810c8a1a4c41a88d31baa3472469c6930c8a00e441a88d3102e375467987a51ab1234e3dd87c30d26192c3228039106a234c6ea82b1193a205c6ac4c9d87c20ed43c687a31a96047ca2948d3902e208464e87a511a6337c1588cba99bf32f49278cb899771e8c30183171aa2352c1b383e1021e491c20788bb247654640cd8bda993b35643018cbe91a733cc3018c9c906b00e4140864b0d261f0c3dd8835103a32a43c6881b101e346468f87a50f46337c68b8363059a066c9798bc6906b0c5c07f881d106a337c4078d1f0f46345c65d88d3021e2d6a65dc81b03363462469cbc707d604842ec9538906b1e944078d1e82230b4c76040398502191434886931baa3ccc01c81111a360d9c67887a50acb204c6ab41bb8aca44dc0fe8fce82231f043dd87c30d26192c34886450c920a046ea8f33197600e41b99501022201fc1b58ce70f5634b42b48fe7010a019c0349364807306ec3498691050200e468d41bb8f761f0c32487c123e2401a01cc7c10c9232ec08887bb0f86192c18b810f0c8a1a4c3488dd51e66407407f82dd0c6235248f0912b102600e4233848123ca4c747e2403980720eec5b7934d1aae234c3d2937d106a33c442c81bb07c222f4881c2ab081d35263e08cbb0f761f0c3258317021e191434986911baa3ccc80e80ff0fd2204c8f88d4923b62dbc3d28cf1023e436c7f789052205476e2b48d5699771a4432282811baa3ccc8ed8cb124ae47bc348869323b647c465d525786ce328c3d2881319b547be348869323b632ec32487c30f761f0480351db8f821eec3e186930c961a4432286490502375479991db1a360db41e0878d0a5603fc8f788131aae35243d28cf1059a047c17b9257118947be3f491eeaaa3) (q (ReplayFast.packedGroup 6 0x114475b87330d11114622485a70b3a24ea085ced9041208146d380e91d6d02fe39b80650116103479184490c0e3cac01a80071e4e18dc14385a70b3a20c49358925017e3d141828ed903e63a4c0e990071e5102fe2ca85a30a5900d6143804b0ca2190c75b8207040a07bc6d38ed91d2600fc9d2880b19be3cb44948e1c800f0894032808b081a3c8c31b82871e4e00d4794869b0e36001c6f084c100c3042c418400781163c9c2068f23006a3ca438d869b08921cdc03286071e5618dc32f841f050e06b402282471d6e1d3c103820503de369c76c8e93274a3cb43ac81d3124a248c935935b25ae00dc003897d08a601842288e1d0a6238ec05f8dfc806b022c7938065081a3c8c31b865f050e00d46f082471d6e081c10281ef0e66369c76c8e93274a19e479689491e1a38ea01ac08b1e4e0894032840d1e4618dc2248287075a169c1cd859d011a00d4260883104b6233480388411d2607d46d380e30e4237f2303c637050e169c2ce865511ba3adc321828f1e4e37842608831119a24bc4c982250c1a3ca48038e9303ea07cc30349938caa071c4fd803f1db208246d348dd840e0814303cda7256a3b62206c08b081a0c3c7f38e1c881b022c14387370c96237447a8f290c863adc0258de10c0e37f43f287df0dc21f8c0d689930ce601bc9a0862f002607241bb8eb707360e8c206499381161cdc46e86431d6e16542d18e9303d63b646f7852c91bb1124a73808b0c96112414387e5075a1f8c1cd83a3035a19b43178013108623743a38eb704b6264c206ced90836103434a8a7c932716542d18def050214b246ec7e50cda169c2ce87e11325022e032873708920a1c3f285a70fc616743f081ad1f8a022c325866d0c5e004c42188f511ba264e38b890781a2139a46ec3ad07361d1c12d88dd09723a6246ec7471d86237405e8e9f03da036c6d948f58fca1f7c3a186e08117019404584b9097623d479c804b1bc923d647a8fc500ca022c25d8f0491eb3f14032808b097212ec47a87190e6e0a1c3218f391bd20a3c06f86551c06241c80e48f58e6e11242d3859d1c6a3ce46f4893b1e09022e7e280650e6e112414387df011638d44c98f3911ea05ec75f80bd0e723a6c6b38d4103d6129476f92b51a9123d671a8f390c760a1c47a8e9b11ba037c77f8de49327022c39b8449050e264c6c38d41094a038c46e4d879f8a022c4c988f50e6e38d422485a70b3a1cc474f81f51b66038c27349938e6e022c71a8fc500ca1124143817b017a37cc10788c9119a4b5c476895509f61cc474f408b9f8a1cdc0458d870096190c6f289931be63702782c4490b4e16742738df3817a373c6f98e81040e036c6c94df383ea07bc06d8d969b9f374c0f78dce9b0f022c7e284490b4e16743aa90071e0a264c6c380df1b9e07d40718d829b0f37cc6e081f501d2361a4c9c4490b4e16744c94f058892169c2ce8de51277037c273408b8e323f140328449050e169c2ce893b200e022c79c8e9b0c763bfe9af883081170194143808a9277019438c893b1f8a1cdc14386510c86022c75f8eff1bfe02f474d4eff8b2a168c0f681eb1b5e3b7c95a880b0a59022e32f808a9277017c49d4df59bfe37d40f78df29da3169c2ce90069d331a545534e358fca1f7ca5a492985ba3a62032c73708921f943ef80651dee192c4948fcf1df524a60328ef71de211243f285a70b3a1f8449487190e3e1ce477f8eaf051319b438b828909cd24a67e288dd0d52019477b864b1de21cdc3f283ad0fc60e6c0d6866d0c5e004c0e389291bb2096c25f8747158d24a60328ef70c9602f4745828f1d5e07b406d8d9e91bb11240bdc5a72a3501967788737050e197c0328dfb203a2374494817b1d5e190c7348efa8c871f943ef865104921ba20bdc287040a081c39f8ed11b3e4ad4321868880cb197c778828721c63abc102820703de1cfc7688d9f1d16019495a88ad0c863c14344892325ae113403085311c6a0d0c0bd50e38892038c6cf81f51d1602f4a73501d80be4d12803c0bd09cd3fc633694e69fcf1f1c3e48f1f029e3b627ecd2e329cd20c601a88309f9f1b843a194e69f8b1124a734f798d2a37da79fd2650bed3cce3978688920f190c32f932e8d5718dc3ac8689124a49ac9768907269a10bc3b386ab1b653c3699780609de724940e94dab9d3607c476f4d498fd23cfa47ac7e50fc20a149c7480b8092202a35fcee3041236ca305c6951a3d0a1e23182870d7e0c3430588f508e211ac77848f59b4e11946cf460b850e118c35f830d0c16368c776847d1e111cde2d385950e6d1afe2d385950d7e1cde267804b09991afe35f88f51bde0c3c38e85190cde1f4a35fc8f5050e182c2ca85a30d7e135c93487368d7f0e6c2ca83a90b461e0c35f852891eb3524143860b11ea36ba6a4c60b050e4b746d384771e110a1e14380650b3a182c2d384e68d7b24fc186460b88c61af498f860a99bf0eb41cd81c30392194412d48e7a6464e1c07e46bd91ce309c23186bd1dee0c3449f8cbb984e06b432b8943924e3a6c0f68ebe927f169c2ca87570376134a35ec8e7091207d477881ad0cae249c749460d8d361c6c35e460b91ce309c6d78d9f09ae182c31a87831b75182e4738d9f0e3a19dc6db81ad0cae249c6c98463061a12dc26b82dd05da08946138daf127e182c3068da7090a) (ReplayFast.packedGroup 6 0x1c61380450e6e06b40458f390ca2190c4a1410b83da3a6a045c045005e01e40038c270006022c255863725a649ac4928007008a000c39b828700c208240fa86431dc63a7c3e280772096014c7a0865d0e4a1a22045c007184e011439b85a700c2190c79c81f51d3e212433f807720960a0c6a2406180c2001c6138045035a3afc76181f50ca2249c7404061800e309c21380450e6e1f8c0d6820703da3ce474d8e35021619fc8794007808a1cdc00380611e22022c78986430353081c759408b800e3bb40308f110006011414385a70b3a258493581f5124a3a3c80381d31e2d018602280071dda00bc0018737050e06b4325808b1e2618ec25c8433119a24bc030822503523c5c39a828883531c7c9b64061800e3bb4001808b1e2612e4022802f050e18ec21988c90c9610743f287e3035a39b442180130c5e19cc0d48e8f1e3207c41838ed4808b000c39b8007050e06b4022864b184e3bb4030808b1e2612e4a7382898fca1f8c336862f1d322b1a045c007184e3bb432580030e6e0a1c3f287e30fc206b40258e3511ea377478b84bb1d3218bc337868d16523c6a030c007008a309c0308eb300061cdc38c87391c6a3c4a030c045000e309c6d18e5d044a3bb432580030e6e0a1c3f285a70b3a1f840d68643051e3c4c6ee863b097220c4466892f00c21c6438f82891e2d01863f287e326da3c5c3368747158e18ba022c007008a368c07680071e223acc0308ed129cd01860f78e8e808b1cdc0d6804500c2022c6d986510c86249c64e40df83de364a045c08b01bd04462288eae81bf16542d193b3061e1492045c06b007e022a030c045084e000c39b82870fca0eb43f183a30b2a168c0d68f391dee36bc02586510c863794493862f1d7e12ec74d86771e7a0a4c1358c75092a07ac76f80bf0a490116143804500c2037c77b80e11bfe03b40738ebf261a379206fc03f01be0442123d04b041f0a0ca8a4111835a0444493865500c9044621387e50fc616542d181ad01da044433b862f0caa149403585950b4612549c3852c82233a8c0f78ec681bf01ac045c495010901860228003050e36bc6db8d9f0e6212e403085211cd101866d786610cba364c6df8077209622b46cd404580060a1c0308daf1b3e196c0228d970116360c182820e81171bb406f9514808b000c0308d9f097210746d7865b0e3e1bb43548737050e0eb41d1829d008a1d3c64186050526366c03888ad017e36fc3558dba80c3000c38f86ed0d521cdc14380610c66091c14e874f085e12e4088860501b6103432a808b1bd5181614e86ed075a0e8c14b8849190609bc6fa442f853a1c7c37683ad074610bc06d8297109211460f78e8a885f0a7435483ad0736096c6ec84bf045e30d2123c0610cb618cc001871f0d361cdc14382470caa11442178f0103a624944918877126a18146fd80df1bb212fc3f486b88c0b1bcc130827510923a2a217c42f00c1022e0458638885f000c25c865b0c660a1c2178305a4d60c12228c71f0dda1aa42ca85a31d5e1d3c25c8d41092a1492123c061007e000c38f86ed0d52109c39b82870fca1f8c0d6862f038e10341238eaf0e9e12e422c8d40881b00fc0e382250c66000c143840d1bb212fc0e993a90c19103601f81c7044a196c3198003050e12e43068877060b24947344061807e000c38f869b0d520a1c77b863b09720c1475f840d038e0a3c11280611bc9103635480030e3e3bdc25c83051d7e01ac01f8427075a0ea42d181ad0caa019424a88e7004e03a487e43058dda1cdc14385950b460a743a78d41092a0c1432a8524860b0a1c39b8d41053a1bb41d181ad124e367474d925904d6320a0d4c6590cda19bc3398f171e363a3c34d8759035220a205fc30f017d022e9358ef2808b098413588491b25000e00381ad0e6e3c246138f2300063c9c3288643124e00de75b81ef1d25000e0228ef1000e3c246138f230c6e0a1c0018ed9006e3ca40e9892524d620c46f08247040a3ada01bc0031db2001c7848c27060a3c8a001c0071e12309c791808b1e563bc431b8287006e3a4c98d807712820c741a28e3b1e5a1d6432e80031e52412c75b87330d12248c9b087970a6214dc9588f1f092a081c6d340038cba1d6431b841d0d36074c492926b26b6000c9a64037800e3c246138f2301163cac02282251de218dc14380370c261034794869b0e36074c49288770d7510366138f230c6e0a1c206892524d620c46f0824703de3ada206c6610fca1f8434487190e661c5c15b8eb6806f309c7918661035218dc20e8427050e1f942d387e3075e16742ca81ad0eba202c3178f2d1c3a19dc3ac803724723ca2045c0071e12309c79181ad0caa0c3c493808b017f1f2c9d9408b9d2607cc76c4045800e3c246138f230e6e0a1c0228de102163c9c04589931e55022e77884c1017e3b643f4808a860b081410481f31d6e369c9d58e9281171f7c6a1808b041212546d3410b8fca1f7ca4340bf9de218dc418926b124a022c3e28f2d0cba3cca045c76500cb16542d18524808b001c7848c271e463bc4143804b008a4c1c79381c705ba19547958065060a3874397803480cb001c7848c2702163c8a01ac637006e379c935860521f1001e14384490e6e0194045840d1e46197c31b86071e5600d47938007017e3784983810b060a3874498926b124a)))) (q (q (ReplayFast.packedGroup 6 0x15fc55645bd884e10942d3c03709462ab22d1c3c9093516762e493548a431df41ea83148a2f0b4c20093cc8907478c23b848323ad13ee212842b0f12171429644d38fbe05842e6924a89370b4c1ba831489330fd41a94495932e2a9c04989f2885f2a9c27a8ab082d710049224057885e015c34a816a891b10a4212927688a316fc9bb40578bbe00dc3138621084e10a421284e700ae034438b848d034603842518451156112362df936688a32adc40e8a7c88670ad4930442f884e1094250816b806e05ac0d18a7c82d7177c0b585c10bf505ae01b84270852177c2738997077202cc2ef8037084e1094215819b01ba271c94983e5154e16dc0b58857247654640c09479155505ae0b880ff02d510362068ac70d6e2812206c6af0d6227da1d4c1fb03c6467a1a2c81115350c1e1fb92da82d71094215816a860b16fc17dc5dd0bf50a3e40f8afc806f00dc23182898036004c042428782222a5440c8b028223208408842838236047c4e74281a94611d4245848123f5091e2f285aa841f119c2398fcc83a7189c31086190c5606ec712929d15e106ee0dd881510222bf20ddcb0310362c22088c815154100de01b8427084a04447e58fd508ca3f6a088c427084a0444238847d23f10446213842523fe11ac90740578bbe015a01bc037084e109408841a989064da2088c10b1f8e11b47e4410b88f2119c7e94037890200da06fc2b910f102fe1e485bc8117109c21485eb019e139a031c70309c901363f085e1249501167cc951e806f109c212848708ea47da015c69d0d420a5a003c30d01520bb2001c007009a3b6401b8f1f00061c742ce83a30752168c0158f23184e19bc339855706aa05240a78e3b02a238740808da68057001c0268ed9006e3c7c015830f029e3872015c007009a3b6401b8f1f00061c7426b82dd050e3cac31a802b1e52018c0e98205008a3c9a031c00700061c7426b82dd1e5618d40268ed9124a4bb43b587591e5a19f40f98e92809b00dc026402b8cee19e433a8f0900c600ac79640618f4e155a01bc00700c200dc79540618a2e000a01bc0370006135c1cd83a90eca146418a40458eae3ada01bc0070006135c1838f2b008a1c7401b867d1e5a18d43ac87e5084a1f8c32b92e31e52196416e82870e461a240d58924808b000c38e80370ce6011201bc007006e1f347914037800e00dc3e680450006001c74986bd093607d46d34045800e3c8a015c75926764bbc3b54007800e00ac0018491263d001e0038003008a022c03080bf184e32ec3ab8f38817f000c38e8f131e221d5c3398eb303da3a3a030c08b0006011400380611e261d5c0d4406180c2000c05f86bd091a013205fc1ad0006195c4938683017e022e0018045000e195c0d68db31b461d5c06f4061808a000c32b81ad00c2022c6d180df984e044206dc1690349022e03080450006022c65d8eb304063b52045c0610d06366a030c045000e000c32b81ad0eae3c4c7718c27124e20d479c4045800e000c38e80450eae36cc0308ee30d7e07c479c86731d3d018600186bd0afe0132022c4490fca000c21287e30cae3f64001871d011601146cb890b0e5a36bc3368db6808b022c022873f0e5a0184001810b0e39011604580030e3a135c06d80451d7d036e33687291d8d022e001871d050e022c06d81bb1d7e3a0499e89551bde236470888ed029a13ec75d84b701bd06ee001871d0116036c0dd810b8cda042a0ddc05900061c7432c828703da3a6c751820325ce3a1446c8def11da382c561814d096e3a5c06fc4990619036e2248ff11b5d02fe02284d681171a0c00184d7008a3272003c0030e3a195c2d3859d035a001c04580bf01b636bc6cb811109ca19e406f41119b2e36bc49380de81b7000c17686a9075a0e6c045825b0222169c2ce80db09cd044600182ed092202a418640bf800602fc38e408b80061c7405f808b0006135c0dd893f0d7a001c088804d0f061f62088c6a90fbe126c28b8d831b5e12fc398942b1acd022e0018065858a0bb2030cec703da3a8a003c00700f21aa4001871d00ca022c65d8ff109520182045c0070006013435e80650e3a195c0d6808b017f309c7f8408b80f212a44938daa80cb001c03c86a900061c74341806108b212a2030c0030cae169c2ca85a3061a1af42698d9b0502202c496404d8006195c02685950b4623f2003c0790006001c24c848d1d55011603c83ad075e0e8c6cd820705f5001e00185a70d520c3417685950152134a001c00700ca212403b8247035a001c03289270c620184613804500060a1c0458ef71d7e00bc25c84330e724c02045c1ad000e0194493863126360184613804500f2000c1438731011625849358925040e366c1a28ecd0cba1a22045c045040e3aba032c061000e309c0228003050e019477b802f0c7612e421988cd11da4a9a032c04500ca07d4745406580060184022828712c249ac49281f504123a1405f8e690cba3a9c3e2806480c3001c613804501163ce403081f51d3d0186045800702223d0403b904b00c104460458007075a0e8c37681111d3e21249cb808b000e044474f88490dda083a088c08b000e309c79c81f50089022e0458007184e000c39b81ad009619443218927022212ec6e78de4822306b40038651124e1cdc3218c2702223bda045c73701163bec32180608117) (q (ReplayFast.packedGroup 6 0xa3a38fc71f15291c6e2c280630e621c6c38fc81b0e3d1cc62c2872d8bde1c92141c28314c604744de47259e3a0692390d2cd0e420f9452d46ab879219922c2c0630b0a276440d94db13bd161693c8eb90b0a0fac35545858baa17a4268878d07f60a6403187e1084e10a43908867114a20dc27387250e5a159c08e85410b0a1cc4524881b29b6293a398d53720ea262c0b08e948e5b298c83a8a3c8e4b0f241bd80e508351c86966866914c51c7e4108a9a8e3b20844e1471b95fa207c54a46f3884e1094379931908d211de23b8fc88de7109c21291f70352484235fc40b034919660128013084a10ac2e2877b0cb11a362b3868d2a311af620382988d7715fc25046b98b6216bc54d848d15051aae1f78a168d3717dc931920a8d1b218c2fb468988020de43d28661a8f6526a31dc3ef2a6d18161b581b70b470b34a53453b8206055a031c427085217a403144fb8b6616bc4cd444b8da644e210ac4fb0b46268c10a8a8f08960dbc9ac8a42889718142d189a3042a2a3c29d8013004a008400d844b09f612349f7863b28ea280232cd3590cab044c296463b87b21b543fa462b87b240d2302c77b09f514ee29d844a8b474bc427d448d8b92123227dc44b09f62a3c29d8af10776168c31386210c3218ac1b9860513464df442c9411117a103c15582a51c86288c303d1331dad181627d8af102c2171ca0885bd8fc24d3a241c48323ba3f0229dc3e307ce0f945118af70e4e2752290c429084a172c05384ce89f708540cf89a28897112c4d192f10896268c5758af1103a16f2253c0a71b79112e5758215151e20745788169094e112c9ac863a894f2bac10a8a8f102e2bdc40e8af102d2129c31d877d07aa13ec7908a6889f708545478aeb103a2bc41b483e1102e2bdc1dc85a326aa16b40b88859117a103c15492791445129e5758215151e205c57b881d15e205a410a8a8f0b46009400d84a7034a101c89a834d053229a4833811f15a9129e1b4836f14d2290c1698520889718ac30c86210c4e389410a8a8f0772168c1af844b06ee29a415883e1081e22f442c937d09f62bc2225c62b0c3218843138e25042a2a3c2138013084a0724158844b094e1f3434b80ed0945129e31586190c42189c71280130392085454782b10896168c21384250a76425c84d84a70afe2ab4232909c894f109c2128037094e2ab229dc62b0c3218843138e250026072410a8a8f0562112c21384250d0e2ab42bf84a781da129a225c5a30c42109c00d906d2106112c843868703d20804556907b1ec24e949a08949211a419429d8ad50af24e12225c4250f921f342954215842a1812139c2a720a908563038169004a004c08982730c0e290c1bc8a69059a112c139835f0caa288c3038a43077e168c310801b00260854179837903ba29a40e7907b03f207ec7af907f0c871a54042421584e61954511860714861864009889f10720de40e48a690c860fa410a94ac8c87190c1e5844b0c0e290c1df85a304ae095436a808d15e216e40ba46438896195430381690c32004c0e58a011446290c2d18025036e0a7c089906c88971064139c605058e09cc57883cf0c0e290c1df85a30896181436a922d0b5a19840b846058c0e0022225c6071402002432a8a23042e09cc57883cf0c0e290c1df815d2a664efc20d8ac115ee0f7c1fa8aa50fba112c53442738caa288c30381690b461964139868926fa215c91d8605072606644ea83ef0c86176c7468af68d1318640098a010fce168c3138621004a18ac71286e305461ac4089908884e719642dc860714860efc2d183cb04e602340ba866190ae48ec3024273879619643ed86551446181c52183bf02ba168c9df949b08362bdca398a69073e0fe4166937d04aa275442b885b036a176c91d896905fa226c0c3953904e60bcc19288008cb30b043f386270c3210945008659011a024c56082c70dc6048a32cc6551446085c14e85b90c0e290c1df85a302ea195e42e8887036e08ca32acedb07ee181c52182bb033227542ed83f30c860d7c1bc951114d1190e3038a430b46106c1ca83cf15e216e4a9c9537022a046c56a937f14d118ee0128013022518e61fd82988c6f046c83346078c0e4d6457846078792168c3f3937d10ae48ec1bd860703a60fec14c841b15aa066415d89d5111a288a303c2c70c0b4efca4d81992819169e076841a8b47006c00986071346168c31b80848b47181430389a30206290c2d38427084a18dc3c1837b155a168c24146058c0e268c0818a4301fe13ec57885a7084e006c0098425151e0dcca0886050c6e2ab404284830f8a18d631f81a48c0f171c07f819f151e189c31086190c56109421586070a5a18d457887bd282220747318e248c6b03fc21584250ef614b22d3c5a70036004c0428635134618de2bf86048c6b004c00d85a7010a03fc2bf86068c67106c1ce86318f060c52306c5cb014e05f22dec19f151d169e21384250b7a169a303c425085653f2302c0ff084a040c2958783148517061ba895a8b7b16f43e385a30b8218122d1c0ff0b4518163e68427084a3ee42bf8aad25f23ef22dec5bd084e10943028fcd0afe2ab4232931889370f243c1849a8c0b109c212807f094a2ab22dec4270b7a18142e08fd68c0b03fc21387c70f9a17047dd85a386e60dc41b58a8f1486168c53445c180fe) (ReplayFast.packedGroup 6 0x6dc11b40998026027405140958026027c04c408b802619441844063801e4c4a02bc90d0166386202ad23b2a3100de0668403006b086415b82968027004c0458057042a06940b085c70b7a0d12012c4032501004e0098057042a536c0dd402187ea025200dc3f7056a4962009c01b0c4200841e582c329360a3c9448057042a018c01a8619004a004c0cc8e0102660214212805503923cdc143807f006e15cc1418f711ee607ac7ba405580420f2c161842508360e7c01a842700aa0952212c03500420b0c700819f03320f2ca4d806306be0dec2128ab91472271c52e9511132d109601a8021058600dc3e6875286eb029412a428f80420f2ca4d80350c420fdc144c2191c0d097e07f8170812b0dd404a41f783ee445489382031f1907de0fb8fc303f246d20fbce2303ee3ec20ddc28f0375074e1f9866882d34eec0b481f703f6078c8c4416982d207949e041c78d2a1f5a078c3fb100d036606882948043008401a8427084a03c401a842700ab0374274402180ae085401a86270c421864213801b0852074c01084e524be351404585e9016601542e080d90dd20f3c0cf87f70f8e00dc4f98aa71572271c4cb87691671036602b821503a6008402a803509f501562cf842e8043074c01a86210c32015401084fb0d2d00860e980550c4e18643728c310dd2067c0108037079e00d421387c724be1fda010c013004202c403180350c322ae424a901b205e1ffc81887c32042071c0fb805080ab189c30c80550b821b9202ac0d903a600d421384252426489c901922508d2097c29080552395097e30c80250036004c01082bb04be071c49940d981b2074c01a86a90e96177c14486f28b830b1c29040d98d5200d42fc87510d5200d421385c101b117e635481d300ae085416380d92a761f1c38e8037102a2ac22efc9f3154e1acc55841d38c4e18642ef86e500ae00d421385c1042a0a3c0e945df858e1a5429045c1a4be48b2290c0350ea513ee163875089c711bc2448fc689a70144a7f95208857000c12a4035806a085402bc57d00ad10363e08754839743dc88481ed1f0105a68b881e9236501360718000806b01342698199009a05a401a85d30396206426982c70856204427189df033e26bc20685f70d362434527923b091a4b3453a440d8ad61032271c04d29b6134e0318345868a4bc432c442b89f6067c35c41cb806a20640b4804d00c618642138013084a10ac0cf8345150644e42698f0f1e3a13c43a184e30bc627bc0e58a3514fa12940db8000885700d4408816908561484a6d8aca8a430134278840d80c619642068286885717bc04581a4806b05a40268063084e10945688035085613c455c92cb0e8e1aea215c5210eaa018c00d80130d2a2ae401b87c71baa2c24042807f08551486031861900260b1c1628345038e28443018051036e295201ac04d006a018c290808b13c9148603183450bde05fc266d2f1034908166ed9518806b0134031816915a200d4278840d157100d6026806302d21d140cf89b50e861aa456885af0e32109c012801b084a08140498a110796066436a89e5161217541e3949b026629ec966811b07d62194872953921be43ac4af810308d200d43f64205809a1d140b48063002600844da820501620f2c0cc86d513ca2c242ea85012936215ca848a7a840b01343a286a900521d0c0318427084a409c8128de1203640ac2348ab9094a08140f79021202e105498b448d87921702215cfdf0fd23f82143cab710222ae20b4c429084a4f2c026848d00c605a42908286868b0d14584881f15410d1640c8344850f26d440889ae82d301340b4848d00c60a1c584881903322a6a143c0631022207c0cc8aa082d301343a286d70d52123403186ed02d20a1a206c57f1ef10a1e2138429084a4c1406e85c3099d05a621484250b1e133c0b4808d0b9e163c0128013084a10ac1438811103e4d4c28089e515421d9442b923b259a29eca4d83c90ca90a1e2d98b091416277c1f9881907862a6c0b98857247625a482e8185100229d408a878d07ea04461bc866080f7039403d40d9881a2bf450586b3159501360268215051e0362026c0d902221784214842709ce006c06e85f9009a039400240d9850e1884313871701b218642138429084a034449e84e7099e13342ef80a701521b8ca6d81a4850f18843138717084e10a414385df120d0a1e14381d28b3f13dc2788ac6850f189c310871f0bbe0854271859f0b1e1c5c14387df0c4e188430c801b07ee0f3c91686e504320ad41d8841b05220cdc9a0471f8c42189c38b8429084e241a08bc3c3022d1c6e00183ad07360ad412b40d9884e10a42f580d909cd044602b8215006e189c310842702221ff440a88190e2e074c5588a9501a20f3c6fb83f705761c6a088c1110e3b015c10a8037051e2ae2088c057042a0a3c21284270942128c02b82150c4e188438b81d31606044406880ed07ee0f3c38dc41b127a377a183c2b5060d16160a59068851f0a3c2038299051e44d414784070bda009400d8139019e064a147c063004a006c2c2871b1d7204cc39885e90e3a175438f8a9514de292456c8567086e040c4d484d3051d1c7e2f4871d0baa018c390886510b21c7c4108a348e3f482c410871f09a6264238ec0630e3a2762399c5b30d351cc6213842b0bca1e8c2b0428f9042))) (q (ReplayFast.packedGroup 6 0x16ec2be881326ce26c20cec1a10346066c011801102260b54177846b152e26fc9be8857247615f417d819d150a1ed433483f3153911ae0cd846b13b616ec2be881326ce2782235c3e5077e066c00c802308d615f417d8adb026a546408e953710ca41a42db88590ad22b240b68ab3011a149a17dc5bb05f511ae1f288130b7254dc228886315bd11462ee8577229d0bbe16a8a331372292c2dd857d26fa215c91d951905f628ea174c81314a10b562be845084e309c416a909908fa424a16ac46b08e24252138cf671eca11947b4422b8c52186c0418dd507b21b920cec2d514ad06461af8a2f02960f3c174418f8ef64f420a5c14b1262063c0c88a33033a494c3f087df045629420cec19d031e24c40c88a33080e2944041822b9026292a0cec931031e06441b580230022044c0d88019035a04cc4dc811b20ce42940d2857d21ae05347ba80ed01ce431412a8ff9045624b20c8c931031e0dac011814b035e06c400c81b303220ec41fc83f7026626e41948a12832306443ef8a4b0fc2067452841918032008c09989b9023638c20c7c36b0046004449881130296063c0c8898d04e2494c3f087df136226ac40881a3133d09c616681af0032008c0d683df07f20fdc1fd813312fe26144d8815f023641743ee90672172429443282ef082620bc13190c48323063c1b58023029606bc0d88019036606441d882711362101c202813312fe2614194c11b0643073c85c42719026020c4d541918fc21f7c4d888131355063e0d8814b0366008c008893102260dac0818e17076206bc83e83bf02ba0b3400c81910a8e063c09990670236047c19489e10642272a0c7c3df035e41f470a8403080e063c515903704e209a42d3c82f11a1151e2a383f9080e2a722a3c019004604cc833811b13c20fec4df41918206008c008893102260dac0d8814b0366385c1d883df035e41f40d6906f1c2a0efc0ae82cd0c4618b43fe81910106151c9be881110ae216c91d82fd1136417417b87650b4e27442be923f0f721f4a2d3c1af20fa0fe4201818f143209c481b45478032008c54b83f9026618dc4ed419187be0efc08182cd036206b440988190322215c44b88bb16d205b4a6c840f0b5a02343b2829d04561fdc12a8a068323204c20583df077e040c0ae82cd24760bf482e819110b6216444d88bd29b2103c3b282630a8e1fdc2df81a50806287a2a3c9db0806289a0c8cb690b6e020c4ed8aed159215f40c892e086471794a5843218f4642420cec19d102228fa174c36506d228ca0a5c1af00220064011816302c224c408989270266169c17489b9023638bc7158e050646052c0a78e471b1638f42a387c10afe38dc71c8e4108de28da174c0230032058c4938133035e06b41748e831cae38bc709832905e23ba477387bd196d0ba60d781ad12660ba471383211c9524ce70483211c09169e011801902c6249c099801102c224c408983a1130e28bc0818e131c0a0dbc0a28a570b4e3622493c3a102c606bc00c80230366249a498c1b3035a1e0c189492f82c21f7c1ed9252925b27a4081898292531784938492786a62496a70835492470b34a57490b8f421e6c3108dd4920f0d84a0448fd8d8223f4947858f0b3649b41cb86a691fb0e4c1cf926d0b261a9a47ac68125591ece3d9889486130ed4158828186da103a107c29706120a42085c2812992042c1078fc691cf178c22b93048af74fc49be45278b7610e493a857b0b42149a34dc5d50b6615ac34d48dd99ce207c68488638afa218a145c221051523661f383e310f23442466c1a11a12067c673881f25e2343a388c7a10e221fea464c1db2201148629088088f5b1ecc3d684fa918f115ca8948ad8f461dbc42588948117086414892510116095231ec5290c7a149244fc505262122562f2880490f349e46304877a7e60612431c5e1229d212e387870909f521061a18dd684a3090c12883b0906b17a496448318fee163c2cb880924a60cca414d1212621202e1ea877d28691fe61ec916d265a49b436484fa8a4319d4936869d0a411ed63d288948f0f19b451847778d3a19dc27d40ad887a02b426743018baa0c042fb450f8bd212cc38484ea8027004c287476b8026523a3aec0131c3d041600981048697004c1a5475780263d6239fc01328091ce600994a48e6f004ca6647318026533a390c01329651c7e00994068e3b004c6dc46fb8026412237cc0130df1125e009849681af004c06b40c38026030a379c01310951ae60098e6a8663004c198469780263642340c0130f690cce00983328cc3004c463430980260c2232cc01321e5195600986fa8c5f004c6c241278026049a313c013267d188600987868c33004c9a345f980261dda2efc01324f9170600990ae8b7b004c975459f80261fe2290c013256d13ee009862e804f004c01344d58bca135224ac46f246a4072234c13d088d10be1bb929e81ef03dc1ab81d8885303d4955428780060a1c7298dd304623b0a213c6ff0d0107ee00181fb03de393a212d4c711790d16034861303b90c460fd81e31d350a3e0018d8f045a36ca143c003051e0a1c73a428f845a08ac6f44287845e3722141c1e303f2364a136c0031d02394c0f38d96846f004c1fe821905a614bc7588167073250e4013939528c508561e38093228107261d28397062106ee13680508147) (q (ReplayFast.packedGroup 6 0x13662cd84d893ef170c6e3425180060942056c5cb015908562db821493eb058c89841a988f606a229ac39d0a69266e162899a93270f544c946df87b21b7a4f9c74324b5063e2e2818e93df0f2c9c84429808610a228bc3770a2d1b662e486d88d730e7c35c49e9919a2d524f2c0031ce927860018e5893bf000c729489387e2224a4edc3bd29790b7e1e182de93b30fb4882408f87d2023a4eac7df1e0d0ace1bf82b285c30ef417049d187c249320bbc3d302ed1bee2f186fa8ebb1be43ae49cf86ca51124e5c3b529f51ce62008738938f101c9c9469786ee1a5a4e1c35f288d26f61ec93a28d730eb435c4167827a42840b3816508be0264013844525a926e62f287ad101126d62f289af879e0fec29048c785b21d8a2b8c5050ae2231a290c52125891c562f1942c851709f438a828b0d0126ae424835893531e3455449a3835e53da4c1c3d91305266e0548f14932f06c40d987e107f60ec2116c3cb0459249620283b086eb0f5c1ba42e985d224924c9c1b3035a45824c8c1af035a262e0e581e303f23e5a499c9330009261e1f294b91b49241e3c68906930b0d8416694d893071b54a6b46df836206b436f497f87b209722d0c361122513662d084d90aad0a3e1478a9d102a2a424bec1af035a3d449d680509053115c414496187ce0f8c515495b89e6067236fc6df04b925561dc85b702e1254e081857a9287040c1b88fee926b040c1b8857a91a306bc0d987ab06a90bbe228886306e6067431181af0032008c31681b305de1ee41bb893107260d4c0cd813485df067401180190bfa04e417781af035a23441e8893514e22b6c5828791023e42d486181e303ce434c0768f7a926b06740cd81b3035a11ac4098adf14ee278408f85d92a7203fc3c1831891a30bbc1dc88d1033611ac4a18813141a24d44f04943940e276c49ac2ab0409234656d881315bd17f60d7837711a20d62177c9ab05de17f2496c0cf1055227e1e8825c8ccb1e8c44f45fd903e267a2eec5d525990f36150840e85cb0f340088023035a066c99889fd147e267c0898a1f020605741f182a1042e41b4707908b081e0b9496c456f8b92524a2a5c2a1122510562ee856f0bf50f361da83b713d10ca63e2863e8623204454b428f9042206457f4287903e20645824283880a06bc0d8854a8063206c5484005800a00c41c9822d86f624c20fdca7710222992099c80f1c4900c600283f707ea0fec1fc83df29b604cc5038b051496276c5388031144d04ce099800507ee0fd41fd83df0fb607ec0af85d5045a29445068a7714560f0410b82cd105e2194966422d902204ca0fdc133000a0fec1fc881113c104ce0ce800507ee0fd41fd83f907be27f457989d114ca287c51f8031859a057c3ee94c710ca4172002c1fb000a1f7c3f0819d0062281c506881113f900c600281af035a00c4354828701ce09b4141828f03da393a018c00503f6067411680310f8604cc3ef87e1035a0ca45828aed149620543ff81b706222be2194c00503f60674116837900621f0c09987e10652294453b8af30b6218140cf89b0865318a4311861b0c5a06b4408880f0ffe28fc71281b7062339d43a18e78845b00141cd841a83f700141cd8664826706bc0d68ecd1cfa078c7534031835e06b40168ebf1ca607a4740402d835e06b40fd83111cdd007e1948a0714061abc4fa4005802206c400c81b3003e00b41e7892f076200a400286a912a602c2016c031005a06c400c81b3082a04ca018c02d045a00c41e68a03140e0f240ce881b13f90f361e684998d2a08ba1e6c1af035a05a2018c02d006206bc0d681690d52039c117849d0d2a048c194c32915f21acc56443298d6e1ac4562422f80220064042422d836200640d9813397f60ec2016c031005a10541e48133126a27a2099c3c9035e06c400c8023045e08b406e8199126a0a4424c8a2f1372284c099829386d60ca2117c1af035a08c41178942845b06bc0d68293045a072c0f58ffa852706bc0d690131e9e079c7fe402d835e06c40d981ad005a0ec2018c0290062494a0f7d0ff03de456202ec1af035a41b483581ef20f100c61e683c9035e004400c81ad082a05a4149895501c2039c0428463093a0dc40118011022606bc01881b7125a42040f1907c806306bc0d68051208a442483790f71ffe4474134805d006217f24aac3c9082a24d414949439efe072c0f890f4926b10541e683c9035e06b449a8371127f072c49dcfa503ce45c249ac1af035a24d40e581eb04063df249ac0230022044c0d781b703c607e44968f5e852706b40d781690c52186c52589e90332068c51f8293126a54fc37187431022134c52885f5100e1f04a4a4935835a06bc0b48011003202144dc86290c36006401184990d2a28bc09986e306d6046c86d4293835a06bc0b481b1053e0ab45098a4505220a4c07087432a7d24ce0d881b30796535ca4283b0924f1b7c1ec94d691a306bc00c8023036604d49f6813885d30ba44688b04924b2a5c548880f153912660d78019004606cc1fa89250931234640b8af88f7b1e4497946378afa16ec9bb4499835e06cc24c45478f22248a293c57d14c111ae1f283e713c10bee08f892285d3204c40e8afe833b06740d081a305aa0bec0818a33149616ec2be936705d10bee16a82fa833b06840d182d5033a0bee4c689ab05df) (ReplayFast.packedGroup 6 0x260c002846b00320044042869503f6052c00f81ad103217d45288a0d01c206dc0008579222107ee4ad801f13064bc4518419da6b200b20a5c01f035e06b48e4805103d245da09ac01f005a260c002895b026a067454581b302960a7c50c93310e4a0df41fe84168367007c002802d0366202c0e5837114650676016801f1306256c09a8005035e06b41559055033a0d7c3e4814b128e4d6417281a4833b007c1b981ca829706b40d7801f20aa1f340a585f509a5052e00f81af035a4e0209ac01f000a06bc0d689eb13fa04cc82a83730d2a072c4f887cd00fe15ac7d64133803e00144f589fd054a20644f38283141900b600f8135000a0f2ca6b86a90052265c136949b03f604cc11781b1035a0dd40a5822d005a0672116c01f036200140d683750022008c11681130796535c29386950f921f3442f852a84db068c09a422f803e04d400283cb045e1564117801f026a149c07381cb000a0f2c20d83f529ae1aa4014899706d607ee0fd8a70845f007c09a8527035e06b4a76801f026a00141e594d70d5200a44cb822f062204ca117c01f026a06bc24c826d033b10444994135833a04d400f81af035a05a42fe828705d21a5411781cb0b2e23441c985588bfb04d495d85fc826b04d400f81af002200640d6819d02d2165c0e580850d2a17f631b86de8b2f0dcc1b58a56833b18dc00f82870dbe398c3e19070826b165c00c8023009e04d40ce801f035e06b41bb85fd02d24d943dd95008b2f066c14385a90dbd06760ce82868b2b050c0a68f72851f08ac147446b803e1654235933112c1165600f8a9d07e60fc44df93311431013e200804e8a4f007c0d881ad271a0012265d2d1099646940f38fe8899708040f48fa0882f24bc0d2434d88160ba6147895b05d108ae00c8023069a0692027c7b70f4a44d44d14031876a261a00fc6290c36007c02780310dc21b8c16085270dbd00c602787df006208ac20b895b051d105e209841724a50a3e31486230c3618b414786e5151508aea42801e806317a4072822b260a1f7c0188623003210e4230824d827a0e8414c422b8456013e027824d09933a34177c3930105093600f804f0da618dc9ac82c7058a0afc14e92f101060ecc2cb8656809f007c3a282c7058a00c4314861b0dd21324265804f050e0394551404f895a00643f085e91d1a398c29a84e50742137c9678874803f007c07585fe803f18dc018861b0022111c02785c5003e0b1c126404f8c6e0bbc027801f803e1b7a027d22d009d0bbe00880310c36111c31b829d057e0b14163824d2272227c93687f126b20ecc32b424d850e1c0c9eb4031849a00c416282c70b2a24ec4be85ef035e06b407680eb03420bbc4c88a9713d61f5435b900b2032079c7a9497d8b2a00c4163824d0c460064143870325761d2c34a8461271124ee1269208913f1c0c7468e630e960e4c3dd87f48fe344e430185968b2b093489c8031058e0b1415f829d241216541c983b307aa3a3432b895b0b2d195e53f898d13d61f5450c8a33154a085c32b459792c2165c40c8acd1362283452885bf86da51d22cbca3f06da28c22cac24d2412039407580ed227200c416382c5053a06bc0d687f524da16fc41585950e061d1c1ef85970fe220644e18a308fe306bc0d68acd136228344e194748b2f06bc0d68a8b0faa25f488085f50f9650ea018c24d006248240278413082e1654916404f81d6165c14e895b009d165e0d881ad12fd013e89c8603009e2a4453f89eb0faa24c4816404f8c52188c30d862d0b2e013c93c828f0dcb2bcc40b8e248b2f2af44108ac4809f165c5128ae707c60a3c75c804e8b2f18a4311861b0c5a208450f899f022e390a027ca03134a29142d08a6a806309340d881ad01d6482400f82e900621b7c93c81a105de06744c8889f1275007e20b82c10346007c099804f132d04ce2cb86290c46186c3168af302662bb236fc6290c46186c31687f0849b1b94162861b0c520b0412686df04561b8236fc6290c46186c31692930dbe1fc60188a8b1ce62bb2372c0eb01da0394314861b14561ba497886291862186c37287451056145416387f10dd128c64cf89fd12262af23f8d355035a06bc8808dcd0fbe0044011811306fa256c0d283ff24a61fc42964a2f81263a845524a2b8c52186c93f85c910561d143714a27814e415a4c8ca7f05de2af249dca91131a27ac08b8a1892632a4454584f514fd1f564f5898d012629fa1a6c34d063d00c63ea881f00611f5654b882115f10a1e14394128b2f165c582881515f1165e40d881115fd16562ca859724a51566498819c8a6b1c0c77a43ab87a24aba188c37b03390a1e14383111539072e0d781ad0396264449d42978a0a15cc99492230ab1088615f822080930bb4024852a84431c1c37985e3145603442828573052a088498d8a272099088614a85730f560ff49948297129214d41cb83ab075a0882379c5050ae6178c22e806084430884a2c86f30eae1a443ea4a2b8e0e06bc06c4a27a6365412511d063248220121a7c7530d3a1d521a4c34f06920ec250bc5c50ef6375436686c10fee1f3c1ca868b1cca13ea283c507064d1dfe01c877e9427003c0058138866f0d0c19b80fc9423135c0914a0b8e7e2202503c4572709281621f84aa9403423c09f8fbe93f71bb475e49d1876a27424c8c29d1321)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc14592f1134115160908da525821512032d10100ca3e7a145c5f30516158c2b58567132a267428286590cae26ca32cc5f31032204432c898e8bfb206445645f38bfa0a2c2f992f1160e158c2b58567156a199456e45f38bfa0a2c97885f28db310e4aa684ce8be717cc4ee8197100517ce2f9856715b917ce1f985d30fba158c2b58ab50be6198408a811b140e29ca321c4230842278c53c815f273e4b322fec8110516158c2fe856b0ace190c4f189c50cca2732321c19710221b6414585630ad6159c2d4881b155e199456b45fd903e17543ed85b102be190c432819f153e159c9668a870f6e296221dd4d1094210ec117428b85161fe440885fd033e0a2c3fc889f100522b640a8a92913f4bc42fe47f9851617f431b819f151a4bc439b475d94823cdc4ff4499920227fc47084988e6f204c577428b8bfa0a2c31b92f10e6e1fe4427875d15a618e4546475d8eba2a1c9dc881b15ad1d7631c881b0eb9213e56e863915311fe631b87f915de2b7495d882115f51ce639c8ad2909720745744739903a1ce23fcc6370ff2207c56947f9903a18dc40f8739a5762ba239bc63715ea17f49788b07033e1b6640f8a9e8bfb0a2c4ce86371342108c21086d9135a17f44cc85af0ff2263c31c89b30e721cdc3ee85d3102a16344d3886d058e537c82e89888ff318dc4d08819104226cc95d89a68db318dc4d0881f1022206c4c789b32772269a2fec6371342172436c898f0bfa54cc4d98815134d1b6631b89a110320d2c4d9468181a2059a30cc81315e90e1e31b85b10b6a2afa145c28b023a0e1c08f811510950e1e0ca83868187030c193453f903e20645834387913e0a2c1c3811d1382207c97889dc870f047430c428b913e0a2c1c3853f0c33065ca6d89dd1022206c3fc89e28a7f14fc44f42b385660cba29fc28b070e4bc429f881f109d14fe0ca89dc89331adc26240c38a12030a1c3c28b070e263c24c8819136512661c3898f103e26b44c088210c7e12644d3438793021a041c3438d8b8a18621c3c6d9136617b420f84230ba214fc47c88ab29b644d426889ad13121e343ed871f070e0e341b5832e8db3536c40889ac8d0316c432cd4db135914862f685208517107c21185d10a7e23e4436815f0df206146d2943307121a042d785b1051626cc4c78999135a17a4290428b830a0fbca19828b0cb2536c583428b833e2a6452c8a1b15020f6c36c828a913f18dc4d08637113e06544e9489f8c6e1be43d64875a4f22882427c1951381212e4c08989101717ac06788fa9007206454c47f9a772275a3f8c8f10f1a14f23eac1cf03bd1eb60cf8a8c8eef0454a3d46538ca623e4436866907de49e450d471f8846107c38f476b8d7a27023aed2bb15251d5e25780228e7f4df42dc8cec8e7305740af8737931e06644c046818846107c340407b827a059c065807a8e631d443b781ac8e4b03fc4aa472187c60f944db471f8c86213a38ecadd0df2277237dc5db12011be62ec865325825462372c3b906de25145b446e391ee230a36fc11f13951a5e16990a88d03190c479853e8bf3239426244b5896a12842548041024d164e22b893d0b224c442c9932b0e12200c07085f91e161924254466182be108c210858d10da061232cd433030a0f9454f46578f464c4232ac423083e048429f88f910da3692329c423083e047429f43a98bd23d220f7c3a903dd169e1f387dd042e0edc2d3464d96d24a3449146438842108c45946358d2a12aa038c071129d18bea8093648a430fec1e785c90a4118b65ee811d1a9918a650993228c434ab431046278c4e354c40d8d588c4f20544078d508c47066c5ee46219b86225409b461b8c9a1a7c0114005800a285a290c0050a41186600289ae8bfb00144da45f9800a26e2145c0050515177e0028a0a82cf00140b345c1800a23d22cfc0050eed165e002884a8ab300143d64527800a1fe227dc00511591266002890a846f001411b4095800a025204cc0050131004e0028012892f00143b5446b800a234a20bc0050eb904160028104869b00144ea434b800a0d2a199c0050ead0cc6002873e8623001439c42e9800a1cda172c0050e610a3e0028720850f001438f4283800a1c72136c0050df508be00286f8845b001424b40d7800a035a061c005018508ae002833083f7001434b41cb800a1a020d9c005066506c60028660835f001432c41ad800a19520cec0050c5d049e002812683230014313414b800a188209ac0050c3104ce00285f880bb00142ef404f800a1702016c0050ca5009e002859e8047001427d401f800a009a008c4050802076a002c02d25e20014008834d005a256c205822b019e0692002c011005a001400f80e10046256c1474023a5e200b200fc04f00220014548802d003e06bc0d6895b004627ac156905505d21f243e189470c69013e002802d12b6008c0d94005805a1f7c00f81b1035a0014293893307ea104407381cb13260dd41b88190804700b4008801f035e06b4493893109a500661b99474802304d40088019010a008c016801f1306001402789eb0d2a067451981b700ba040c978898c804700b40088023033a4bc4089404f8032004409a801f035e06b4027864302d1013e1af802d003e260c4ad8133026a00140088019010a067434a837d0eaa013c369814a82670aac099414b803e) (q (ReplayFast.packedGroup 6 0x15fc31a438187c6323a13dc38104f51c7640d881f1a591be669888151a59198615a853c8cb30dac9394655999a482c5c0465390222e12321c2c30d5518ce2d98b828c57204440f8d308c0334bc40c8d768bfb20546bb42d98bfa35da045d25104aa022c16c82508bfb206c6ba45f9902a20446b945f386f618ca2c6d32d045b17a41164545a9964b32116c8090f3608b209cc073027114f61bd94028a431a544a7442389de149a210ce630e061e6c27781af082e1a443a5441f838e1a543aa88330ea619d40d7438983863fcc024432f872e526a145c2c3293506e606786f4832f0cbc0dc8389083e2c1c21087db032e0a2c2d989e30baa17cc32180ff0206126c529442183320cba20fc38905160cbc408881515f6107c430819702ba1084211828b0b661f742e988b5241629341e4837b0f0602fc51483f10a4228241e1821702e236041c84521883e21841458197241629342118421264a2194161848d14e6066482e89dc883f065c14585b302ba108c21087dd0ba616321c4d4db065f06e41978197051616cc0ae842308422a7c3ee85d3102217f44808a9910ae065c2e295350c562a0455289ec83730cbc14581970372206c1c485310c720a6426a87a3109e0e742028a1b09de0d2c540811713da4cb4293841d89f644a42cb4389851606e440d832f0a420e24a6d884e87130cbc0dc828b1036159c20e83890516107c27a853d13ba195475c8a728a7b3ae41a589c90caa297a20fc521071226a420f4521883a0e2454389c10ca61484543441d832e0a2c2d9841d0842066454c853d0b8a375424b89bd0d522a044f68601098514f614584f506962a02290c5670515107e0cb828b0b66108c20f8f3f0a790e2614581970ba217544278389139a2a1c2038521106a49e41168abb143a4cb408b89f8871318e43b541b983720e2419785a925764ee47318a8713821e342a241b987120cbc1458a930c722b5c2e885f90f1a047c0dc94db15f5151614585d10846107c2a245f9865e2aa454943899d720e2229fc3330fa21a44a2d802287130cbc52c93b914d904ee3d291470b320e2409d93090dfa1bdc0a5947f00450e2616c93a6865f0a2c40f881910420cbc1f283e1071214fc4ee913514e50e261f083e307ca0e242fc865914da44d44eb465987c20f8c1f2865913761c9c50a4659a26a1e941ad87208bf3065c14585b302ba107421184211602278c5168a7929aa2b842e885c51baa54d4480862b0d522b3c4708659141d0cbe14588211032207c19745938b261fda1c7c7df26aa180c1ea877d0b22163c36686c1106206cc1ce8763100a1bf40a5432f851619841c786f9065e2b741b4856714e644d438e438f832e0a2c2d9841d08422c1c58085c51baa4d64a9a862b0d52294c5678a0f2416024c2fc885c865f065c14585b302ba108c20f86f915ba159c2e8871d0c7e44d43c68a730a7a1c7c08f88f9071e22ac19746f98516065c211841f09924d6456b8a470ace1be490589d710ae1fc431f46618cc20a641c9808325762bea330cb07160213166ea8573000a1b3436083878f4e1e74011428b8c6e0a2c546838715ea131439b45a1811a1aa49ae44c58c6e131455f828b151a0e1c57a88172a6a2ba2262c63705162a341c38af5098a205c574418f81fe063a262c63705162a341c38af50e6e065c2db8637083a1084330885d11ca1ce44ff80930b42131239cc3d9010519860cb85b70c6e2da4552875c8cb3024c26245a18d523752145c637070e2bd43ee81970332274c2ed83f305162b4c08e85a10cc10a2e0cb8637051616e42db8aef157e1f7c03d428b832e18dc0cc89d3070e2bd41f985db0fba0a2c3308857022a046c5b48a67148200863d580208be7065c0ae842308421cfa2d0c5b929b62bba145c637070e2bd414585f2870f18dc1c38aef09922ba4a6d8a8d01060f644ff82af0b8a4d54520865915a616844e980311005168631b838715de132457494db151a020c1ec89ff055e17149aa8a41032e125c89a8abf14ce0f842d046fba9e63a3232cc6370f4617944048393070e020c57746198dee23f2061c443088a165c0619370870f186431b8387151a16a442546198c6e274c1c38a8d0c32176439c46198c6e0e1c54683e5032e16e43ed8661103a3ae45748a67257604845694387832e16e43ed815d0c6e108c210863915a606644e985d91166219431b863915a63ae41c341b9832e16e43ed815d0846107c21081b88be706644e9449988ae12b498740ad8b96058425685e311ce02b42d580c70196143400f43879b4a299a145c15f084610843ee86fa832f0a2c31b85f315de0e1c4e989a1032e2a3440e8ae90932157c30c44998c6e1c0c30c4387851618dc4d087ad0cb218dc14589a10b8e0e1c4ff839b87ae02940be438787ca0a2c31b85f315de0eec0af86591342171c3fc84991b7a05f4520839b06de0e1c45d840f10260a8443a8af4870f057c3ed8637051626840b08423084248ec4809519070e04f456948039d72299a3fcc6370bb2176c40e87f915a5126604687db0c6e0a2c4d0841d0846108405380a5157e0e1c24c46598c6e0a2c4d086590f59049e2f381270325196614586370be62bbc32c8ad3103a204c3fccae925762bd232cc637051626840878a410be62bbc4098af5103a3ae45748a670b52398c48389d28be7) (ReplayFast.packedGroup 6 0x179c27884f51a36033c22b86a31dca139c33a857909b10d3635e834d09320a641c985931a4a13c42ab8d1a8b270a641c984f709ea34542abc4fb0af2164a24cc4990aae206440f88210f66326c95d8c968aaf12642ab8c711022206c63992bb18dd155e1778902893312642ab8819103e25f4332890b1ad62fe44ce85630ad626646ac499d903e20642f185af07c60c0408a811b1a261eaca4b466592fa0f8c410881f133a4aec3db8d671a1e16bc08d83010ac615ac3328d54933b4aec5fa497d9042206417784c51ad21dec39c8dd5128e312c3548a2f171d155e24c87b3257e155c485883312fa158c2b588e5133314142f184570d2a4c44a6884a1087e0e1c117923292fb0fbc18081150236178c2b993290f56235e675881119d1155e3d992bf093225f414c83df09aa1e8c3db85e51332046c18085630e0613bc3848505064623f41998557250a1f3c46b852a933333a440d870311b925f65e8881b25762f3a3d9d2f10f651de65528c2289f71de427d42ef85de0a6244ac0e50ea51ece24c93348f0302946de434d8bde1c0c30c85e5112a0d34827454ba59a33821a6c7b307260d340d244998a96033c37a86bd093254ac40c881f1ad6326c2d78781189a0a844ce89988f03152c35e84991032207c06786f51936242c2f382c512fa00f224cc54b0d7a26542a586bd124a1e0424c8811134606545b349a39846268635b83c5154a024c42e8887252d12663c0854b0d7a033c37a8d3d184233a41f88217032a34f42e987dd1842249495f890b16ca0574a728aa50ae6215c42c82fd121e0b342fb89270ad64dd468e84571dca1a5424c47818a964afc35e890b019e1bd4162897f0f02249c4d088111a3e15ac01ec5050ae600f48e3906104d246624d0cd3d1a3a174c2b585f7121e2164905819516c91e0616285e726ea23d42b9869100c10ea620380cf0751019e03380848aab1a443aa43a98e0615541d4454b8f021af42a588191042131464c454b8d7a1e044108819019e065437a8739098a0f8c5c78d11189635a41b4854a8f031e0435e890398e620542628c6e8f031ce406781950dea1af4262859f120626843c0815d07d2085c55281170786215c69d87dd05fa0b349ac8cb08e371c6c65a49a199ce2054675499f954a2da4601499d92261b941b48696933306545c8497d858a158c2b5897d1ab1265e1dc83e3122e20ec152840e8d2f337434b8d12932b31c44088c7292072d8c40a8b668f03307c40a8c228e372054658459f9a4a2054694433daa024dd43c08022856b4bf42cf41c987ee0ad410c83cb0e36095c19e83b0807b178c2a789032a2500ee01f803d039200ea4c9c5e50f6e288a2aec84927320d0c2ae42978bc61bcc14b498d931a014214bce89052d0acea7882b29207153ca3646a388ae428435147b1861a240c12b46a388ae178c77287b122421a8a4c8c1db20c64e2a4c6d52f1319263e9668c64931b45dc0f491c8918f01b494342478fc2091a406c0bd1019019e033806b209919de28586768f63115c49e46778f62231a101ccc7103633120f7c1ef222245e40f491ce80c314143a982030cee0182468d45f04b5080e3aa834f05ca0ccc3e741eb91a2520c10181ea8c4f17bc3138d551022355a4c4c5910b1e01824c3c38706661f4a4c1c05113063ef40f39184930707f47e847619022359a2d2c5a50ec12606842912d02a2053c7b044338c262f52015c3f704320f2c219893b00561b824bfc5e30af225f634a84570ea61d54a6886ff035d211e2a7922b20c60764920884692c32eac4088ba892b731f44088c7a8e2f206c68941eb83d63e6a351c6a30e2d251608a80209277096c328825492672ea440d8ba68ec3142c3b08ec50045156e3b085570ab6117c943493187820efc5b2492f859a040ca5f4927996a204465949259a4e2044694447f891611fc7e449218ad60c0202bc0570bed107614c839d09aa1e8c20e490b9216208440c881f1afd242e4858811102a34e2485cd3b103634f220ed32d083a108a472c8e51a3d010625080410951241e3a9875112031a2c0d74875845e11749b7478b8f1621d247ec5050aae01d499448f58de6105a479c3e707c22f1236ac6d51ba910ee2bc843a8933128421f822e8877178c22b869508761262472c8111a3923860b293f491a71f8410c892491a33ef48c281ed235d230e40f8d6686bb02f41ae469786ee1a5a21ac59108691a9e353802286bb0b4c1ae48b58dba1b2c01148b389620172456c513099d0bfe00182fe88ef4c640d4847723ed1a4e1f383f12a611a3e34786930045227e285855a90eb110caa5484f8a161d8a425c2cd106b073c195483397a620445e848038e0a24823fcc7f10fef2fdc40d8bf88fe3204440a8bf4856716f41d842818dfe1d4a13dd23b076a0a020c0c3e302360acc13d8180850322ec14047ad8b6e1b9213dc86924761e3444888bb04f62012293d32d03650a0e996852722da0a0c3d087fa8ed749e4635475d81f64faa36dc6db0d92008a37cc6f9104220646ba438187ce0e02061c7e10bda141c061424590362e0211fc23f048a0ec213dc6ed04f50ace1f283690236060443488672476224445288bb05651cfe3f192a28c230f9c1f28bec832f065c3084737832e4d6a393c21b06610a2e1e5828a8e430b0c9df471f8ee61e0411746358872))) (q (ReplayFast.packedGroup 6 0x20442e9819f167d174e2e9881100da0b1c00985af0d4624c45ff924312b62a9427893328d47204416385af03320a2c4b08c6307e6417408d886509b221644ad920b0af2315c2f9c37b083d173e2ea85f70e66243462c923b091a263a009c01300da067c4c445718a022a9462640578baa015c27a8cdb1a22040c21b40578baa0c04399811b194d004e03694db002500f61178750802700f4036801300ae18e42adcd69103635aa02bc013007a01b49dc82c71ad6067c5be897d07de175402b8cff259a046c432953910b2040c03083c91991015e1fa87ab06f2526c246839500ae3322030d20b26fa332407f85f2802700f4036863900c2004c0cc87f6802701b431c8061007a004c2b8829d0b9e206c62582170d6e0f142ad8631954a024c11c45718ae2173e6bf8c4d022e067c5c8457187de17540af881b1896085c0cf8b8f154a071c42b8cdb247612349668d10838f0f1435b87db154a024c42b885d26a60bf44438ff680270fbc2ea817f0c720f2c160949b038e344c966811b10ca136442c86270ae21bcc351819f262a231c0638b910026482c3188cdc838f0b041e5949b0baa206c68892cd0236219442c895f038e0dec355839d073e067c4d58b8e838f336c5b4855a80c3071c03682c70c7200f403089311206085c2e7837b033e06645fc8b1d0cca1adc1e2809310ba4d4c4438765047606d47a145cf8c72173c0cc8bf88b9f18e4163819f12fe0fa44d3819917ba23645db8b1d09e21ccc2e789a492ff18e4481819f042e25fc4d389a90c72066458e49a9878a1f6c0ae8aa510ae0bf41668199176d269e0cc8bc492ff18e41638903078a1adc3ed83f503321eac1bc949b033e23645db8395163a19941ab815d0126040c42b811526a60bf4171857a920706645ce48f5a0824df2030c28b03320b1c03041c780da00f41f785d5058e18e447a8225038e4b3408d886509b221645528931033e2dca0e3c3ef11ea071c11285d5058e18e44988cf509e215ac2fb890f10b2067c34641c78baa0b1c31c83f50f560de4a4d819f072a0d5c08a818509b2219442c8aa516e615e40e348f587de0b1c31c88f5189a0a2c689811b09b225fc6ac48f587de17541638639120626a44d3837b0d560e7476088f493570f1ca9c850101fe023418a94a104b523d69ba88f49353305c08d84d9126230ba4d3c3ef0baa0b1c31c819f134e4b3408d8867114a26a4425cb4d06ca212a4d4c5d5259a219442c83ef02361364905897f197d212e4258b4c934f329c5ac897f19ea268e278869a92070b1c31c83f505161eac1bc949b091a067c1ca8c0d1666015e1ab8103022a54e201ec03d102a20440368057052f536c6b3405780da536c0368199102200f40368be300ae17d4408806d058e240c14b8c3692430d3c37f8332852f15cc14f85e3052e26948bc81cf19f9240e4d1806c82230fd43d5811080af0b1c2f18557134a015c2b58d4289b313c4490403d80da536c01e806d1206269c2bc85d3102a204426c88571352067c5c649a9902a20445528b69189233641e582c106f6526c687884706d6073c32c85f5230d240e40a88111206269e0cc87f09207355427885d30ad617dc486923b07e20c0482e81151a1e15cc48145498a92235201ec06d033e01b4a6d806d033201b44d188110aae15cc2f182c7134a269c58d8b9b17b6024c278856b2052037401e49a78eda13c42b580568edb2dc4616876d19e5015e1f885d300ae00f24d2c57307ea1eac1bc949b0fae23f41ca92a506a9268e160828b00c3178c2b98060933b0dac3ea499987e21f74a814989a9b6510a0e3c7ab038d18c61bd86308eef0de4a4d87ab0eed25f60cc8be4838f0de40e3493188ae15e434a92cb069e4e0a2adc19f171d0186030869111ea4dd43ce87710ab6213a497cc5524162cf2481c7ab06f226ac9c248f3833e2d0246cc56b17b9230e5528b1a90531b446f147b38cf23a221e7c3cf0efa180c79b86ab06f60e749ee46d98ede008a347c9e9154a304a346cb59154a305a332cb9d154a2c721a0cb99154a2c62177c6790ea504ce0998e5a80db0d0403682ef1042206440f8d67257635aa2c9c82111850bbe26282ee8ac3170c36c4341896e0d0215ad1a9056915762ae900e86170efc49742ff86160bfa061c1630185141e3f1850689330fb424c454d92164af22a3c3b5126114361f288f289f70d842a6408f86d6023a24cc11f0a8d08de1e88236883b176434642ef868201b440c882105de35a21a0c49909ea13c40368819103e0d0420e92bb098a356220ecc791aae35541f1841d0f6e13ec6158cf1128e0a841b4891316dd0d062bc899900da164c24c80410a1a15e422b88190be213d44858bf7068215849788cdb01662e3c70d920a8caf0a8437245938af2155c35e80cf0ac33b943518675105114361f183e707ca2eaa1a6c3e111b101b624c834d00da143468a84f71a4a4aec492450d893201b41a684f109ea347468d92bb1022347a036c57913320d3448580418bc6115c2bc94d10f46195c612937b10521434995806d0e121a3c02080c7003d155e2bc899889b30fcc26c44e7820654e226cc4570bc648ec4b48187030a02cc08a8ee522421bb492a8560869b13141a644b58bce115c2bc869509ce12d4819434d869a126426c85ef09990d06301935513120d0492f44d98b3e) (q (ReplayFast.packedGroup 6 0x4ac0928155009e26b233dc62b1a5d107e08f82b28823047c32640818daa004c2d780810822107c0cf88331a7a04741f984d900ba347220fc19f1a5d104604080130bde10440d285af05860a2c15e867b17f22e446898c9b023a0fac31d84d919ba35641bd841e8cf7004ca8e82c305160af409b85af0cf62ea45e18b1b07e21e4408f864d176a0dec42584f117b6107e2bf841e90970dac86a467b85160b0c1e585670b5e04741f981d309b2219c43588a5106e25cc337879129de126434c85430dda140c22489070ea6497c34a8cbd0ee20b5c3b187c10f864002337c1d310ca21641f985af023a13645ab8cf316d21a543378ca48c1748ec45081d3178612645da45cf90d625cca774411aa3a16bc6978b831aee2fac160828b07e6341408d92cd09b221944358d4b10b225cc34a8e0116d21bb4667880106f61e340fdc71f0fa102060098811010207ec0cf883308220f7c1f785cf18e51046408811d0b5e136402e8d1e83f7067c6984081902254742d7867b0ace020415c8707057a1fc4419811d03f613c430587528103204433d85ef034a159c408951d0b5e0f2c161828b11ea04dc2fb84f101022c745e28bdd023e380496586ff0da2105c1598bb706f61c7c16b831501fe0dac2bd42b386ca254a040c4f105160b0c2b3811d0df62194433885912be22940408b4116b22dcc34a8e01016a0dec38f9468816b0fbc425408189e20b0c1e585af078e4df428080ff011a12fc25d87ed0eca0204321837b073a0e7c1ef89aa81030b0c1cc8b6905160f2c65f857f0d2a38040408e3f083e43843e786ff0822110405a82b283f70c0439983eb196a07ec67546a38bee0c0435183eb16b123d614583cb121a243c91d88590df62c744dd864306f60e7447a46fba59a51dc334467baa3a16bc6988b8517da0a2c68383eb02361364a9c8d4d02061a54668866f86f617363c1946882970f6c2e687030df649b4731875b029619bc33d93890ea514be1548b2e8273101c0b187e104323ac415b80cd0a5e0c7c09c8290939b058c1d58377037a399a4e4c40b26692716610881b183d0bee3c682fa906b0fa441a483187a21f843be8603265a1b24418435d81ca0c7a0e5c115019e0c7a0dec7e107a236a410d840105a6058c76281bf037a072c1988dc306ba0c7a4e1cb3f10362cf24e0cb1916d22eca4dfc3cb0582526a4decb8316d2333a215c3d1043210ac4fa49bb963a2da45db472798b2482c5a040b98e4e02e202ec5c7014a0f5c162805c93730ed415581b7286e0e2c17949af9b520ddc35092911ccd20d61b5883481470ab405146a3921e21645b486a3176d1fde6888da517ed16f61af94c4820f341440d8d0280bb02ac0be8107010201742de90fc8103032c04080ee896737541d7c0050d9a1b040ce4297858e537a11bc2c7051612343fb42158fae0d5c1aa868b1d1107ee0fd83af046d004e10a801309664acc14b8819103e20846b581911ad10a5e14b821500264acc49284b30322167a2adc36f0ab512ce10a8013256612cc40c881f104235ac2628d688967004c9598215052e167c4d784b2936f2da4655455b86d2327a259d335052f12cc10a8639052e0cbea6d855a852f08542598811102a0a5a15ec2bd07ee4b1c19787008967004c3808013057a537c14584b2936b2c545b48bae936306dc11a45258d7a153210ac9b51362085400984030bde03349e7819524f2153429280cd0dea086415b93fe936b066410a49b39366308c40f8c4c936720644088c209363085400989af819a1bd438045258fbe179c0b185050ae617143bd85ab0c7a1494937864f29811ae634886b8935326a46118821189526a640c8815183d26963f8881f17211c5e40a8716842b004c95989a5042a17bc4d789a5002626a4380c7070e0126be978854c935b01e407749a9821a0644259c2bf0bc61c1c89787530ea212cc34886e88e7f08641ba4701857e03449144191857e0642086c2bf07fa05841eb8219014a494449d873f035e06b476940d7821a041c06b408b87fa05841eb8219014a0adc045803483230644380868b0ea5269e1db8c4c934b085499a48f391e620644108bf691e72f3c40a8bd2906720cc40c881f17f11fc65b2881116cd093e1bb824e8ef31c1c700423786ee08da3bbc77916cd08560cf8013042a18e4479877729b61fc45fc47778c721ddca6d898f972220545c647778576536c2ea83f70d5618e43bb8d7f19ba482c42b923b259a344c1bc94bb13de3fcc62682ad23e91dde2ea86ab102a3364905885724764b34a1987771a1d25fe486890f247621649668b69194925f65b48aa51815256e486890f24762164966868e9263175439985f72a5a328a481c90d121e48ec42c92cd0d191fde5b48aa51725085600982bb07ee1f9c31c88f31022206c3fb86ab19b62e3c2ea81032416215c91d92cd1a220de44f78c4b042a1d94a5d48f38442004a46ccb69154a3032463c11b07d6139a351c90d121e48ec42c92cd16d2329a2e7c219258d01b61f481cf00b5004e0368639002601b42e78c871022536c64245cf80da536c00985cf0be7174c64d881b1931174e4088815192d173e009806d0ba623cc16385af0be624c463e84f10ad6173c0cc89608be7326c16385af03320a2c4b08c650baa0fac08d84d92a72256c08185790be631622e9c06d0026) (ReplayFast.packedGroup 6 0x1a4444a410f8666043a18ccbcb195a17547488ce31dfa15120f7c04f0bde4ee40d24183823e04745dc41338baa231a087c57f0f9d02d63d2930906ee1bdc37e853e813f0a7c9e9404f816a065405a804f0026067c0998f1d0cf620cc08e815f0ace26cc2d788cb026e060c69e8ceb0fb60f1435b83eb1b4a1364432886b1a3e257c48487010eca31cc10b839105960f4c6de810f0afe027c18c91d521dd060e08e85670b5e20441f98ce909b21e4468e86990a0615fc4384133809e02d40cf80132a3a0c8409992f1136620cc493815f030634f467587db07d636941668865298e1c046394183902223d46744133816a4bc4009804f016a067c19089b31066249c22c8d3d0d6e0ef408e85672a3a16bc0db8371030613c468f86950afe04cc2b880630686070c0f780ed287515c6877914b2159060e08e85670bee0c04486890f12220e1491d888510a608ec11a818302b2023414e80b31359116608e85af10220fcc0e984d910ce34744298695023a249c4d98567036e0dc40ac80791d5615fc22c8133095624dca1d894921590c86978867a85d70a7c08f90a282af0dac1904133a2463fcc3ec40b5809e004c05a81990ae24d640998013009e02d40cc8571047a159c2d7815716ce2d0c1758b4f0f22047c24c8365115222e447b88550bee150c0ac84f1089201e45ad857f1e490bae17584f1046e2d6a175cb43164a06dc028914b1ba9055e2d78157133e2174443885705d6308c65a860519d50bae45082eb012615ec0418dd507661aa494b457b8af612643808c4e8af71c0462d42eb981e126460141578ace16bc4cf8859121e17dc1ff85af133e217444384f10106375411b83b3072e1aa460c92c701264a5c63341338026013c05a81990ae208f46988b5f18362a9442b896902ae180c9aa82eb0d9a1b042c88ce307da033c41586ed0dfe08bc400878d0265055e009804f016a06645af8c1b154a2164487885b10a615c411e85af195a15ec2fa85eb019e040c302837119c616f40ab457b8b5e17dc2b1856b1a2e1dec34a823706fa1f622b8c23d0b5e26cc3f8867b01260f0c2b3817310ba2164443890f0bee13c42b8857b1a7a347c35b86950b9a0ddc380929718e515ee4d985670b5e024c1e1817310b2243c2fb84f10ae2215c45088111a3a1a542e6835f06ee1c046748c71039e40122b8c0cf0bd6024c2d783c302e6216c42988571142159c49381030ae234f468f86b726a61a543b2857f0fb20d7c2bd8115023e25641ff8cea8ae3159c408849919d20ffc0c98115079f0dc40ab40b5809e02d499a43af857e1de2175c3d50efa180c1bb82d327b908de6ea857f075d02d6a6d80b482df0b1c1e740b5802608dca8e85af058e15c405a83c9017e0dec355848d073a0f7c1758b9d17f22c745d586b70126085c9a9876502dd0bae2d7811d0df61364432885912be0bac5528b9116e62424965876527b90bae6178e0125961c7c9ee40b5816a2e745fc8b1d0cca0f1435b809310ba221c15e9297175502d62d7811d05d6182c432886710b2229446c868d057a02d45a0460b8e021bea175c567058e16bc1bc949b07ea0ecc1cb860b09e219bc1758b730d2a3804965834f0dfe1ba42bf877f0a7d0bae08e88d910ae217491d88870cd20e141f7876d05d64b1c64d42eb81261adc9a982eb04751db615e8c5885d7040c175857a8cdf2ccc606863b057a3002305c11d0ace16bc2fb8301121e0fbc42c92c70e4d15c61638d7717da31045c2815f012615c442b923b057a17746478d0707de085c24681c719a108de408951d0b5e0b1c4258567118617dc2788237017e0dec355848d073a0f7c3058b9b16362f6c4b080931c024b2c10b86a90e3e05be1e183c91e860c540da80ff02de2174443823a8c170b1c0e9866f0eda21ac3c893d91c0108de2b385af1022230c2fb84f1058e182c11b88fb10ca074c5ed869525960d3ca0f48fb90b225f45b8869512423802305c60b10ae25f458d8b4b16ae23d63c88544846f159c2d78811118617dc27882c706f223d458d823717b6215c34a8e01057a25a43e886ed12c21e341f8880091eb0fcc0e9886510d621644b9897d16e21a547978e0091872434487923b10b2074c430c8c31735212e1638c3f17d62e0c55283f310ae48ec4b494330bba0454682837929360fd4246839506ae333c3c688010dda38044d18d4a8b7b045447d4081858e1232027c6d50102065402780130102066433d823d0fe216f465a85af0f0602e4675811f0ace0b1442584f11a3e1a549658e011e8e1bfc63981af05ae15fc0c5c0b902c640340e781ef217a062c128484b858a02e467587f11a7a17dc487891110b2214c280808d06d6056403c807f1a3e15fc874818901dd16f669e83c70ace16bc90587330206216c43084f110a6259c68f8695058a1d543a986a90da208bc3f687650afe1f3c3ec879f06be39ec675404f802602040cc867b047a06543f88811009e32cc2b385af058a212c2fb84f11a3a1a5470086ed0e3e02e46748791023e53bc4b78853106e150c2bf84490fb216f4792484b9022013c6598567121a25a44788783017233a43c8811f29de150c3768449019e13a205cc3d102c60ffc1bb82d32156147c1898ec51d820bfc0ce80b8809f20442b3920b0206215c42d88a110a612642f580cf058a33a41ff8193022a)))) (q (q (ReplayFast.packedGroup 6 0x17a475c8321063634142a783690236060485d827521d9015e027801300ae206440f8d77031606545fc418b8816207c40c85af07ca546420e923b09e222ec6ac818b13660edc1b9840f053a0a8470087071935062e40c881f00ba356202bc04f0026015c09cc5a91391015e40f8819081616bc6bb89a50ba2159c4e4805713662a9442d885910a6243c2fb84f11ab21a542f580cf0172043c66e85cd06be0ddc68983e128e9043e1b7853a8173045408f819307fe344a02bc819081626942b3881f103216bc02b84f11ab21a542bf8f47058a1d4c3aa834f19361bfc36881af0666043c1f1819d0ebe1e34689811f0c9a062c66e40578772159c2e8881f103216bc2fb8733121a243c488891719ba228442c885310761e0ca6e80b9011a344c162836907c2047c207899702b207b464d832b059610aa027c04f032a00aa027c0570056013c0098139087e0f3c40a84f50b5e072431f878d047a2c945af91350d6617442b38b4f0bee047c486890f122223c447188530a82162c28193590b8a1dec2618b43085a0d9448c852c847b13d42d7838d0ba2159c2fb890f10b24d644cf41c98b5e072411e93330eed0f3e21f813900ae00ac027801316c634b460f8aa510b6214c2f580cf0ace020c1c983d5032632c408a8103079d10fe39c813980ae00ac02785af002617bc2a682db080e18fc89a85d10ace1e341598139138a2a9442b885911e2243c2fb84f109ea346c673822d023e00e42a184490ae10ace5b1881b16c904e60158057009e17bc2a6863f0f1a004c16d85670ba244d42d782b309ea206c2fb8b6519d22434399811f114232cc09c899d18e10ace0158057009e17bc2a6801305b6159c89a8d3916c6339c08f82b3196204e463785ef0a9a44d467382db0ace34e408f82b3196218fc3c685d1080e16bc3c184d10bee13c468d8101819e08b42bf831f007210fc25581010a55134648688a11339015e0cc802b80ae4bc402b802b009e16bc009819f05b60c1c2b3811d09a213d440d830107de49e463844d1809e00ac02b819f060e004c16d811d0ace16bc75c813719ce0fac26c8d1b0bd249e46378341839e288c2bf90bc80af00ac2f78057068206921c6cc1b022e1daa1a0c5e907190c1e5e7881b17a1015e027802b00ae4cd216dc71d1a5d015e16d86e70026015c2b385d10b5e0c1c1a08859121e17dc27884f517b22e645fa8eb90d6e04dc5e0811f0afe43ba1a0c34110362182183c0570ba20fec08e85bd09ea13441bd86ab0576174c09b830710ca21a442c88910d1e17e459e8b2f22ba182e376806c8bf32a94624850106d612fc86d45d3a61205ac3d9851689a33ae426845bd823a159c2e883fb0b5e17dc180890f07de21642de881b0ba62a944be8bff05761aaa2e9d279138516f62b385af0ba217dc75c895a85b7004c02b85670ba216bc4df857b05b616f442c890f0bee13d458c8bf51766107c5e045bd9382206c5da920b16350b6e2b385d10b5e047426882da8af70fec16086aa89a3174427a830710ce229443288590b5e15ec93c836b023a24bc2f484d10f1a1f522bdc9e916d2328a183d2cd0cd20fbc43c42db860217dc1f783eb05b6206c5ab897f0cc2318a16dcc6113d21984498405787f605ec02b82db0b5e0c1c40d8b83187e024ca9243079ae62e044958c3c85b7215c91d81079d72041a02bc17b0b5e0b044df86ab020e4d4402b417b97d2206c5f541078baa4b3408340578caa206c4de402b809e00ac9788013009e00ac0e4951d05b605ec18384f500ae536c69d405780ae13d42d781d310ca2164a6d9359133e2d8a183c5af060e17dc487885929b61dda183c5af00ae04741f9830085b7013c39c802a85b3040c9f841c98ace05eea6d86f880af536c479402b8bde15340cf87f90026060c08e85672a3a00ac02b817b09ea00d40e487f70ed2312a0bdc5af0bee0c041f9890280af1fe408e85670bde153402b848d053a0aec0bd84f5006a07246258c99072235fa0e4c81103a61da4624417b8b5e17dc180890f07de0fcc42c89c3154a300202bc11d0ace16bc02b84f5006a04742b3817b19b624d46bf417b90220fcca9b8cd880af16bc2fb8301121e0fcc42c88d90b7900ae3fc8013030604742b385ef0a9a54742d789bf026e00ac02b84f109ea189c16080350bde153435583df0cd221944af8859073e0e741bd83cb023a159c2d789ab1a1e15fc1b590d680af17bc2a683cb0ff20b042bd402b8ff204742b385ef0a9a16bc16c84f50056015c01acb8f10222e32015c2c107960fdc0688219006a00ac183870d0e26028498d934102f6428400b83b103920b6c30b86e080af159c2d785d300ae0fbc64c45d38ba6204431d8cd88b7b2e3c40d8b908af70c041ef949b0d560b6618083f30d45060e2fc82d8809f013c2d481828ae310fc35d4391878e1adc10b863086330f2c39041ef859a20d20c1c04f24f2004c02781ef06320e442b385d1033e02d40c18e8d1cc60c841ef878d0892150c47c886d115619a45dc899d17411166082817c8723067c5e58e9119c6046c2d783eb09b2345c1c88705057e38021c8c19f1796046c2ee8867114a31ac731878d13390c66009804f03de067c18c8e91033e060c2b385d11d1a398c1ef878d064211242a188f910da22ac3348bad12462ee2190ce630e0617a427492330366) (q (ReplayFast.packedGroup 6 0xebe059930287574ae40d941bb836e06ea0e3c217038d0e3638389068703173c6d243418d221b443aa431187c60a94188432f845e241a188c367081d0bee16687bc85bf024c9e18aa484a30f8c1b082cd084a064a10ec5b701260b7c4894203a8d6215a0e4c2b724a1055e900921f09023f720a5c10f00c2013c0cf8340821f018402b814b00ae16a402781df04a2004c0ab85d104060bec4338837043a159c0e4805680c3015c027801300c20c441908567065e16cc75c83410702208467d811f021e4d6466243818b66159c670811f021e4d6465543418b26349c40d8d24865f2d744108b78864334844108d5a86230c442d4805686370da415293371339043e5b4885b10a608dc0878ce08623018499a42fbaa32152a101cbe3103e2f220abcd5d103e3482030d4db00c104ce4ce903900d901860cc805707f6013c009813300c20dec35582c70576174c8a88137043a080c17d881b02ae321217dc1571905080e67d881b19f90186009804f00ae04cc2b3944305f6047c1018b7b10360182101c2372772080a11bc365046d0bee009804f00ae04cc2b3944304a2087464f8b5105b30dc411b42519d72015a11bc2d916d104ce1fd8d5d16ea2f7c40d85d51ab60b1c355813319824c2434481030e0a0454a9c83ef18fd087608f811d177904ce6ae8cf716ea2f7c0998cc083bf4ee402b41cb86ee0b4c0b189cd075608747608773062101869dc8b7880af013c02b80611ad2072c4108d288397013c0308057065d018602b804f00c220642cf416f8efa26bc30141398c061e24350831304a24a42030d4db009e015c030410181fe126a030c8150ec1015e02b92f1009e01846b5881f1a52067c02b406180ae4bc440c8057009e067c4924057809e015c03085b310322df2030c057009e206440f8b7d1ad601849ac8cc880c30dbc36a8c39036e0aaca5383830dc9015e027810100ae013c030819926b22492030c0610ace015c0278199124a34a4655813910ae228424c8ce110b6214c5ae810306e2056c03f82371a2904e64db8b5c80c3015c02780130332348202bc04f0202013c09c805717922f940b7881117c5015e09c93590272015c009951d009e24941e480bf0102072c6b586fb10ca21645be82c700c1072e08e81d31022219c6428cfd114a06063c8899c8273015c027813917922f944da8baf1022215c5f188a1052e12645de413980ae013c09c818129b62d720c0c04f00ae04e42b380132a3a06046948cc9052e040c21b8cfe83030fcca9b94db195504e609c8b7d10222dea09cc11d0ace04e46b58935199104e61f988112a6e331a080c5b313122d7202bc013009e357c690881129b63572027c101032a0404978804f00ae004c09c8101103e20840c085670b5e2fd420e811d09e2355493c85e91d72325c4668137068106069788d728203004c02780570272208440f818105f6072c9ac91350ace174431f878d080e208440f85af171a343c08f878303be17dc27881011aa9077e1dc836907c2243448889171142214c41d81df02b207b420741cb8ace174431f878d080e16bc89a831b03962d244f4836f023e231445488b911ee21542fb854302b213c4224807916de08b401c8eaa839716bc89a863f0f1a1ce46ea86a924f2072c19083e10c9a30245178c54864331845178c1286372e3466c8d0f07c2104217dc013009e015c09c81810c7e1e342038821103e35cc5c091351a060d341b482fb106251d461e42fb970216bc66681cb0c9906064e4804e8273102c2f786f90a9a4bc420585ef0a9a208440c8b8f0272102c2d78819104217bc2a6818111e6159c905885b10a6033c0878115023e25641ff8d1083030f94a9b8139a6b2336a02bc0570302052c09c419d86de0ed42074139830204e40274181833a06540ce8057009e20642d780130642159c18d84f1030208f49ac837305f6033c1c042fb96662d045b98b4d07c6064c45d88a10afe08dc00282fb16b10e0646c885b10b2214c45e8381021e045408f895907be0ffc3728c17054231921c0cc0d0326316218dc013009e015c0ce83210ace174440c85af0bee243c48b88591076060411e93590b5e23645a6872706362cca190c819170a08f464783810daa31041508373122508f615f80cd0e0e505c7009516833b015c978801300ae013c40c85af033a13c40c0823d0642546458e8b9d17ba0e341d78baa871b0f8c51782a10d521b943018bb6864316bc432885906424d642d788d90e4e0ebc5b94321a6b248ec45d886510b223645998b4d06370dbc0c9423d8c222e1400c8c40833b004ca8e8057009e20642d78181033a159c20e85f724c619920ced51d170a2fb46208aa510ae4d6491d8cd1246e4b3434d862d046e341a0c0c73900af015c2d4818083170da40c9418180ae013c40f8013030217c42fa8421033a08f45cd818b1cc649e475c83210f1a2ea45e184490326047c3718542847b004c027881f00ae0604210819d0bea17c4a8c811d10ce20dc0e4ce630f1a150c2248320833b2fac61f92791d72323468283690f3248f40c941818b5e10840c085d10ace10742fb8b9b122e0edc41d818b03262ea4382930917860f848814193876e0f8c1e6418b86de0da45da80b5178506062d78beb187e0f940c08705057e4c247008d051a96046c26c418197d6323415087031cc6) (ReplayFast.packedGroup 6 0x343467c85d70fba2a94489821d10ae0a74066802512d2083c37692551cc90b861de889922de20ba16fc21d01260944640421d98be33e410b82a104390a8e3458280852f03b4880413b80660a5c09d4191857e172436994810e621fca09dc0330276064406686f5047906460d28033032204ee09d8caf25e22d8460e81b718da0a7c10b83bd00660b7ca9a8d22827700cc09d92f105c22ff462383f105450b869788373055600cc09d82e119ae2d1c1f389132a6a330a170c2ab006604ec170819d032613c2170c8bd1132221415581b71baa1aa44dc94370206085c59d42a3980e2ff459682a50dca54d4201422996c20f342db8174844f033c4ac40a3842e10fa019c0a30066536c69940a38066089c05181991839063e64a81cf1a19028e9ac82270332089c01987df031e028c69185c90a7200cc113818f0146348c2e480d281471acc657819501462d820c7c033195e0ef41138c6d0546085c2088d230b9206545b0815d085633941b282cd07d208a4a56896d06161d9421e8d370fba1bbc17082fd1a56215c0c78583100215cc282878d0c7a53aa21ec5c90c7e52043f986c7036510ae019822718da104469181258b9244d42a540c3880e033c4ac80c30256049404c4411822e06545b044038b6e30ca1edd1b31cda4422123c2bb0a79089ea6d84cc82df0aec246416d90fe084a09cc5e902dd028e1e68aa510ba221c0514033827200cc6b08c43048e0f6c0b68bef0b9210446848369032a2e1c20180cd0b921f7c20e829d2902020c6ea8395072e1b1c1079459070e0bda0b6c03307b634240b681391ac217246218d7b0bb6057c1f387dd076e0da4966935510ca48ec669889911760b340ce882f044e2e544e7876529d10f6e0198247027235842e480d30d7e00cc09c8d610b924d54019816d1af60f9c62183b719a60dbc881803306de04e46b083db0c1a03fc62188bd110a22642689138883b0f841db840f045222f2123c033027235842e4843d02da35ec3ee824717de06545c3815d083a10aa21ec033027235842e4824717de10f42a544d18d5226e221ec033048e44d45f742478066324426881391ac205b46bd8c9107c617243ef84ad087a22ec91d8b3903a602cc1238d6c887b0674208d35519a505b6019813906963582019c16d082205b409c8033186505b609c84d9087a05b4296948b0b921f7c29cc4030d020bda296c4d902da10f415792f10272509c296422982ba08a2296cf3b16ee33e40ae83e10a7105b621e84d925e23cec09c853b291617240b6841da4de0ad606785eb056905b66fc82af083a22f442c852d0b9252340b6854f811a033c2a7416d82da040c46f454f8bd64d7415ad371056a4c12296cb7702ba14b229dc53b0067172421e84d90fbe153c06780328a9f101c17b453b887a37e415792f11e7604e45bb815d0a734d64296443d89b204e429c85c90a76034e06686f50bd6220425684eb0256049498280992562034c93f843d0bbd14ee26c81390a72172429d854b87fe033c2f58959095a13ac0958125260a026415a935c8a7744d426c4539a26a522a114c103059a08a2296cb771986156c67c8103033a0b3411488bc888b1114267427b84f62c5a119d4370b4208ca278c3e719290bde2f582f688bf32541288d0c883b5244157840f102e107217bc163095a033c4ac85ab0eba4482061c0c324fd093e2ed9488848f178c47085e31d7a4c1415a845f049d08a644c885902e205b417982f70b0e08c411489da806717942e487df095a4dc498288e10a1e117c04c88270b2e15642858033048d108e2f480d128490b3e1678ca0849f02649ae418b8bc6029c0b0816f895a22b209cc13918864bc45c3818b084635ec1f3816f049e3422049c15d076e040c049416f8272310c9788b87096e062c2118d7b07ce1f7c2df8cd307aa05ba211d1351a120d34127c36928e9062e6218b87154a216445e885724762fbc1f286691ada062c6bd842320ba50cc68481150f56093c2df8cd283171edc9598d090316324209cc13925e22cb42db8411165a1afc89a86bd0c7e304461d878d07c2047c3269359180d104640b8c468273104409c92f1102e52445c584f11a19149e45d85892a1104e629383ff02c64bc420884b70fbe14b41ea82d31b520ddc09c452d855e1acc1db88171716335c2db8631070a1b92293d2f108220abc29383d505a61df41bb8313036a22dca4645278eea0abc40b8b8b0f5a335a208ceb925e2136435e863f0f1a4d6415786b3076e13d42db8631070a1044372853889eb2d1c5bf86df16a513c61b4841089b3102c266427b87ca2d1c5bf827b0cd1134615482a11885130e1d282d7041d126e37680248933222c036443f859a1f7445788b10ffe2294823443780a212fc893442d8196007a19ac5db07e204843c894ef066a25c41c59010885732446218cd304a234220c7c18f29e9024e2db80932a4a216c44d883906c20b3417994671225108e1f387dd102e310c5c38c91042e0a84517821d0d52108a212c6130ca2191446444238c06334a13bd23b04ed0a0e20282830b1e4974404870b0a4d1076a378cd687b30ee41b0840f117648ec1ec83228437086c87e4411855e244a1ecc115030a162427d43cfa65a0f64277858d08460e741e792b90db21fd21e7c5910d921b6c3f785270ec50f3660e809316c1))) (q (ReplayFast.packedGroup 6 0x90460e8d2318da34d41de81b7277a085c02d86b701210906a1f8eab051d04ae124852c82170d7c03782c7008200cc14e82c5057e03f40ee943f025606d449b9307038a3fcc0e18f450c26042c60e8d2318da34dc69a8bcd1a320ef49de82170fba1adc0af807f22ca3fb41738f6c821750fc142810b0f5608fe2b987ce8217002c0318461021609c43e2810302f237b413d41dd80660104163943f058a04ac49b857f095504ae01982c7058a132c0958c1d03770eac691412b80660b149f193e7036e03ac24d40fda87e03f4286930b27c604ac3ed881317e6057c22f412b9afa2fc4649812b1a1503f660e83bd047d01be15f82c500661d1443980fd1092077403784e881fb090401982c51ba2452c4398745058e0104a1f80fd0f5606ec1258c1d1a6e34640db807f1f1e1ffc7c9424ba7c60a140db807f00a23e2c2428573287506ee3d586a9005215e425484ab0f9e186c29183330a3a1f94954855302f203ac0be81a481fb00cc02082c7058a0afc1af914b287e090443987450e320a7407e834700c6092ca86833b22aa30740dd8d18849700cca1f86a9049630746918c6d1a6a0ef40db82170b6a08d4443857f12c6527c3e7424b806650fc2bf803327c606dc02884630d5200a4439943b095212ac3e783330a2214743f284df09fe11040a6824a88833e2c7be8f8f1eaa09d441640fd8066010416382c5229650fc07e833b183a2f3468c8d2b036e01fc08e8f6e867721cc9f18285051e06dc03f846100a23e2c005847b22aa3e0a147d3e3050a06dc03f80511f1611bc7c242859aa6204c6a840fd8afe03f2125c77526164f8c20788bd110a22644dc4179872a115207ec2c5006612ac32786e90d421f9425482c704821aa401487450882116c07e85230f9e0cec0bc83dc81fb03ac07281a521fa20ac28a817d003e0e5407e4241858e0df211fcc1d18da34dc6578bcd19ca4ef4095c21702be10fa020c041033204aa0e0c1f308fe3a2430981c48257010489a803300821364095835d050a070415b85ed080e4ce4744863f056e010407684d909e20d7408a840702c61f843c680f9047e54fc4c18735032a35846998cd3170e342425e8df90c99070620381630fc2092c120864507621b8407c869d1b8504ae0208285056e13c41ae84f5025607044ba904b1b850706020835d01da13c414284f501d6101c0b187e122021ebc11f80f904360a3c0e0833089eb0adc076835d080e058c3f080c1220208fc07c863e850b010407684d909e20d7401986e728520b24142850f1cda54fa142c28526d513c602084f1058244d41be44f18082066402084d906ba101c0b187e10066157c164827f032a0df419cc3dd067113662d4804089af1d142af42099852354435b8d3e83d308240f482011f4508268d381e71fd507ce27884d703e608247d044d7a34a07c47f4447f88fe135c0fe81ff1fd1135e7e1820123e5010602084d1858e002223fd12722c608247c6404181d60102215c1b31cc50eae35b8d3484bb085c16691648493092423f8156849311e424284871f99010693c842b09a20eac12482c900824a943398e890016076c008945d0f4a0d5c1ca8d8c80830eac164842b09a2092402084010f4a1ebc03e8355072a0974325828e808300cc14e83ab082210ac14b824901da010427a87350d5e3bac8c244119a6632445f78cd31af2342408d841080830a5c8118fc32a7e13648f5807f09ae01048ef84bb1a7d13d66b1881d1a45134675c84d1056e40341d580ed08560a5c124829d006613d488081b50a7634cc6698d791a121fa44e8453b8e6a53e2239cfdd1d4a11cc7e9452daa523f6a287d42909eb0a5c278cfc323e607d48c544d9a87a397c09b90da89a349e416483ab89a2092434883ab1cc513461248db0899b1074028449b80a24b4425f8ffb201207d47a5443d972e06dc5d844338e961f243e1868b0d22201c402839d073e16642cd87630d4d0926124842b9d720df2124c03308560b1412486450dc203942874249806610ac15b82c50866092475c81da84930924215429786e20dcc657424984920a5a215c0330dce21cc3a282bf0e92452c98484d5285e076c09b8e5f217242940f490d8883b449424a911e88231f6c27d4403a27e165483281471ec10e5ea108d18865b02846e242e18cea008a14ac29505620a94648429598da0a9c69941138016044a143c0d1050e0a52019c73900650b7e2008331044d0b3e45e8885046500ce9ac803281b30afc38380d88523172436987f30ede3bbc1c994810c3206cc9da8022843b24dc572404d851a0132107c3c30c6104ee45e8192805b3b2c091802d1011020e9a894328067536c09d803325e2020c60e8c0718222cb41f084c5099254d461d8c4718661e4408f821c81074bc409d8033041e32bc6508b4706d20f8426284c92a6a020c6ea8ccb19ae330c1cb86a9154a244c5178857053a314c91d8969059e53bc24d8bb0841f4bc41078b610276339401984c5099254d46958d371a461e4408f83ed043b16dc326420f899a4bc409d803306de13142649535010637543bd9491072a0e4c1cb86cd043a0b34201815d0206107414e82a105be0334148820f039a39943c6832d11462164a5582e085bf0574a488c950fba0b7a201cb7f17161e448b484f50dda0a74150802516750876a488b531a02) (q (ReplayFast.packedGroup 6 0x744378805b111e224443e8971041a19744004065842e0ef40198d35046a222441c8a2700ab51445b0405380660a7400682c5057e03f40168bcd02be34dc3ee8c1d18da085c1f883bd036e000c35481b1046a459444182cb24762f34a2c81350de6074c695404d89fa23b40cb404183a209e432d820c805b0db4006877500660b1498582bf00061c6425b829d27ca03f40db831d008235f46498bf102be176c016821d00a2013437680530a62169c20784fd05a222ec21d88e912d205b4085936110021a143cb4053858a00cc006829d17e21dd498582051add01361628033001a4f9414e82bf192600b43a586830d2a042a020c033001a0b149f281b7053a0afc1b687752616000c4098c95042e010420788bd110a289c1198b8b0b5a1b92020c033001a0b149f282bf192a00b610b930b053a1aa4037400d80060b14019800d19aa00b41ae80eb01da18fc26b944f03762414091821d0fd201943df8052805b3ae4001800d176200b4a1e80410e060afc6298ca1039e0b14603803319aa1d2c21984d50d2a1a2c6658cb903b604848c5918521721fa4118950d231e40548c187c701d211c42368f9c80830afc6298ca1039e000c162802d043a1c0c3a584330d16076c87b402d8d9e1b0c215401182464a842218756801b003475c943c801b000c162800d0d5208740198041183a34d40db87e90022101c1ae80eb01da18fca27855f120a19d437b802d009a554a008c0331a6a1f6c15f8c6d058a307410b83bd036e2f340af83ef0022486a020c03300820b1462281b7001a1ff400182c50d5208740288719096e208c4bd88ef09f9010600182c5001a1aa410e87e90082101c1ae80eb01da18fca27855f120a19d437b802d00a707a47c8804da2ce07d48834041801a1fa43f587db058a000c35482bf053a01541f180410dca2cb4029804c80ab1aa45fe8ba5036e0f944e886e518be2cec029d147014e3b2a026c703027501067488217036e0f8c01982c52616000c10e82bf00822efc0e782cd2436395472490630865010600182c5043a014410b83e300664c2c0af921b059a1c0c26a84330e96013489586951f021f1c67784872245003614b82bf058a0a74019800d1a6a3114649930b013d003600181bb057e0b1414e87db0782003460e8c6d179a06dc10b815f07de4594008c2cd1d223392006c3c1000606ec162829d001a087402083e300a62e5c008840f0f6e22ec02a8c3a80830afc1628bfd036e0104028400d800606ec15f80e3001a2e920ddc2bf058a0d74076863f09ae513c0e09399043a132a008c2bf058a30440e7870308661d2c8c5868b00224542029c1b700060b1410e805281c70b14001829d0e8a1b3c36185c101c604ee5cb8c1109aa00c461d40e387820a7404fc1b70123085c037c235110a04ea006c2bf0e8a4c240068c5e80a7014415f80418e32449c219874701da0902006c2bf053a1d1426a80311911000e0018041006600242a64003858a010416382bf00de000c73687470e9200cca1f93e50d2a0a5c0db8051006605b49f4829d001a038c21b80e91ffd00360db83bd00664fa434187c300fe084c43d8885001a45ac104944100a5003635b84bf013e324a001c2c7052e00cc02082c727d250fc16293e5077a06dc03782bf053a000c4f08091126e452c98381c51fe6070c1468e610c2a1f4400681f304461adc6be8c93042e092c1ff80cf0bd6065405ec3dd016d0246001803300820b1ca1f82c527ca06dc15f80910d5203b438c9101109213343a580bd1ead0246001803300820b1c9f482c527ca50fc0db806f057e0a74893874510e602440ee8d37114e1eac067895700024402001c03300820b1ca1f82c500de0afc0dd8003038a070c30a800d044608a2125cc9307e2342c775843f1b961304743422986fa00cc1ff8163044e065419c41bb845200cc16282c727ca0afc14e80ed036e00cc38c80510e9609040dd81b700a200cc9f384bd0d6e35f464983f10dca06545c44241a2c6132c42480bd228a1254828422980660b1416393e5077a06dc15f829d0d5208246918c6d042e08d44448839032a2d840818228841300cc9f381dd83ba0f9c1f18c9483bb0ef401981dd1926085c11a8885117a06720eec5b51026028e3728195171502461de81b703b602446368d3719ca4f1c10b81cf1c9210fa048c3bd036e52440488e4d1c9207744098c930146342a0eec3bd192a09746864091831e204c775406f858a0244736874900de0afc1638041053a00cca1f93e50d2a06dc0ee9127041203b4071c07f1f01024603782bf058e0b1438c8041053a00cca1f93e5036e03f40ee8091051a038c0008051208a1eac20e87d7109215220eec1b7077a0db46918c6d1a6e34d45e693bd042e1f7435b815f22ca08d417188871dc10246019829d00820b1416382bf01fa01bc048893722963fcc0e18e6103ba1d2c3e8800b03e61eac1204091858e00cc02082c5057e01bca1f93e5036e1c648808051039a212420e80911eae21cc9614241a562120c104416d850a346207ed43d01f901be07682c7058a010414e806f0e9239b4341835f006650fc34a810b183a348c69a8d19036e1adc03f8f8c821750fc3ba930b27c60a140db840f00fe05b4460406f858a0afc0858e611092073403780918066010416382bf058a0a74a1f874b0dda) (ReplayFast.packedGroup 6 0x34bc3158205895a14d438185e91cc613bc06584e50f3614841024209827612b42f193750a0a15cc2e186f30f1604d4011822f1229081609a874a80db450c03641e7873e0e4c57141cb8b6216cc58d413b8042072c09d8d2d103e028c6b941df860e207c5fa41cb904204ec37c82db1e3a16745af8321022e0f3c60d413b802604ec3f0824c838716c431940f98bc648c2010c02101f2070c62b881b1022072a0e1c1c3004203e4a998c55102a0d2c62c41c381f2102c01080910056314209cd53303bd03e60108c4f1042206440f8c5518b2315c148810e804303e41bd83c9012204e40e185d5004220449dc81e7191e0474163819f0d562d041ce83df03d34104a9c41e78272070c9dc881103be17541638081033e1aac6328b4107be046ca9c80ff0179008607c80910272070c0ef80a306f60f249dc8c9b0042323416380810d56318c1ce839f07022b8c37687510f064f72010cc9b07920084a19886510b20b1c0cf86ab167e0e7c2d98ae317fe0f0c12f80bc8043045408d802118c5070e09c80a32772258209cc0a306f617cc1fd86390d5624cc09c881b1916159c08e80ed0ba6318409b836b21ae3dd403f857f18f104e605189330be618e41bd8c97191a159c08e85d3026e318c1b590d721aa13dc2bf8c7a81f3024407c85ef034a129c08740f98272028c07c4139838604e20eec4391cfe52842ba41d1963e0abc59e41cb98aa4ee462c41c398de16749414139809e31a2048c199038602dc04881391962072c1a5881b196504e609c81c28397013c6554139832a04e403041c3833202dc048871b033202dc04880572a6a249a0e0ccdb102233620ddc169051a3e7a0cbd53300ad064e5a688111695062e6058811181902de05b819500c202e63f08163027a02e209dc90b0b9204ea05bc0b70332242c02b80fd82c617ac04f80fc82db12b404f89f726e24dbc038874e82cf0fe432140fd819e4f22061c8210c1d024604880c3103e03f40278cc68187030c24b80c30122208440f8cd9027317b406793f68217112c66e40c380ae02444108819103e336ca9a8cdc8123030c048813902ce042c07cc82101f1059e2d4813882774d5448541398b3a048e40c881f1935027e37f84ad0a0e08bc09a844327950246048809f07aa38b407e409f813e16a440f8195024620845c6412383960f8c1dc8123104218fc6878d730f1a047c18d4123881617bc292409f8b52027c061c19500c1027e2f687e107c6102c0b185ef1042207c29280410c7e343c6b980c30f1a17442b3809f0a060c9a066c2a10a5d030e15082a9189102e620387e10b86030c17b4091816e102c0b180911216052c16280a90dae1d54765868b00b50246205881913660334205890b103e20640a580cf0bd64f243768091024635dc05c821705420f8c1b98193117622f445f888b110a214c2e1827902b2079c1194123819e4f24376869706d2064c24c88ba812315ac2b380911aed042e1ea8e2c81fb01849fd805681f3207c64b40e98f3e516a071c819103e337206ac81f19b103361dd89a6817b1e0ca0040b78b3a015a051c77d26aa251c2e48060813f0da408f854111f220ec4558666812310ec6ac406fa1ba418c85c406581521b5c508899a808344d42a6401d8b721b92008d14b1cda1d32006c3db22121a0c1468e611f3d000e2688003008200740548033001a153431f87a10f3622d4008401d801a0104019854d0a4a44d4072863f06ba03e42f684070fc2157c0ca801d07ba02dc4e3884480b73a7428388b4809b12b42e192a125f649fa020c00d0066010400180a90a9a1f8402681a480ab0b340e78da50242503a020c00d008200cc60e854d179a32bc00180e500aa108c63640538afe10e402992ce80ab00cc69a87e102be1f6c1f78eb919ca0b34a6388651b4a059c6954053895e048ca0a8560809b058406a85cb0271010600680331b5a00cc006854d053a01041ae863f226a04543c6804d1396342a026c81d13963422020c041001a00cc2a68003053a01346228bf1056e324c0298eb91a15014e01983e50fc200c46b783d9171203542e5818a809b010400680330a9a0a7440e8c43056e3ae440e80330821010600680330a9a1f8411282c9080a01042f680cd0abe18fc0ca827f0179010600680330a9a089416492b306da01046bc8bf11ade0f94a8c923d061101061da800d053a20746b68bef005b0f94102400d80660034a1f82c500a630740db800d1a6e1f7415f8c6d042e0fc41de80331a6a2a24016816300061c6425b829d00aa0874028805b07fe065414b83dd16c205742dc810300ca1fa435686b505f2486c44b889d05a2222c43f8041009901960ae89e5046a459444482cb10720ec42e181751c1a146a02dc3f1287a339402d82cd087e225c17a87e91ce101561628053183a06dc15f8c6d042e0ef4016829d0d5208d44448839006634d40ca805480b750f467281cf00b5014e00682c500664f8c01982c5261600b400682bf00060a741b681b71d920f8c10b8053032a2e2437285ad059e103a02dc2cd13b1014e01982bf001a3b241f181b706da0b14985802d053a204c04887eb014500b614b8033053a003416282bf005a2f340af8d370bb61f7460e8c6d042e0fc41de81b71a6a2a240018719096e014c10e805100ca1fa435686b524360b4427e88eb0e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x31bc2b380610b6618ec0918bcf024a339a0f1c3952a450106034805b0bde072c2d9804d0ace078c0fb8821192e3364091863b0082343a0fbc1e30ace16cc2f78c7104ba048c31d804119d1078e2b385b30bde206c40f8c6f1962048c31d8ce7008301040ef405586c60152087c5ef0a9a078c410810e83c7237468741cb8566208440f8b8c836316cc31d4069841a01a405f804c80d3016c10680692a660182034c05b00d201940304069841a0af403440f79cda1d52034c05b041a0b1c11781e306f203dc2d9823907ea526c1ca856700d2047403083b305b200841f7866910ca21640b9808d0bfe1b0c0d882a30a7d03de08580f7001a0dc40c940f781ee204459f829f166103de599829f168101a603082d103960a4c1208b6906e2040c16c885b022a214c1ab835301ee056c0d8806900fe4b2c3aa81f717b61eec3e091a285272c744088b1a83cf06c420641e3847208bc10682c700b614c409b806105a2079c08e856703c60a4c17185b305b2329c4088ca485c72d644088b56852704742b385d10bba0fac1b5886710ee214c452815900fe0a4c01081cf200a15fc65f429386d604740f782fb02062d020f3c567039604240f3812304832edc4088bb484730664106405587de01520f3cb0b161e2c4458682eb036e2c2a085c1e71022042a106c2392a6a083211cc22f014608e4071c0e3124d08e6117805b051a01842b381032416216c42982390c6a01e41b8815a847308bc02d828d00c216cc29880fd047220cc149953684731c1c06c80d12a2d07461c481d0846f0b443c2422f840a083602d80608247047c11b410b966206dc5a5405ba5e217bc085814b014e067c2a6805b0481043e40d8ce882170c1c11c804d021e067c03289b3041a042c985812306de0a840168195106508361838239009a043c0cf892700ca26cc1de85670b96029c2e881951066057c149811d0cd221944428a27104e1aa40fc81b105c634f463887dd042e531c1659459045e083414e89b085c7257c149815f0fb620442d88c732986531c17382e310ed07e60fc8d3d18e2266467441f98fb62044639950319d5078e86490ad03c607e485e8dd71eed0c1e102810e850b1a540538635087215fc967828500d622cc9d84239a4f208e212eccb3103632c211cc19f0a624bc4485822b81b2034415f87070e02075427485210ea5042e40f88190216030a0f3c239166506ce1a0822a80b717a405485c31d3a079c41386cb04ba06cc9b8870f0b2e016c1d3945886031a4c63983e919d50bde36b8e9c81bf1b5c4cd82d10152037a17ac21b085909262b1824885a301946da41e78b86079a149c3e505250876050821c81f3032c07c424f8baa093a167c2b70e7d0a5e0108c52809b0b74026402b85ba00aa027c4b7009d086e04d821a813315cc4c340538872014c2518075013109062f484ad0b86079c12e824085270fcc1f78c72840b4aec102425b859a4f846d24239836e2d320e8c29f036e4442066c0cd03a1079e0b2850903cd03269bd80b78cf24c3a04ec7e1080a3ac41e882b7015202741cc88d2813b0f4410c82b70152027410e825b1276032400f40a38146043c25380b6843f1a542e640a381460b74026821f24f2242a10fc19f016f0b7402680b7048e4cd2062c3c30472549204ec21f018a12c404e929481930324261429181a2239a147c8e5103e20646ac428d934a20643f842858872128213fc471242909ee3e3831684e3191c722403f807e2eea10ec2b704320f4460240d381a614e209dc6170c261ee2026c13b07920dec051814b009a0b4c24682c10f060c4c9ee82ed2411013609d80a302960dec01580210122013410e82c70d560e7413887730e3e0832138c3c91e86147c9ee88430ea904265e28811178501360268531026e028c0a5837b0ace17443fc83ef023a19a44338853106e067c01a85b306021e0c084825d04e21f4c2bf862709ee01fc0ac836b049b093468742718a621e342a184491e6213a212ec5c3095a032c0638099088a007a126c8111a2101369dc83fb0d56028c0a580eb058201348ae42318b0a3dda10ec3c90c860e7c57141e78fc217a4276413b812204ec99a84a70295077e0ef8821060d04ee048872c827303ac6de402b827600ac09c82c30d56079c087417197d620445f641398056087409d83c90042024409c82c70462070c12685d507de020412e825f02e22044683837b0d56046c0f4c39d03d105c61e48c3f1a0a0f0c2ee837b0d5621941ce8859208205c212fc65317050976163824a849b04e41638beb10222fb4125c3fb0d5508c60cf813a80570084048813b043a00ac1258231049615ec126424b833e131c030402b812204ec12584b7081600aa126c81b0bf9092e04880210276087405182311036092c6ae4231846235cc4088d7506f60fec2e99151026e0a4c681424b8792206c40a8d7722ba0dec1fd841b01d60132120c04d09d508c6118804f17bd08c62ce817a806b263c40d80348453170c2f185ff104e1aa4014807b013e539c2358752844b4dd4106822f0d221b3c3aa4223845e083210ec0130a0a4dd42b986f30f16008c3f2807a841b1d443a982098d1604d209dc209009e024409d8209041a0874111881f1ab9088e1c788191abd08760158d20841b004c104c13b04121674106881f103208146bb420d8b3a) (q (ReplayFast.packedGroup 6 0x4c684417380262fc20b8c0131aa1056e0098d3682af004c5f9414b802635ea097c0131ac904ae0098d7c8253004c64a41258026311a091c0131a9d043e0098d528217004c65c4109802631da083c0130342334a07ccd550aca346a079c219296e4942072cedd02e9038e00986371a69035e322915281ab1f8c3f28022818b0eec152837328c9030e0e7917c816f101407940a787260c0a051c013289502460098cd500a60bec685408ba2e24c6c8d6404f8026013a03dc01327c501a6095824900d2055c23e920480d312249fc406180264bdc60e405b802610f202bc74311a1014e009949c809f4bd45f9404d802606dc6084041814e0f5c05582cf20a6072201ac39b01ae022a010c361004100ae0af825a80430ed4a11400181c20002009c013008200ac01080a30189008601594db00260084020802b009a067c01a85b306e2482c081885710b648ec4298057009e1eac1fa8379137e016ca4d839506ae045409482d902a6158c2b5807900a6189a02dc013008200ac01081990ff217541bc82bb01ca17cc1f78185022a03e475e904b11a9015e009804100561774048404f8e2e0932009c02b0042004c02b802b0042004c0cf95330082028c027819300ca062c1e185b3058e066402d886510b205cc046822880b7016c4088ca50bba2ed202dcca70bba2eda027c02b0042004c027805787ea1eac1bc82c729360e541aa8357057a12b47448849016d013e027802b0146008400982d100ca54cc020920b10ae48ec02b819900b617745ce88111735016e60a8811182d015e905885b1136214c42e888710ae48ec0818371077e16cc0158021002654cc1638041036e181402b94a700a20e2c1c185f10bea056c03c807f033204240c380b301de023411d86a90fd24b2c679404f8056028c010801305a20194a99819f0082042c1b880510bea013c1bc85732245013e010802b0026028c168819f00ca54cc020810b00a217d41b882c705c60b340cc8293023617741f5886710a622940ac832b00f207d40e681ed28e20f6c3e69054804301040158021009e536c0c14057877a06dc1b882f8809f01040158197004201040158057033e097c051806500f60b1c030920b10ae48ec027951d02e24b3402d949b072a0de41fa81c305a201a203dcc41102230fa034c3712416216c42988572476040c0db91f5294e01441c185f5030a056c8918115040e0d5c3e0912480c333444088cce80b7341c4088d04809f06640154041809a0d2c183802b0c720084051804f004200ac31c8307033e0104905885724760664083817a809f333440d8cce809b00ac0cf8060808309145c1402b808200ac3ef804d00f6015a026c04100560d2c00940418042013437c802b009e0d2c190402b809a00842f7854d00b64acc034802b0082208412e4069809a17bc010805b0a4a077c2ea854d05320e4c3db810f0f4617940a592cd10ca2164191857311fa482c942860d0395016e16d8821103e35ca026c0c3009a0644034404d81860134010805b0026034e06887148187013406180d51032207c06984c51935034e02680210056030c00980d32a6a038a069c12301aa008401580c300260194026953507c626cc069828c81ab030c009804d0bde0354092899508963bbc2b781a5072a1eac09790a902f21f2c2ae41258246030c06a85ef03720692091c04d0186004c2258021005601944d980e305a208dc0db85f50ae6074414280ed1f120a3a06ac0c3009a0354262899481ab008401580c3009a035426280e281ab03540268301004200ac061801300ca54d446b89b3051a151c166821702ba482c42b82fd0fba1f6c69e40d5809a0c04010802b0186004c032844b01c6235c4d981951066057c2ee81f910c9034e2d9865681870084034804d2a6a016a034c04d00ad016e3158600809b132495d8021009e013440f805a809b013c026405b840a3572026c2051a41008601080c307ee0aec355804d00d2016c062d4db0189016e02d80690186066402694db006a048c3fc40c380b60134034890b0fbe00842f785c500ae034c0d2404da4f20082020c0d51961008602094db0042013403480c3018b070440d881519b9030e034805b004200d42d985f3008218ec048c1990ff1008675c804d00d2016c06180211946206c030834b1949008602d820d018614c40488137009a01040348567023e024406285dd10ce214c01083fb22a2073c1b590b9217a056420c87cd216e081c85f40c5976a206c5d940c3808201a402d8239018603145cf8b350247159c08e85b305b10316a6d81f71036048c59f40c380b6083411c806900b606c4061881b018a048e2d98122818701340618055024a2fd20d8c2b310362d5c0d88bc2856701342e88bc10186343c120c3ef023a139a11cc199008107de64b8b3d024b159c20f40c5963601545ab40c3967a2d244f4805516310106034805b0ba2010402680c31042205409285b303ee015c6398cb50b92131c2b387330c7626a439a874117a6085c2a780c483ef016c1068040824b08345b340c3809a0104034805b024a20640fb85b3041a015c64c80c3098e0f8c32b89a8845f0a84016420d86960182091c567024507de0268b3d171e2d241f183b500c20dbc26380cd033a00b445d8b19114244d431f89e90f1a5542092c04d008201a402d8cb116c6) (ReplayFast.packedGroup 6 0x204c380801d054a04a2061c6bd0066066429280cf01863d1c37a884726ea049c345845d0f4e109a093c21b03e60f440678417035e06fc12b832d073e049a061c1990066149413980cf0dea066404c80330e02030c0944273832a066404c80cf0dea0eac1398813013600cc118834705f6070c1b482a1122603f41a542738756026c0dc82f9024a052c1b482a1122603f409742538fba1f6c09541c784c20b2418241c180f6072a0dec81302e1045e0e081b910260d1a075c1cf052d030e409835c8183204c0874099813206540e080cf013608e425a823b0dea1c040bd83010bce058c06081f301d603b442381cf00fe3d341e680fd048903069ba817b060202e40e580c110ae222c30587530d2209b2060caa5048a027c75e40b986820cba04cc1950382057405c8033013608e406786f50e0205ec0ad830107da038c001820701fa09140e381cb06fa026205cc09b0b5208e204dc415033210340bd809b039600cc38c854d032a070408b80b90489026e2018415037a10340cc87190186026c89a8033018219448a9855e818307cc0608301048a05ec0198295039e404c2af915301ae193c8b984bb1319026e061840d0136028416f80c10abe094c0de80330e320664206817b03e6035c07382728187030c04d80a105be0664206817b060203040e78199063e06f412286af03e645f43a0919c81870c7c0cc81bd048a1abc206817b03e61c6412c80c3063e066410383c103e609640da81bd048a16d489a830106ca0b340ca9449038106f620382b4818706f414a83010182030a203c4071d3a1b7411642b5881a1c6415a8e9c882b207418f4411a4f21532101c15d06ca0b341018b68863f0c7c206d2790807066401987190a9906260c480e108050c7e0cc803304920d741f18719019e10340958195063e0d1c08a83b907b618fc17d878d063510360cc8033102e092215bc5fb0b3220fa0f9c637056d07c60f9872f0e6a3f748cd81f123d10f6668b8b5b0bb20474a9c432987a20b5c3b98312858b0b042378fe285830f7413f848508da3f5a13fc489090e09fa15bc2c100060adc1628139034a17ac01980ed0a9a0f6c292863f080e288c1168039037e4404194943b140a048c009856907b10ffe00182c102fe0fe609c81a487bb11cc752848b08ea4842091c1db02450ec6031932283530ec423b81a909c50f6e75c854c87af477c8f584bb204505ae0e681cf02d6097a1d8c477076211f42328fd687633f3423891fa86930d248a6430587620724373829f22f909f62bb8304846300cc1a941db833600cc0b8881d033208ea0e1c03303bd03360e1800503362c2a05bc5db07e64d8c0c24005800a076c5924005800a2cbc05b8817166502de0028b2f038617848a380b716462cac9598b1f019a008459084f3103a2cc2010c11b0042149c27d400584fa076c59281c30b761054595811d2a32219c9b388a5166608c4279800509662c843c688c5164509f62be81c2816f2cbc0e185e1228e2c8c1f585d92a3248ec45d881d166213cc5908545033a1e3405b80cc8463204c59841db8346070a0c8c2bb053a104c20c82c106c609f409480ed033e03ac16380030066062c0c181db036a0bb445b819124124f54a05928f0d3e163c26741db83060d8c019835d0d6208c423f953f0ce6076a118c03304620f5c4f9915c87af44040edc1db1d12145a13ec27d058e060a13ec033101e0d72118c6130c39053e13e823102a2053c7ad427d9eea435c0a6906681e715341ed83b10dce1cec8da91d30f8603cc40e827d1d72403410cc17b01860c02079c27d1d7240341c7917c8083101410c8041014a0f5c0798e0687b70ec437391ca87b30b3c40e82b2813b4df404e409986821bcc04c8625082d0f560bd81cf06010e5e858854c844313843a9409d92aa0d2a020c09d0081081649c82211091041e102810703362eca083c2050afa081408384511999041e10285bb020e2d241cb8cb107ca19a4432885907b2336c1ea8c09154a298466243d9a6ce08121eac739102633621cbc1a30409004e0098396852b004c14a418f8026063a001c013000500ce0098032879b004c1e643cf802612521e1c01328310efe0098e5e8013004c00443bd802650f21d9c0130ee90ec600994288757004ca4843a7802650ba1ccc01327790e3e0098eea8713004c6fc438380263be21b6c0131a010d8e0098bfc86c3004c5d2435d8026324a1abc01309f10d4e0098d788697004c6b1434780262e2219dc01310450ce60098824864f004c2b643238026317a190c01316a50c260098ca0860f004c67c4303802633ba180c01319c90bee0098d0a85f3004c68642eb802630ea173c0131a8d0b8e0098be685b7004c5bf42d9802634aa167c0131ad90ace0098d6e8527004c6b8428f80262f5a146c013162d0a160098be084bf004c5df425d80262ec212dc013179909360098bee8493004c69a42458026348a11dc0131a3108e60098d32846f004c60342298026330a106c0131995081e0098cae840b004c66941f9802633520fbc01319ad07d60098c1083bf004c62241d180262e5a0e5c013183907260098c428387004c59641c180262d820dcc013171506c60098b6c832f004c5bb419380262d1a0c8c0131901062e0098b3a830f004c6444183802632420bdc01318d905e60098b8682eb))) (q (ReplayFast.packedGroup 6 0x41c95d8b6a820f0da407dc2a5005903ce0cd81b0819318dc18140259292009433f867d019100de04d8040804b2504859803701e6213401284a903b501ce6d2828e806f0d0c01b806f80e64ff448287fb229900de4268025095203cc1a1807301f600c403793fd083200da07dc343033604da01bc75300810096426834300e6499c89e8841026e4ff4314816501f600dc0cd84a1013600cc02082bf004a1d3c1d68873031a0a6a079c84d0686118c314825081e31c641458030818315541114097a22a1fa488c406f818208ea026c3bb078a072a01ac04d061100c60198035049200c40b9804100de0acc0ca85a902560d1c17d87910772047c1f0870106360d72048c261054a076473b406f8062080a01ac031006606640b94031808200c401982fb006a07e49dc812b245e05ba01ac03305f600d40378033058e0dac08d83eb0bb64174435897301221e343c882b306f61f5c04b856301e605c2048d3df100100d61bd803480df4ee4095403580660bec1b583c902360fac163817f08364e749df839d073e0d741c78ff50256191c85c9171262a0a7c0ef8ae30d2a01ba018c0410066038c17d803101220f8401992bb056619a4433923b114a22ec01a82a505560d7430381de806b046c1b483e1006600d4207835d06fe20d2048c03305f6046c071836907c204ac82e88672476229445d8091081e0dfc1dc83b70f7a0cac08b807b0566073405281f326ea20a4143838e812300cc07180910556077a048c03301c60bec095829d02360da41f08033054a0d7462e821d01be01bc70086ed035a0e049ba82b280df176c0b8844700fe4f6c05b80ff0ac604b2018c03301c607e417d804100de1ff40188091067500c61b4803301fe040c1a385c725760e6c15981df00625024150878d06b60d72048c97725da00cc0fc83b5059a046c1b483e10122214445188bd02a60cac0f69464812300cc0fc83b5059a0da444c898505e6190404892bb056502461b494090f1e1d9a037c03301c607e41da82fb059a046c1b483e102be04ac12985db20ba0244432886724760acc44c882f114a22ec195946500de07b49ed406f806603fc08181170b8e4f441cd8765172a077a020c04100de0b74004406f820e074c0ba804106d6091c0cc824d038e074c0ba8183039e05e41678137111a219c452899d200a1e340a580f10dda0dec037417983a605d40c181cf033209341f5819f02f2071c1e4823106f618e40a585db2a0e54e41659040838f074c0ba811b04fd02ee0198410808300cc02082cf0a9a02ec029824c817702ec11c8195049a071c12081c91175090611880c52566060a0e4c1d302ea08e41f0823106d21e8c0f9824d02360eec3ed888b2566211c0c18295039e43ec85b838b04f21bb431041c7832a09340e4823104720eec0e9817506d20f8401982ab081e22ec95988470306073c10b8241038d010611882390776074c0ba8369006615341398195049a00b414e829505561c4402081c884e7074c0ba811f046208e41dd80330a9a0f840d2863f0f1a0c6c93c81828483060c0e981752476222c13b8da504f202cc4fd82ce846b257c44283c50fda247411a41d38066074c89a81990a99074e0e98033048200242a64241849a074c11881070f6e0b3c2ec8273044e067c0c1824102f1074e01983db03a6089c2e941d38462052c0cc819f049a05e40e9810190ca2164080937c83a7074ca198945059d09fe0cc824c84e700cc1ed4263857249ea12bc05305b109461ee82c104fe0b147ea42298e5643c2113c1a301bb0af406e417d86e209720b7c19f068d03ce03f80b681bb05bc004408384ba064c11481f701062a92063c1df0392203c0924035a4e2200c1ad858f05661e34016837f07720edc979834703be00d417d402184920084159835305620dcc06e8173005a0edc0ef8397018d037604d8352818f0d4c1ae80c70197026c0b940c784920f8c01082b306a60ac41b9802d0cd204741bf8867114a20d41ed82fa8043104401080ad83e60b22010c22700fe05c403c824906e6014c1a9881707060ac40d280ad004203bc05280f280430924029835308220d7440b8383044e01fc0b881a5015a0d2c22b812b0562032c40680c701ba00840fc83d304a20414809917702fa12ec25f925f22e645f43849156804309240298173102e04ac15880210f6e0bea113c22704920d4c208881702560ac4029817307fe0d7412485e307b6288c26a829905f60e3c1c9839f00423e540fc80e726ea24ec2cb4227882209241a982b106e6089c16480f2844f09240ef83b706a60ac41b9809b02e65194460887f1176222c01682b307ca089c0b8807f0d0e0844208825186a609241c788170f6e04aa113c4ad26560a4447386ed075e0d72101c05302e506fe4098b72824f049c0bd83f102b5049e1f383e30251030e345869101a9028e085836f04750266a2e875481271b3c43a813480a7030c019809b019e066400186f50132049c051823105f607e402983a9059a0ed41298195068e057408181bf069602742db809310ae216c10186e503be228417e889b06ba02e4131830b0a161e7419587650ec604541ce8226837f034c17b835d04a2077a093c1990132033c37a809b069a0ea41d540a38332026406180330a4a0ea40518033019e066404c8525032a1bd41d483ab022e) (q (ReplayFast.packedGroup 6 0x1c44144408f8e3207cc01980390a9a021c98484d5013604dc1df808f015302a439e82288153433c39190ca811f07cc010c719006600e42a680872612135404d83bf026e0a547fa8021216e20741ea408780de1c6401980390a9a02b43e487c30cda021c95987b70532264c14a839d109e023c0f98021103a0f548bf87e922fa22d406b408f8e3200cc01c80210e3200cc01c854d010e4acc16480ad13e60a544c982990f6e20740548218810f1c6401980390a9a3ae4085812100721c6403780330a9a026c1bb8087077e008440e808f21620a5483180c787aa42da047c0390e3200cc0378021103a0ddc09080ad013627cc0e586b1055a023a056c06f021e1c6404d8033007204240638021103a02b4043810104b6046c09080bb0e76431a090c0390e3200cc2a681f3020d02b601c871900661534959899307aa02b48bd873b22ed043e063810b80720df403741098e3200cc01c854d052a0ac415690b1039502a601c881d0d621abc0e582450152029a080c03900660c0440e82fa817704dc1df90ca811f04dc1df90cc80df00e438c80330a9a3ae40808039011e207403781cb0e320ab4358803301760b241ea906322fa27cc9ea816882031c6401980390a9a01bc0808107a4f20b22080c0390e32026c047881d04b600cc2a684d505b24c241808121074e0402037c719006600e42a6808f103a01bc93c817a80df1c6401c809b011e2074037825a8203135409b90c50e564372037c26103e600cc2a68eb90602046c1d38295218a0f540379170818f1c64019803907b502ee38c80390175023e38c8033004200e604787190072031a002c00507de139a063c24b001100e604783fb00060aec01c408f8e32041c047848d0011023e38c808f06f60022047c107033e023c06383cb13de106c0808128818f041c38c8033033e023c08480c6811f026c019880f011e0bec0b9834706ba48bc1fb86ab03f10426156819f013600cc09582f902ae06e4358811b06d616e486291b50c0a4c548ea81f70f063d0a083c00306f60aec0c881f3020e0dec1e482bb03e60b4c076810910921e0c138831305da02d2084c2d306f60f243c1827127ba07c2083d00d011e063c083408f813600cc40782fb011e05ca083c7190066031c09582f90d620dac32c918b0e5252648c64101854e1c6400483c904c2026c1cf83a107460fd41fd837b0202203c17c818f02ae104c97f834902360dac86241018e3200241fd837b07ea0a9c130809b00660bec1c7812b02e61bbc19a82b3108e104c97f40398bd220241168eb906f61aac01c915101da10940f840fb8d9e04d406a94d281f3066c029819b013608f402040df902601ec1b9812f05561adc06f4019825609240ef834b07ce0062072c3772a4d01fe03f802681bb04ec75640c987ae407c25c9020816b12940d4802681470f4c22c4073910a2164072402780e6028c11d802710c6347a013c0730146009c0968d1c804f01cc05180c9178e0fcc11d802708a2345a013c531016a009c2dc80a300e608ec1ec953701fe054c65440c9814601cc0cd823a80e7068c05a80270202042c019817128a2215c91d80f901ba032431c82e7033201ca06ec0f90202042c05a8027006605c4a288857247603740cc87b702120a3c44682e681f3040408580b5004e00cc0b8945110ae48ec2dc80f9058e043c07d80c907ea0de40cc80dd29360a3c5d183952a6e50cca1882e681f700cc0b8810f0202042c05a802728a2215c91d905d01f5040607c8719016a009c1e48081058e06640648031051e046c1f58101021e176c1bd81e90d5504069dc80f881f7066414740f9806605c402080f9101e043a07cc123051e03e406483eb023602d4013803302e216e41fd829905ce54dc03985d90216219ca9c83c90d560dec45280ff0f06064418a82cb106903e605a8027006605c42dc8123051e010406e810907de203c08787b705ce54dc3348101021502d60d080a3033e08ea051c0b5014603e4228816481f3218c05140df92260e1410740b5825a028c22880df0146066c4098bda814700cc0b880f9021e207402080a325760b9a051c0f9021e028c93c8108814700cc0b883bb01f2043c40e80410146032408f80b5051e03e4087863f006605c440e80410f1a0eec05180c907c20c6a05ac03302e20eec07c810f103a010405181070191028e20587b7226a44cc05a82e7051e042405180fa81f300cc0de40df9026037c096817081bf068401383f30ffa205c409816f03e60ee41b9840b214e03e46a58669005a2194152885918f616ec2be80df071a052c6a187710e4a14a20b7c37302de0edc155802d025a352a0b7c12d185905960b280270342043a0b2c165025a35620b2c10f02ca068c68f41659a9a043c31185b9021e0f942ec811d2a6e54e465f80ff02a716ec2be82b682971644a9e412d85aa00ca079c37306e2081a013c0f3162604b45b881b102962dcc2f0802716b6054c0b28b6f20e6001493882a1166d05960968b710362009c5ad82af05522c9c1418b368297054c0a58b5b02ca205c5b7416581e62c4c0968b71036241cc155800482a706c40a981a316b5054e0798b13025a2dc40d884f3168a0ed41b7802d04fa2daa096c12d16b6052e0d181b0825b06fc0d8812d0f6a0322096c1bf103a2dbc3f3924701e62c4c0d88929166e) (ReplayFast.packedGroup 6 0x1f240218fab1f6e3ed40838fa7004a217c3ac86410c8a11ac3548029005e114404380ef0e86136c7d985e30cc61ffc28987931ec2252c17881aa8087059401391b710be00bc2288087040a134a017c07101dd009629885372a1a3dca00fc01f1f56053c8df401f828a05947d4400180023dfc00f90a300ee051c888401f80023dfc03b911102a24424017801f221a00948898077222214cc076402f803e44340129113109a43d433580011efe016403b911101ce442c02f8026803f01dc88880011efe039c88589df1ca201d4028814d02a241b4884801f1ffa12ec017401f81ea010c214801f01124dcc065910e805f00047bf80772222039c885802700a200bc0cd88eb24d60642073c025222600047bf80772222042c247910d02a244243e1911b123614cc073410b80023dfc03b911102ca0142076c7c3223500960008f7f00ee444401281512211009600080770d06009482a405f81ce060a000c0ed00021244886849d2226197c09d80772222017c073c12111b50006000910a80bf04ec0bc80ec800304ec02880ed0002038407390431ffa12ec02f84572219017e02f810b02e904ee2988000824323fc0c640ed80ee4444076910d028a0142076c05100ee44444ef8e51020e044c88581a7222501de2bf8077222603b47bf812100a103b603b911300a205bc0a4910b278a443203bc0ed1efe127c03b910d0f9a44240288123221614649a5906d0282428a076c0ed00a1042e96f819a81db01dc886814b0b02021c03b910d012f1a540a5407780a2247c8518493012e01dc2bb8df0812f3dfc0b8813f221614648364077923e428c3e687c10f8e442488d9119010e0084192875901da445c3a1809700620d6403b883c81db008433187ff0f2a25344bc83730671032e19f9372817f1f1c13840a7839e01fc7b840698fa204ec722404b8f8e0e741384045808a012c13782692181012e81d826b207d011685b90cf04ea40f201dc1b9154a0492003c2c307960dec05f828b0d56059c1ce839f1d82068c0cf80f101da001c146803b1322029c96580e7021500ee12f8ae306d61b1402287b100fe1e0c29587d301fe0b941df8fee800f02fc07682c30d560dec1ce8ec1000e1b1401d80458d2a055201dc37b017e0b0c355819f07960e7c57180ed0516001c0d180f107be0e7418c81670f62011417c83210bb600ec065804b01fe0954a9c830f077e0b943e9403b85861aac36280ed06f60e74760803a808b0dec05f82c30d560f2c1cf80ed0516001c362839d1d82059c022803b81c200ec042806b00d205563ec87d703521d4a034c74309d1011657187b10196012c12a830f0fb23fd4022404b80960ca44808068800f068c1e5839f15c60a2c16190031322029c965800701ce0554022c1eb00fe01141b581071f7d055618381eb00fe011425c81071fc904e69ba803c8217097c1b0807f251503b62b183cb05861aac0d180f1033e0f7c1ce837b02ce0a2c10f87830ae60c541df80ff01da4df442d885300fe0552076c28d06420b6c1b5950e81970c540378773026e0b949bc81ae817b047c71940ad8066032c0184013878e0f1406640038026021c2d48087058e0fe4001407b805a0db2039c361005a061a009c087058e00cc03981f3015a0afc001829d00f60f540ad83010272045c1d381ad002603fc9be88572476228482e900504ae096a009c783017a366416c807f0026047ca0e900480f7021c163803300e607cc056804d057e000c40982f902520d9c09c81170b720c4406f88bd117e21644af885329ba4df404680ff03ba02f403f8293023e054c0ac4073800604e404382c7034a000c04382c700660afc2e98117024e0ddc0f980ad009a0a7403980fd035901ce2dc8033102601ec094821706e6037c3c1840f117a2164039937d011a03fc79a8574815b021c15f82c70042000c01981f30062174c0568195068e03f400c40ad8066021c16380e306e600cc0b98003010e0afc01080310ba604ac1ae81f303be085c1698377058e038c1db829d01da0f4ca32802d11760acc91d889326ea1eac59c86ed015a02cc13640ed806605cc0018087057e008401885d302560d740f981df042e0ddc16380e307c60edc14e834728ea103c1a588bb117a48ec4498885167250cc37682750ffe02cc08a84e9105621240859365232206d407695010f7644020d6c1cb048a0e440bd41a98eb60b820d0d17922ea050c8b9419b88c60d5a0c8c4630861063623183268307118c229417988c611320bac463089d009e240802682e311f4013416f88f6009a0b2c487004d054e2b48026829f11d4013414b88e2009a0a4c46f004d051623680268287119c013412388ca009a090c489004d044e242802680570fac01540e585a60392049c5e30125043e0f9837482170edc1194017802e044a084c0630dd5041e23c802681af4aec06b410185560a941b140d78c6e021a056c6471b4102a63ce889e810f0084020406f810e01bc0a7408f844202d2007c00f002e0212043c14f1402050c0a38f6280d301a4255802680df05040a481451ed500e625f8ece80431c6401980390a9a023c083806f0e3200cc01c80870a9a00843fd87c32612135404d8137077e02a2010c719006600e42a680872612135404d8137077e0084054408f811e1c640f98033007215340439309080a)))) (q (q (ReplayFast.packedGroup 6 0xa940168293001e1eac00d86830d2a01fc1098211036a073400e81a500fa232c08780c0803b0ddc3e480c10cee00d200dc7ab0bc603d400182810ea60d3c3aa86a90052006c1bb81f7003a00242e3809f0a0a155c2b983331f0d006e001834f0a7d004e00f8fad02964702007c00d034a021c380900d001e00bc006800300260efc09b8037018d004e0b080870006004c51385cb0036187c02040138bc6021c380900d001e00bc00185730aae171c282801310de019a007c087001a0694007878106f9003e00880a300ba01fc0528701201a0e9c001800f0c123e5c04883d4801f000c1a08011014602bc02e807f014a0584380900d001a10241d3800f0156021422382f500d613a449e839b01fe013c01c878702d2515c12182fe809f003414294e3025d010625685e301f500de008804d001a00cc027881303820184094822f052500d600180b8805f1c0402a4013804e0c3401284d302ca51c2008c0770066038c09580f5006a07e4043802f006e010400180130e0e043400880ca80831eac2f1800d006605cc2ed819d117648ec0c28115292d004e0198012806f00cc01a81f901c60dbc043800d02e6000c1598093045603a405c8036806b01dc01a88cb001100d600680da805f00340d24019812a07940d0400d803203e402c800d0ac606641d3802f02f60c040ad81cf0ae60b64802811f0afe22a403f941a805f066400c83a702fe02b40ca8009078e00342b1805901f2028c40981290ae615fc188807f017a0a4a006c199006a0d7c02c801902fe02b4051802f0116056c006896f114a401412b400d80b2022c0ad801902fe02b4051800d013601040018783019e014c16c94ef01fa1bb43a88e01125a14547c3408b80b200d4017801902fe02b4051819500120f1c1af800d01f2000c40981290f060a9418888bd1182216443f937d0a0203fc046852b0312026c00c80f9000603bc03c8dd7042245e48bb9059079e044c248917480c3056c1b482f8806b00d402c800d0136010400c800300a603740734035833200641d3809b008203e400c8ff501861a540cc805902c600bc8c39185028a059408391831f2e069c8c0402f803205fc05680f9031e204c1ea400d801a066407c809b0082000c0d9812700320ef4032803502fe02b40ca80090b720f1c0ae87db005e05ec180820702b652a41668267119e0b64423801902fe02b40ca80090b7200340cc83bd0136010403280f9006a049c0178301040e168c0da817b0fb60f1c0ae94a904ca0f541be800320b603844c5402f80660a940178296806b026c020800d032a002400c817f015a03e40018199077a0df40d981270192040c00e908107aa005c9d0400d81f2066402a8019077a026c001837d235e003401a808b1e060f3c754403581f2015400c817f015a065400485b900c200d41c486e501d503de8a580f68203212482f84e88133414c04c40f5876600641d540d58a0a04d40d79343276e035434f855081db51343aa40e7869e055206fc19903a103360cf8008819707041558001036e032a050c0e90d7102761918297025206649178360804304a44e78322803300840cc8018806f077c150835c803300dc050809d025a065400480df003100de07e80368143027401b812d0492065407c80fd039605ec004829f0359027601b80e90006028415181ae805f040c04e8859117a067400982a5005d028600180cd01420964067803e819b202c10d8330819707e4064c1f71026081a012cf95000241540f28fa50f9a00947d640c1824a06dc0fb40919026024409440a38602204c17c4095a35646b40a191b081270ed40164089a1ce43a40a58f7680eb1f3413d40038c6e000a01cc3d700720322013c0272372471c0b88fac80bf0ddc3c194ba80ab04040bd829f039500ae16983fd01a20364383932103aa20ac28a81050146025419b817680270a941ae40098066004c0668009010e108408b402188023a3404340138042010400983211d220024096811680270c7403b801300120692009c00901f2062c3f381170abe18fc06b86ed0f1a0b6c08f8132801300240c582bd010d002602a819300660d1c0048013019a1f6c03a832100560664146402b859a085c1f4815f0056531c16d886501ae41740dc405580061aac1bd8199051a0f24004807506420e741fd81b9010e017c82e8867114a21940018055044a060416d4055819a085c0198347032e388435b829f0469006e04980c0801300240038086801301d40cc81930012062c00d81b906420a3402f905d213e07ba00dc0090316064c03a832101ae066416d80550519002600d81b90c0e002200dc075064203e414683eb00be064c1b282cd20ba219c452832b039a006c383808680ef00840184075810e01d41fa82c70d56064c14580cd06f2089c0c581b7053e003203ac3f5058e1aac1b8819280bf0c8408d828c80b316a40434051853e06dc000403b807604ba023c0ff27b5010e16b877304e100be4098128804b009400f80270c9211ac02181651b2a0144017804680a3010c0b28d95004e19240128051003d010e0138649004a007c75a804300a3253c005844714c2021c3a884dd02d9010e012801f0086011e228808701de13843a840439d6a009c324846b005f011c2344027804e05940838fa6804f3eac01391b6804b000400f86710f86) (q (ReplayFast.packedGroup 5 0x8400a801f00061d4c3488039023a000c00a87530d22008401b8039001a0e64019802302560be4040819f0056002201cc00d0006097c1458081038a037c028825c8047000c00a8e0100fe00dc010801f02a61d4c017800d004604dc7fa804500e202dc0018e010ea60d7c1b8830901c2001c1e486ab00960222011c003002a380403f801f02a61d4c3a8800d051602040cf80b700460dc404180e9041100de0108003002a380400f8153005e00341b0832302520474040807f052e0dc405b402180060054700801f02a600bc00683c300420d84094807f06d602da010c003002a1d4c017831d1fea003409b83c31c02007c0a9836b039e42e43e690bc803f000c3a986911c0200bc0068187003e0efc09b8ff506da029c0708044803f00bc0c38003051602040e2801785d601441064015805e1c6400686ed003e005401883bf002e0d7c1bd819f001202741cc802b00420b8c106922f06d9008600685d70042097c27383088043073c010402b801a055c0fb824f09cd008697494ee802f007c00a8003002e001c1e486ab073a00843488743008600f2010c71f00d1005e001802f002a418c00b83cb08360e7c02b80370ea9005e00a8003033e00bc83186ed007206ea00ac01f005e003400183f50516526c1bc8081033e002401080150232045403181090132008c01586950f820ec400b402b800606ea011c02f0066077c06f8363046e093c0024017800626040118103036e005a011c02f053e0a5a00bd06f20ee05447ae401587ea000ca4d837900421ea40cf8081051625acaa392e506a20054005801701de01bc0f380b080430e540f187b306a9007e0178003003e0fd4a4d83790f560e540f18355026225aa00fc6ed00461d0c00f82e900420dec0fd401f80461a740018033003e001c1bd86ab0dd221cc328833c803f008c376802b2296067c00f403782d2515c7cf402b80460b943a1823f0e3200c40cf8009078e388401186a90055008e37680030eaa1a443458037033e00e41e588d1074a0e7c35285a508360e1c9cd8022807339b400f403780061d5434881388043067c1688065003f0024017801f01be04940fa922f046d007e0048021052e0c24036801e804300340018051036e00841b0402f8e0203640eb800324920ff405092c680571d943f6895d12ca48ec41c9451003f00340fb830920ba097200ec29f22e1006e001803303f201440e140118022204c00883bb01ea003c006800302ae0dcc00d80d107fa021c06c8707039a098c09282ab081e00b445e88c10526216443f80d31dca00ec03f802b0182082a00dc087002200340ab8129018a230443f83bb06e6) (ReplayFast.packedGroup 4 0x400a8f731bae42dc1ea807302d6073c03d4015801a000c03f82010d2a02ea004c00305da4754a26803f00921f340474007800a00bc02a800d000600cc00480d701e6001c985807301ee00cc985800d0006000402d802d002d00260028011000f0014017800302f6072c10380f700a100169dc8003002a1d4c002800706f60f24355839d0f0609c2002c003002a38043a8801f00fe0074017800d000a03c4145819f120e0b94004809d003605f4a2a825c8037250c0fb830906d6073ca8382cb28b1001600e802f0066008c002835d02520a5c1f985db09ce0332002c003002a1d4c34881c50ea2007c700807f0d5200a4061802f006604f46e88005053e040413680e10049001600180150ea61a440e2801b0046007409282370bb6067c002401d800600543a9802f003e04540888ff50ea23804006802104be0d841b581cf003a008c032890705ca142c2b98771086a3e1a011c00d04ba00bc1b08003002a1d4c34881c500a2037a00ec02f001a0d84001800706f6007406f40218e32000c00f8115022200c400a87530d161d44017811b064600849ba819f000e04d400481f513420c1a010c003003e044417c80150ea61a2c3a88309019a1c6401886a9005200cca2888570a0a15cc91d8b390bc6544c05980a9265220ac06a401f806e))) (q (ReplayFast.packedGroup 3 0x54424800500aa000c000801103fa001c34a800d1f563ea4009812300ea14647d34015800a00bc02a8003000200440f281fd000e0024007837702d23e54006c005005e01540018001000e0024007837705a6003434a868b1be2551c00a87c70f76085400b839301c9005e0038005005e0024007837700aa000c00c4015862e25443174011800e00140178009001e0ddc0018055235e0004008893f1f4a212410091ad012e46ca008c079000e00140178009001e0ddc093800d034a00441e9825b02b60b640f085db023a011a004c007000a00bc02a8719001a000c06b85d30f0600c41df8137074e013486290d10012) (q (ReplayFast.packedGroup 2 0x401a80e900020014210800e800300140038009001e017c0038005005e0024007837700aa000c000800b001a03b47cf400d85da0ddc16986951cba009c05f87c1072610ba005c2ed1092003405a884300164a92006c3451c510006002802f00aa000c000801103fe07f400a800d1f5e0bbcaa3400d805e) (ReplayFast.packedGroup 0 0x637010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40631 : (runProg 6 (evenMask 217) (s40631,get4 s40631 0) p40631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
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
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h64 h72 h76 h80 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40631 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3237,Z6949,(R u1 Z4 1)⟩,⟨(R u20 Z1005 20),Z4352,(R Z7742 u104 104),(R u20 Z1005 20)⟩,⟨(R u93 Z1592 93),Z5430,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z6150,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3514,Z7227,(R u72 Z174 72)⟩,⟨Z1179,Z4519,Z1179,Z1179⟩,⟨Z1833,Z5554,Z1833,Z1833⟩,⟨Z2626,Z6404,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z460 12),Z3733,Z7495,(R u12 Z460 12)⟩,⟨Z1344,Z4719,Z1344,Z1344⟩,⟨(R Z2056 u8 8),Z5693,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2820,Z6560,Z2820,Z2820⟩⟩,⟨⟨(R Z745 u16 16),Z4123,Z7578,(R Z745 u16 16)⟩,⟨(R u29 Z1470 29),Z5179,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2285 124),Z5954,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z2987 124),Z6795,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3284 64),(R Z6984 u104 104),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z4403,(R Z7798 u104 104),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5462,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6210,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3572,Z7307,(R u72 Z285 72)⟩,⟨Z1203,Z4552,Z1203,Z1203⟩,⟨(R Z1865 u104 104),Z5593,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2714 113),Z6434,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z531,Z3773,(R Z7514 u104 104),Z531⟩,⟨Z1368,Z5089,Z1368,Z1368⟩,⟨(R u106 Z2181 106),Z5719,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2844,(R Z6606 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4171,Z7613,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1491 93),Z5224,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z5994,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3030 124),Z6813,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,Z7082,(R u65 Z65 65)⟩,⟨Z1125,Z4451,Z1125,Z1125⟩,⟨(R u106 Z1753 106),Z5498,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2531 49),Z6270,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3617,Z7328,(R (R Z325 u8 8) u39 39)⟩,⟨(R u72 Z1241 72),Z4604,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1943,Z5619,Z1943,Z1943⟩,⟨Z2762,Z6474,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z568 12),Z3843,Z7532,(R u12 Z568 12)⟩,⟨Z1393,Z5114,Z1393,Z1393⟩,⟨Z2212,Z5757,Z2212,Z2212⟩,⟨(R u64 Z2860 64),Z6676,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z928,Z4211,Z7653,Z928⟩,⟨(R u29 Z1507 29),Z5254,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z6032,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3086 124),Z6833,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,(R Z7145 u104 104),(R u1 Z103 1)⟩,⟨Z1148,Z4490,Z1148,Z1148⟩,⟨Z1815,Z5528,Z1815,Z1815⟩,⟨(R u49 Z2579 49),Z6368,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3671,Z7355,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1310,Z4691,Z1310,Z1310⟩,⟨(R u103 Z2022 103),Z5654,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2781,Z6514,Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3875,Z7550,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,Z5143,Z1414,Z1414⟩,⟨Z2241,Z5807,Z2241,Z2241⟩,⟨(R u113 Z2939 113),Z6752,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z988,Z4250,Z7694,Z988⟩,⟨(R u29 Z1554 29),Z5280,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),(R Z6072 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6860 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3260 u128 128),Z6953,(R u1 Z18 1)⟩,⟨(R u20 Z1009 20),Z4363,Z7751,(R u20 Z1009 20)⟩,⟨Z1604,Z5439,Z1604,Z1604⟩,⟨(R u49 Z2499 49),Z6182,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3533,Z7233,(R u65 Z226 65)⟩,⟨Z1184,Z4533,Z1184,Z1184⟩,⟨Z1837,Z5572,Z1837,Z1837⟩,⟨(R Z2649 u60 60),Z6410,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u106 Z495 106),Z3741,Z7501,(R u106 Z495 106)⟩,⟨Z1349,Z4732,Z1349,Z1349⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5698,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2827 103),(R Z6572 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 Z755 80),Z4143,Z7582,(R u80 Z755 80)⟩,⟨(R u29 Z1476 29),Z5185,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),Z5962,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u106 Z2991 106),Z6799,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨Z35,Z3318,(R Z7009 u104 104),Z35⟩,⟨Z1101,Z4415,(R Z7810 u104 104),Z1101⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5468,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6240,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3578,Z7311,(R u72 Z289 72)⟩,⟨Z1210,Z4565,Z1210,Z1210⟩,⟨(R Z1869 u104 104),Z5598,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2734,Z6450,Z2734,Z2734⟩⟩,⟨⟨Z554,Z3799,Z7518,Z554⟩,⟨Z1380,Z5093,Z1380,Z1380⟩,⟨(R u106 Z2185 106),Z5724,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u64 Z2848 64),(R Z6616 u104 104),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4176,Z7625,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),Z5233,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6002,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3034 124),Z6820,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3386,Z7086,(R u65 Z69 65)⟩,⟨Z1134,Z4456,Z1134,Z1134⟩,⟨Z1765,Z5504,Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z6349,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3632,Z7336,(R u72 Z332 72)⟩,⟨(R Z1249 u84 84),Z4614,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1967,Z5624,Z1967,Z1967⟩,⟨Z2769,Z6482,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z575 12),Z3850,Z7536,(R u12 Z575 12)⟩,⟨Z1400,Z5123,Z1400,Z1400⟩,⟨Z2224,Z5775,Z2224,Z2224⟩,⟨Z2879,Z6694,Z2879,Z2879⟩⟩,⟨⟨(R Z933 u84 84),Z4219,(R Z7661 u104 104),(R Z933 u84 84)⟩,⟨(R u93 Z1527 93),Z5259,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z6048,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3093 124),(R Z6840 u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,Z7181,(R u65 Z117 65)⟩,⟨Z1154,Z4496,Z1154,Z1154⟩,⟨Z1821,Z5533,Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6377,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z391 72),Z3689,(R Z7370 u104 104),(R u72 Z391 72)⟩,⟨Z1321,Z4695,Z1321,Z1321⟩,⟨(R (R u103 Z2026 103) u104 104),Z5661,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2785,Z6526,Z2785,Z2785⟩⟩,⟨⟨Z671,Z3880,Z7555,Z671⟩,⟨(R u12 Z1419 12),Z5148,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2251 12),Z5813,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z2969 u42 42) u60 60),(R Z6756 u104 104),(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨(R u20 Z993 20),Z4318,(R Z7706 u104 104),(R u20 Z993 20)⟩,⟨(R u29 Z1564 29),Z5299,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6084,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u64 Z3169 64),Z6869,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3267 64),Z6957,(R u65 Z22 65)⟩,⟨(R u20 Z1014 20),Z4368,(R Z7770 u104 104),(R u20 Z1014 20)⟩,⟨(R u80 Z1638 80),Z5449,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2505 49),Z6188,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z264,Z3540,Z7246,Z264⟩,⟨Z1195,Z4538,Z1195,Z1195⟩,⟨Z1848,Z5577,Z1848,Z1848⟩,⟨(R u124 Z2665 124),(R Z6418 u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u106 Z505 106),Z3760,Z7505,(R u106 Z505 106)⟩,⟨Z1354,Z5061,Z1354,Z1354⟩,⟨(R u106 Z2170 106),Z5704,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2831,Z6580,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z760 80),Z4148,Z7586,(R u80 Z760 80)⟩,⟨(R u29 Z1483 29),Z5192,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z5978,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z6803,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R Z7014 u104 104),(R u1 Z40 1)⟩,⟨Z1114,Z4425,Z7846,Z1114⟩,⟨(R Z1734 u42 42),Z5475,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2522,Z6252,Z2522,Z2522⟩⟩,⟨⟨Z298,Z3593,Z7316,Z298⟩,⟨(R u20 Z1219 20),Z4576,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z1906 109),Z5604,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,Z6458,Z2749,Z2749⟩⟩,⟨⟨Z558,Z3816,(R Z7523 u104 104),Z558⟩,⟨Z1384,Z5100,Z1384,Z1384⟩,⟨Z2189,Z5742,Z2189,Z2189⟩,⟨Z2852,Z6634,Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4186,Z7636,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1499 93),Z5242,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),Z6010,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3041,Z6824,Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z88,Z3433,Z7090,Z88⟩,⟨Z1139,Z4466,Z1139,Z1139⟩,⟨(R Z1788 u39 39),Z5512,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),Z6354,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3639,Z7340,(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1261 29),Z4620,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1973 u104 104),Z5642,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2773,Z6496,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z585 12),Z3855,(R Z7541 u104 104),(R u12 Z585 12)⟩,⟨Z1406,Z5129,Z1406,Z1406⟩,⟨Z2232,Z5781,Z2232,Z2232⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z6723 u104 104),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u20 Z943 20),Z4234,Z7668,(R u20 Z943 20)⟩,⟨(R u93 Z1531 93),Z5266,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z6054,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6845,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,Z7205,(R u65 Z127 65)⟩,⟨Z1160,Z4506,Z1160,Z1160⟩,⟨Z1825,Z5540,Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z6381,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z406,Z3716,Z7384,Z406⟩,⟨Z1327,Z4704,Z1327,Z1327⟩,⟨Z2041,Z5668,Z2041,Z2041⟩,⟨Z2805,(R Z6540 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R Z694 u16 16),Z3884,Z7567,(R Z694 u16 16)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5155,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u106 Z2270 106),Z5856,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u124 (R u106 Z2975 106) 124),Z6766,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R u20 Z997 20),Z4330,Z7715,(R u20 Z997 20)⟩,⟨(R u29 Z1568 29),Z5305,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2443 64),Z6116,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3202,Z6878,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3274 64),Z6966,(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z4378,Z7779,(R u93 Z1070 93)⟩,⟨(R u80 Z1649 80),Z5454,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2509 113),Z6198,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3564,(R Z7257 u104 104),(R u72 Z275 72)⟩,⟨Z1199,Z4547,Z1199,Z1199⟩,⟨Z1858,Z5583,Z1858,Z1858⟩,⟨Z2681,Z6426,Z2681,Z2681⟩⟩,⟨⟨(R u12 Z516 12),Z3765,Z7509,(R u12 Z516 12)⟩,⟨Z1358,Z5069,Z1358,Z1358⟩,⟨(R u106 Z2177 106),Z5712,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2840,Z6592,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4155,(R Z7605 u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1487 93),Z5218,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z5986,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3025,Z6808,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,Z7054,(R u1 Z45 1)⟩,⟨Z1119,Z4432,Z1119,Z1119⟩,⟨(R u106 Z1749 106),Z5480,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2527 49),(R Z6262 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3613,Z7321,(R Z321 u8 8)⟩,⟨Z1231,Z4588,Z1231,Z1231⟩,⟨Z1936,Z5612,Z1936,Z1936⟩,⟨Z2755,Z6466,Z2755,Z2755⟩⟩,⟨⟨(R Z562 u76 76),Z3823,Z7527,(R Z562 u76 76)⟩,⟨Z1389,Z5106,Z1389,Z1389⟩,⟨Z2206,Z5748,Z2206,Z2206⟩,⟨Z2856,Z6656,Z2856,Z2856⟩⟩,⟨⟨(R u20 Z895 20),Z4202,Z7645,(R u20 Z895 20)⟩,⟨(R u29 Z1503 29),Z5247,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2339 45),Z6018,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3051,Z6829,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3452,Z7095,(R u1 Z92 1)⟩,⟨Z1144,Z4471,Z1144,Z1144⟩,⟨(R u103 Z1797 103),Z5520,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2575,Z6360,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z346 103),Z3645,Z7347,(R u103 Z346 103)⟩,⟨(R u93 Z1293 93),Z4680,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2015 103),Z5648,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2777,(R Z6504 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3866,Z7546,(R (R u12 Z590 12) u16 16)⟩,⟨Z1410,Z5137,Z1410,Z1410⟩,⟨Z2237,Z5788,Z2237,Z2237⟩,⟨(R u49 Z2895 49),Z6742,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z983 u84 84),Z4240,(R Z7689 u104 104),(R Z983 u84 84)⟩,⟨(R u93 Z1535 93),Z5273,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z6064,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6853,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3506,Z7209,Z141⟩,⟨Z1170,Z4511,Z1170,Z1170⟩,⟨Z1829,Z5547,Z1829,Z1829⟩,⟨(R u113 Z2614 113),Z6388,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3724,Z7491,(R u65 Z446 65)⟩,⟨Z1333,Z4714,Z1333,Z1333⟩,⟨(R (R Z2052 u8 8) u39 39),Z5675,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2816 103),Z6550,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 Z709 80),Z3889,Z7571,(R u80 Z709 80)⟩,⟨(R u124 Z1446 124),Z5161,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2276 124),Z5864,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z2983 124),Z6774,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u20 Z1001 20),Z4347,Z7734,(R u20 Z1001 20)⟩,⟨(R u93 Z1582 93),Z5312,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2474 80),Z6130,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3208 u128 128),Z6921,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3255,Z6950,(R u1 Z6 1)⟩,⟨(R u20 Z1006 20),Z4354,(R Z7743 u104 104),(R u20 Z1006 20)⟩,⟨(R u93 Z1593 93),Z5432,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),Z6152,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3527,Z7229,(R u72 Z180 72)⟩,⟨Z1180,Z4520,Z1180,Z1180⟩,⟨Z1834,Z5555,Z1834,Z1834⟩,⟨Z2628,Z6406,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z471 12),Z3735,Z7496,(R u12 Z471 12)⟩,⟨Z1345,Z4720,Z1345,Z1345⟩,⟨Z2083,Z5694,Z2083,Z2083⟩,⟨(R u103 Z2821 103),Z6562,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z746 u16 16),Z4130,Z7579,(R Z746 u16 16)⟩,⟨(R u29 Z1473 29),Z5181,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z5956,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u106 Z2988 106) 124),Z6796,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R Z3285 u60 60) 64),Z6987,(R u65 Z31 65)⟩,⟨Z1091,Z4404,(R Z7800 u104 104),Z1091⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5463,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6214,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3574,Z7308,(R u72 Z286 72)⟩,⟨Z1205,Z4553,Z1205,Z1205⟩,⟨(R Z1866 u104 104),Z5594,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2719 113),Z6436,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z538,Z3793,Z7515,Z538⟩,⟨Z1369,Z5090,Z1369,Z1369⟩,⟨(R u106 Z2182 106),Z5720,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u64 Z2845 64),(R Z6608 u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4172,Z7615,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1492 93),Z5225,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z5996,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3031 124),Z6815,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,Z7083,(R u65 Z66 65)⟩,⟨Z1128,Z4452,Z1128,Z1128⟩,⟨(R u106 Z1755 106),Z5499,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2532 49),Z6278,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3618,Z7330,(R u72 Z328 72)⟩,⟨Z1242,Z4605,Z1242,Z1242⟩,⟨Z1945,Z5620,Z1945,Z1945⟩,⟨Z2763,Z6476,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z569 12),Z3845,Z7533,(R u12 Z569 12)⟩,⟨Z1394,Z5116,Z1394,Z1394⟩,⟨Z2214,Z5759,Z2214,Z2214⟩,⟨Z2867,Z6682,Z2867,Z2867⟩⟩,⟨⟨(R Z930 u84 84),Z4212,Z7655,(R Z930 u84 84)⟩,⟨(R u29 Z1508 29),Z5256,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6034,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u124 Z3087 124),Z6834,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,Z7165,(R u1 Z104 1)⟩,⟨Z1149,Z4492,Z1149,Z1149⟩,⟨Z1818,Z5530,Z1818,Z1818⟩,⟨(R u49 Z2586 49),(R Z6370 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z385 72),Z3672,Z7357,(R u72 Z385 72)⟩,⟨Z1311,Z4692,Z1311,Z1311⟩,⟨(R u103 Z2023 103),Z5657,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2782,Z6516,Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3877,Z7552,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1415 20),Z5144,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2242,Z5809,Z2242,Z2242⟩,⟨Z2942,Z6753,Z2942,Z2942⟩⟩,⟨⟨(R u20 Z990 20),Z4251,Z7699,(R u20 Z990 20)⟩,⟨(R u29 Z1555 29),Z5283,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6078,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6863,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3261 u128 128),Z6954,(R u65 Z19 65)⟩,⟨(R u20 Z1010 20),Z4364,Z7761,(R u20 Z1010 20)⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨(R u49 Z2500 49),Z6184,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z244,Z3536,Z7235,Z244⟩,⟨Z1187,Z4534,Z1187,Z1187⟩,⟨Z1838,Z5573,Z1838,Z1838⟩,⟨(R u124 Z2659 124),Z6412,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z502,Z3756,Z7502,Z502⟩,⟨Z1350,Z5058,Z1350,Z1350⟩,⟨(R u109 Z2121 109),Z5700,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2828,Z6574,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z756 80),Z4144,Z7583,(R u80 Z756 80)⟩,⟨(R u29 Z1477 29),Z5186,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z5966,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u106 Z2992 106),Z6800,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,(R Z7010 u104 104),(R u1 Z36 1)⟩,⟨Z1107,Z4418,Z7825,Z1107⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5469,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6242,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z290,Z3579,(R Z7312 u104 104),Z290⟩,⟨(R u20 Z1212 20),Z4568,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z1870 u104 104),Z5599,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2742,Z6452,Z2742,Z2742⟩⟩,⟨⟨Z555,Z3800,Z7519,Z555⟩,⟨Z1381,Z5096,Z1381,Z1381⟩,⟨(R u106 Z2186 106),Z5738,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u64 Z2849 64),(R Z6620 u104 104),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4182,Z7633,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1496 93),Z5234,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6004,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3035 124),(R Z6821 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3388,(R Z7087 u104 104),(R u65 Z70 65)⟩,⟨Z1136,Z4462,Z1136,Z1136⟩,⟨Z1774,Z5505,Z1774,Z1774⟩,⟨(R u113 Z2552 113),Z6350,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3633,Z7337,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1254,Z4616,Z1254,Z1254⟩,⟨Z1969,Z5638,Z1969,Z1969⟩,⟨Z2770,Z6486,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z579 12),Z3852,Z7537,(R u12 Z579 12)⟩,⟨Z1401,Z5125,Z1401,Z1401⟩,⟨Z2225,Z5777,Z2225,Z2225⟩,⟨(R (R Z2887 u104 104) u128 128),Z6717,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z934,Z4230,(R Z7662 u104 104),Z934⟩,⟨(R u93 Z1528 93),Z5262,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z6049,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3094 124),Z6841,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,Z7202,(R u65 Z118 65)⟩,⟨Z1155,Z4498,Z1155,Z1155⟩,⟨Z1822,Z5536,Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6378,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3690,(R Z7371 u104 104),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1322,Z4696,Z1322,Z1322⟩,⟨(R (R u103 Z2027 103) u104 104),Z5662,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2786,Z6534,Z2786,Z2786⟩⟩,⟨⟨Z688,Z3881,Z7557,Z688⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5151,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u12 Z2260 12),Z5816,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z2970 u42 42) u60 60),Z6757,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u20 Z994 20),Z4326,(R Z7707 u104 104),(R u20 Z994 20)⟩,⟨(R u29 Z1565 29),Z5301,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6092,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u64 Z3172 64),Z6871,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3268 64),Z6959,(R u65 Z23 65)⟩,⟨(R u20 Z1015 20),Z4370,(R Z7771 u104 104),(R u20 Z1015 20)⟩,⟨(R u80 Z1640 80),Z5450,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2506 113),Z6190,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3542,Z7248,Z267⟩,⟨Z1196,Z4539,Z1196,Z1196⟩,⟨Z1852,Z5579,Z1852,Z1852⟩,⟨(R u124 Z2668 124),(R Z6420 u104 104),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z506 u76 76),Z3762,Z7506,(R Z506 u76 76)⟩,⟨Z1355,Z5063,Z1355,Z1355⟩,⟨(R u106 Z2171 106),Z5707,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u103 Z2832 103),Z6584,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z776,Z4149,Z7592,Z776⟩,⟨(R u93 Z1484 93),Z5209,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z5980,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3020 u60 60),Z6804,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,Z7029,(R u1 Z41 1)⟩,⟨Z1116,Z4426,Z1116,Z1116⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6254,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3594,Z7317,Z300⟩,⟨(R Z1225 u8 8),Z4582,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5606,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2750,Z6460,Z2750,Z2750⟩⟩,⟨⟨(R Z559 u76 76),Z3817,Z7524,(R Z559 u76 76)⟩,⟨Z1385,Z5101,Z1385,Z1385⟩,⟨Z2197,Z5743,Z2197,Z2197⟩,⟨Z2853,Z6636,Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4187,Z7637,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,Z5243,Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z6012,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3042,Z6825,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,Z7091,(R u1 Z89 1)⟩,⟨Z1140,Z4467,Z1140,Z1140⟩,⟨Z1789,Z5516,Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6356,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3641,Z7341,(R u103 Z342 103)⟩,⟨(R u93 Z1281 93),Z4675,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1974 u104 104),Z5643,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2774,Z6498,Z2774,Z2774⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3856,(R Z7542 u104 104),(R (R u12 Z586 12) u16 16)⟩,⟨Z1407,Z5133,Z1407,Z1407⟩,⟨Z2233,Z5782,Z2233,Z2233⟩,⟨(R (R Z2891 u104 104) u128 128),Z6726,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z962,Z4235,Z7673,Z962⟩,⟨(R u93 Z1532 93),Z5267,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),Z6056,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6848 u104 104),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,Z7206,(R u65 Z128 65)⟩,⟨Z1164,Z4507,Z1164,Z1164⟩,⟨Z1826,Z5541,Z1826,Z1826⟩,⟨(R u113 Z2605 113),Z6382,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3718,Z7390,(R u1 Z408 1)⟩,⟨Z1328,Z4706,Z1328,Z1328⟩,⟨Z2042,Z5670,Z2042,Z2042⟩,⟨(R Z2810 u39 39),Z6544,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z695 u16 16),Z3885,Z7568,(R Z695 u16 16)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5156,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z5858,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 Z2976 124),Z6767,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u20 Z998 20),Z4332,Z7718,(R u20 Z998 20)⟩,⟨(R u29 Z1569 29),Z5306,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2447 64),Z6120,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨(R Z3205 u128 128),Z6887,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3278 64),(R Z6974 u104 104),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4379,Z7789,(R u93 Z1076 93)⟩,⟨(R Z1654 u128 128),Z5458,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2510 113),(R Z6202 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3566,Z7259,(R u72 Z276 72)⟩,⟨Z1200,Z4548,Z1200,Z1200⟩,⟨Z1859,Z5586,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z6428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z518 12),Z3767,Z7510,(R u12 Z518 12)⟩,⟨Z1359,Z5071,Z1359,Z1359⟩,⟨(R u106 Z2178 106),Z5713,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2841,Z6596,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4156,(R Z7606 u104 104),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1488 93),Z5220,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z5988,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3026 124),(R Z6810 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,Z7055,(R u65 Z62 65)⟩,⟨Z1120,Z4446,Z1120,Z1120⟩,⟨Z1750,Z5494,Z1750,Z1750⟩,⟨(R u49 Z2528 49),(R Z6264 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3614,(R Z7324 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨(R u72 Z1235 72),Z4599,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1937,Z5613,Z1937,Z1937⟩,⟨Z2756,Z6468,Z2756,Z2756⟩⟩,⟨⟨(R Z563 u76 76),Z3824,Z7528,(R Z563 u76 76)⟩,⟨Z1390,Z5110,Z1390,Z1390⟩,⟨Z2209,Z5749,Z2209,Z2209⟩,⟨(R u64 Z2857 64),Z6658,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z908,Z4207,Z7647,Z908⟩,⟨(R u29 Z1504 29),Z5248,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6020,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u124 Z3080 124),Z6830,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3454,Z7096,(R u1 Z99 1)⟩,⟨Z1145,Z4472,Z1145,Z1145⟩,⟨(R u103 Z1798 103),Z5521,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2576 49),Z6362,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3647,Z7348,(R u72 Z380 72)⟩,⟨Z1304,Z4686,Z1304,Z1304⟩,⟨(R u103 Z2016 103),Z5649,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2778,Z6506,Z2778,Z2778⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3868,Z7547,(R (R u12 Z591 12) u16 16)⟩,⟨Z1411,Z5138,Z1411,Z1411⟩,⟨Z2238,Z5803,Z2238,Z2238⟩,⟨(R u113 Z2921 113),Z6748,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z984 u84 84),Z4246,Z7690,(R Z984 u84 84)⟩,⟨(R u93 Z1536 93),Z5275,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),Z6066,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6856 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3509,Z7215,(R u20 (R u12 Z149 12) 20)⟩,⟨Z1172,Z4512,Z1172,Z1172⟩,⟨Z1830,Z5549,Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z6394,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3725,Z7492,(R u65 Z447 65)⟩,⟨Z1335,Z4715,Z1335,Z1335⟩,⟨(R (R Z2053 u8 8) u39 39),Z5676,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2817,Z6552,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z710 80),Z3891,Z7572,(R u80 Z710 80)⟩,⟨(R u124 Z1452 124),Z5163,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u106 Z2279 106),Z5865,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u124 (R u106 Z2984 106) 124),Z6777,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u20 Z1002 20),Z4348,Z7735,(R u20 Z1002 20)⟩,⟨(R u93 Z1583 93),Z5422,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6132,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3209,Z6946,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3258 u128 128),(R Z6951 u104 104),(R u1 Z8 1)⟩,⟨(R u20 Z1007 20),Z4356,Z7748,(R u20 Z1007 20)⟩,⟨(R u93 Z1594 93),Z5434,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),Z6170,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3528,Z7231,(R (R Z191 u76 76) u84 84)⟩,⟨Z1181,Z4530,Z1181,Z1181⟩,⟨Z1835,Z5557,Z1835,Z1835⟩,⟨(R u20 Z2638 20),Z6408,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨Z491,Z3737,Z7497,Z491⟩,⟨Z1347,Z4730,Z1347,Z1347⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5696,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2822,Z6564,Z2822,Z2822⟩⟩,⟨⟨(R Z747 u16 16),Z4134,(R Z7580 u104 104),(R Z747 u16 16)⟩,⟨(R u29 Z1474 29),Z5182,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2298 45),Z5958,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2989 106),Z6797,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R Z3289 u60 60) 64),(R Z6993 u104 104),(R u65 Z32 65)⟩,⟨Z1095,Z4406,(R Z7803 u104 104),Z1095⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5464,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6218,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3575,Z7309,(R u72 Z287 72)⟩,⟨(R u20 Z1206 20),Z4554,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1867 u104 104),Z5596,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2720 113),Z6442,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z550,Z3794,Z7516,Z550⟩,⟨Z1370,Z5091,Z1370,Z1370⟩,⟨(R u106 Z2183 106),Z5721,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2846,(R Z6610 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4174,Z7618,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1493 93),Z5230,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z5998 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3032 124),Z6818,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3384,Z7084,(R u65 Z67 65)⟩,⟨Z1132,Z4454,Z1132,Z1132⟩,⟨(R u106 Z1756 106),Z5501,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2549 113),Z6282,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3619,Z7332,(R u72 Z329 72)⟩,⟨(R u72 Z1243 72),Z4606,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z1949,Z5621,Z1949,Z1949⟩,⟨Z2764,Z6478,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z573 12),Z3847,Z7534,(R u12 Z573 12)⟩,⟨Z1395,Z5117,Z1395,Z1395⟩,⟨Z2215,Z5760,Z2215,Z2215⟩,⟨Z2870,Z6684,Z2870,Z2870⟩⟩,⟨⟨(R Z931 u84 84),Z4215,Z7657,(R Z931 u84 84)⟩,⟨(R u29 Z1509 29),Z5257,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6038,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u124 Z3088 124),Z6836,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,Z7176,(R u65 Z115 65)⟩,⟨Z1151,Z4494,Z1151,Z1151⟩,⟨Z1819,Z5531,Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R Z6372 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3675,(R Z7362 u104 104),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1316,Z4693,Z1316,Z1316⟩,⟨(R (R u103 Z2024 103) u104 104),Z5658,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2783,Z6518,Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3878,Z7553,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1416 12),Z5146,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2247,Z5810,Z2247,Z2247⟩,⟨Z2946,Z6754,Z2946,Z2946⟩⟩,⟨⟨(R u20 Z991 20),Z4252,Z7702,(R u20 Z991 20)⟩,⟨(R u29 Z1556 29),Z5284,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),Z6080,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6864,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3263,Z6955,(R u65 Z20 65)⟩,⟨(R u20 Z1011 20),Z4366,Z7763,(R u20 Z1011 20)⟩,⟨(R u64 Z1624 64),Z5442,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2502 49),Z6186,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z247,Z3538,Z7236,Z247⟩,⟨Z1192,Z4535,Z1192,Z1192⟩,⟨Z1846,Z5575,Z1846,Z1846⟩,⟨Z2660,Z6414,Z2660,Z2660⟩⟩,⟨⟨(R u106 Z503 106),Z3758,Z7503,(R u106 Z503 106)⟩,⟨Z1352,Z5059,Z1352,Z1352⟩,⟨(R u109 Z2122 109),Z5701,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2829 103),Z6576,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z757 80),Z4146,Z7584,(R u80 Z757 80)⟩,⟨(R u29 Z1478 29),Z5188,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2312 45),Z5974,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,Z6801,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R Z7011 u104 104),(R u1 Z37 1)⟩,⟨Z1108,Z4419,Z7835,Z1108⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6246,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z291,Z3589,Z7313,Z291⟩,⟨(R u20 Z1214 20),Z4572,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5602,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2743,Z6454,Z2743,Z2743⟩⟩,⟨⟨Z556,Z3811,Z7520,Z556⟩,⟨Z1382,Z5097,Z1382,Z1382⟩,⟨(R u106 Z2187 106),Z5739,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2850,(R Z6624 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4183,Z7634,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1497 93),Z5236,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6006,Z2329,Z2329⟩,⟨Z3037,Z6822,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3390,Z7088,(R u65 Z71 65)⟩,⟨Z1137,Z4463,Z1137,Z1137⟩,⟨(R Z1786 u39 39),Z5508,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2553 113),Z6351,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3635,Z7338,(R u72 Z334 72)⟩,⟨(R u29 Z1255 29),Z4618,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1971 u104 104),Z5639,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2771,Z6488,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z580 12),Z3853,(R Z7539 u104 104),(R u12 Z580 12)⟩,⟨Z1402,Z5126,Z1402,Z1402⟩,⟨Z2229,Z5778,Z2229,Z2229⟩,⟨(R Z2888 u128 128),Z6718,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z936,Z4231,(R Z7664 u104 104),Z936⟩,⟨(R u93 Z1529 93),Z5263,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),Z6050,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3098 124),Z6842,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,Z7203,(R u65 Z125 65)⟩,⟨Z1156,Z4499,Z1156,Z1156⟩,⟨Z1823,Z5537,Z1823,Z1823⟩,⟨(R u113 Z2602 113),Z6379,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3691,(R Z7373 u104 104),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1323,Z4702,Z1323,Z1323⟩,⟨(R (R u103 Z2028 103) u104 104),Z5666,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2787,Z6536,Z2787,Z2787⟩⟩,⟨⟨(R Z692 u16 16),Z3882,Z7559,(R Z692 u16 16)⟩,⟨(R u20 Z1424 20),Z5152,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R Z2263 u42 42) u60 60),Z5853,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R (R Z2972 u42 42) u60 60),Z6759,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨(R u20 Z995 20),Z4327,(R Z7709 u104 104),(R u20 Z995 20)⟩,⟨(R u29 Z1566 29),Z5302,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z6106,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3183,Z6875,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3272 64),Z6960,(R u65 Z24 65)⟩,⟨Z1042,Z4375,Z7776,Z1042⟩,⟨(R u80 Z1644 80),Z5452,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2507 113),Z6191,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3547,(R Z7249 u104 104),(R Z268 u8 8)⟩,⟨Z1197,Z4540,Z1197,Z1197⟩,⟨Z1853,Z5580,Z1853,Z1853⟩,⟨(R u124 Z2671 124),Z6422,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z512,Z3763,Z7507,Z512⟩,⟨Z1356,Z5064,Z1356,Z1356⟩,⟨(R u106 Z2172 106),Z5708,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u103 Z2833 103),Z6586,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4151,Z7594,(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1485 93),Z5213,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z5982,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3021 u60 60),Z6806,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,Z7039,(R u1 Z42 1)⟩,⟨Z1117,Z4428,Z1117,Z1117⟩,⟨(R Z1736 u42 42),Z5477,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z314,Z3595,Z7318,Z314⟩,⟨Z1229,Z4583,Z1229,Z1229⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5607,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2752,(R Z6462 u104 104),Z2752,Z2752⟩⟩,⟨⟨(R Z560 u76 76),Z3818,Z7525,(R Z560 u76 76)⟩,⟨Z1386,Z5103,Z1386,Z1386⟩,⟨Z2198,Z5745,Z2198,Z2198⟩,⟨(R u64 Z2854 64),Z6638,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z883,Z4188,Z7638,Z883⟩,⟨(R u29 Z1501 29),Z5245,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z6014,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3043,Z6826,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3437,Z7092,(R u1 Z90 1)⟩,⟨Z1142,Z4468,Z1142,Z1142⟩,⟨(R Z1791 u39 39),Z5517,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2557 113),Z6357,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3642,(R Z7345 u104 104),(R u103 Z344 103)⟩,⟨(R u93 Z1286 93),Z4676,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z5645,Z1975,Z1975⟩,⟨Z2775,Z6500,Z2775,Z2775⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3857,(R Z7543 u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨Z1408,Z5134,Z1408,Z1408⟩,⟨Z2235,Z5784,Z2235,Z2235⟩,⟨(R (R Z2892 u104 104) u128 128),Z6734,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z979,Z4236,Z7680,Z979⟩,⟨(R u93 Z1533 93),Z5271,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z6058,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3102 124),Z6849,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3501,(R Z7207 u104 104),(R u65 Z129 65)⟩,⟨Z1167,Z4508,Z1167,Z1167⟩,⟨Z1827,Z5542,Z1827,Z1827⟩,⟨(R u113 Z2612 113),Z6384,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3719,Z7489,(R u65 Z434 65)⟩,⟨Z1329,Z4707,Z1329,Z1329⟩,⟨Z2044,Z5671,Z2044,Z2044⟩,⟨(R Z2813 u39 39),Z6546,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z696,Z3886,Z7569,Z696⟩,⟨Z1440,Z5159,Z1440,Z1440⟩,⟨Z2273,Z5859,Z2273,Z2273⟩,⟨(R u106 Z2978 106),Z6768,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u20 Z999 20),Z4334,Z7725,(R u20 Z999 20)⟩,⟨(R u93 Z1580 93),Z5308,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2452 64),Z6124,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3206 u128 128),Z6903,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3279 64),Z6977,(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z4399,Z7791,(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6204 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3568,(R Z7266 u104 104),(R u72 Z277 72)⟩,⟨Z1201,Z4550,Z1201,Z1201⟩,⟨Z1860,Z5588,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z6430,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3769,Z7512,(R u12 Z519 12)⟩,⟨Z1360,Z5072,Z1360,Z1360⟩,⟨(R u106 Z2179 106),Z5715,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u64 Z2842 64),(R Z6602 u104 104),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z813 80),Z4167,(R Z7607 u104 104),(R u80 Z813 80)⟩,⟨(R u93 Z1489 93),Z5221,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z5990,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3028 124),Z6811,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,Z7056,(R u65 Z63 65)⟩,⟨Z1121,Z4448,Z1121,Z1121⟩,⟨Z1751,Z5495,Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z6266,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3615,Z7325,(R (R Z323 u8 8) u39 39)⟩,⟨Z1236,Z4602,Z1236,Z1236⟩,⟨Z1938,Z5615,Z1938,Z1938⟩,⟨Z2757,Z6470,Z2757,Z2757⟩⟩,⟨⟨Z564,Z3830,Z7529,Z564⟩,⟨Z1391,Z5111,Z1391,Z1391⟩,⟨Z2210,Z5752,Z2210,Z2210⟩,⟨(R u64 Z2858 64),Z6660,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z926,Z4208,Z7649,Z926⟩,⟨(R u29 Z1505 29),Z5249,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z6022,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3081 124),(R Z6831 u104 104),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,Z7107,(R u1 Z100 1)⟩,⟨Z1146,Z4476,Z1146,Z1146⟩,⟨(R u103 Z1808 103),Z5526,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2577 49),Z6364,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3649,Z7349,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1307,Z4687,Z1307,Z1307⟩,⟨(R u103 Z2020 103),Z5652,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2779,Z6510,Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3873,Z7548,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1412,Z5139,Z1412,Z1412⟩,⟨Z2239,Z5805,Z2239,Z2239⟩,⟨(R u113 Z2933 113),Z6750,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z985 u84 84),Z4247,Z7691,(R Z985 u84 84)⟩,⟨Z1552,Z5276,Z1552,Z1552⟩,⟨(R u109 Z2409 109),Z6068,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6857 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3510,Z7216,(R u20 (R u12 Z155 12) 20)⟩,⟨Z1175,Z4516,Z1175,Z1175⟩,⟨Z1831,Z5550,Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z6396,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z3726,(R Z7493 u104 104),Z455⟩,⟨Z1336,Z4716,Z1336,Z1336⟩,⟨(R (R Z2054 u8 8) u39 39),Z5678,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2818,Z6554,Z2818,Z2818⟩⟩,⟨⟨Z722,Z3958,Z7573,Z722⟩,⟨(R (R Z1460 u76 76) u84 84),Z5164,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u124 (R u106 Z2280 106) 124),Z5868,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R u124 Z2985 124),Z6793,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u20 Z1003 20),Z4350,Z7736,(R u20 Z1003 20)⟩,⟨(R u93 Z1590 93),Z5426,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R Z6140 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,Z6947,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3259 u128 128),Z6952,(R u1 Z10 1)⟩,⟨(R u20 Z1008 20),Z4362,Z7749,(R u20 Z1008 20)⟩,⟨(R u93 Z1595 93),Z5438,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2498 49),Z6178,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3531,Z7232,(R u1 Z195 1)⟩,⟨Z1183,Z4531,Z1183,Z1183⟩,⟨Z1836,Z5558,Z1836,Z1836⟩,⟨(R u20 Z2647 20),Z6409,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u106 Z492 106),Z3739,Z7498,(R u106 Z492 106)⟩,⟨Z1348,Z4731,Z1348,Z1348⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5697,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2823 103),(R Z6570 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z748 u16 16),Z4142,Z7581,(R Z748 u16 16)⟩,⟨(R u29 Z1475 29),Z5183,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2300 45),Z5960,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2990,(R Z6798 u104 104),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R Z7001 u104 104),(R u65 Z34 65)⟩,⟨Z1096,Z4414,(R Z7808 u104 104),Z1096⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5467,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6238,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3577,Z7310,(R u72 Z288 72)⟩,⟨(R u20 Z1208 20),Z4556,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1868,Z5597,Z1868,Z1868⟩,⟨Z2731,Z6444,Z2731,Z2731⟩⟩,⟨⟨Z551,Z3795,Z7517,Z551⟩,⟨Z1374,Z5092,Z1374,Z1374⟩,⟨(R u106 Z2184 106),Z5723,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2847,(R Z6612 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4175,Z7620,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),Z5231,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R Z6000 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3033 124),Z6819,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3385,Z7085,(R u65 Z68 65)⟩,⟨Z1133,Z4455,Z1133,Z1133⟩,⟨Z1761,Z5502,Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z6286,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3620,(R Z7335 u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u72 Z1247 72),Z4608,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z1956,Z5623,Z1956,Z1956⟩,⟨Z2768,Z6480,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z574 12),Z3848,Z7535,(R u12 Z574 12)⟩,⟨Z1396,Z5122,Z1396,Z1396⟩,⟨Z2223,Z5774,Z2223,Z2223⟩,⟨Z2873,Z6690,Z2873,Z2873⟩⟩,⟨⟨(R Z932 u84 84),Z4216,(R Z7660 u104 104),(R Z932 u84 84)⟩,⟨(R u29 Z1510 29),Z5258,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6046,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u124 Z3092 124),Z6839,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,Z7177,(R u65 Z116 65)⟩,⟨Z1152,Z4495,Z1152,Z1152⟩,⟨Z1820,Z5532,Z1820,Z1820⟩,⟨(R u49 Z2589 49),Z6374,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3679,Z7363,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1317,Z4694,Z1317,Z1317⟩,⟨(R (R u103 Z2025 103) u104 104),Z5659,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2784,Z6522,Z2784,Z2784⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3879,Z7554,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 Z1418 20),Z5147,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u12 Z2249 12),Z5812,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z2967 u42 42) u60 60),Z6755,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R u20 Z992 20),Z4314,(R Z7705 u104 104),(R u20 Z992 20)⟩,⟨(R u29 Z1557 29),Z5298,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z6082,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3158,Z6866,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3266 64),Z6956,(R u65 Z21 65)⟩,⟨(R u20 Z1013 20),Z4367,(R Z7769 u104 104),(R u20 Z1013 20)⟩,⟨(R Z1627 u16 16),Z5443,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2503 49),Z6187,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z255,Z3539,Z7241,Z255⟩,⟨Z1193,Z4536,Z1193,Z1193⟩,⟨Z1847,Z5576,Z1847,Z1847⟩,⟨(R u124 Z2662 124),Z6416,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u106 Z504 106),Z3759,(R Z7504 u104 104),(R u106 Z504 106)⟩,⟨Z1353,Z5060,Z1353,Z1353⟩,⟨(R u109 Z2128 109),Z5703,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2830 103),Z6578,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z758 80),Z4147,Z7585,(R u80 Z758 80)⟩,⟨(R u29 Z1479 29),Z5189,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2313 109),Z5976,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3015,Z6802,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3321,(R Z7012 u104 104),(R u1 Z39 1)⟩,⟨Z1111,Z4422,Z7844,Z1111⟩,⟨(R Z1733 u42 42),Z5472,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2521 113),Z6250,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z293,Z3591,Z7314,Z293⟩,⟨Z1216,Z4575,Z1216,Z1216⟩,⟨(R u109 Z1905 109),Z5603,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,Z6456,Z2748,Z2748⟩⟩,⟨⟨Z557,Z3813,Z7522,Z557⟩,⟨Z1383,Z5098,Z1383,Z1383⟩,⟨(R u106 Z2188 106),Z5741,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u64 Z2851 64),Z6630,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4184,(R Z7635 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1498 93),Z5238,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z6008,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3038,Z6823,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z87,Z3427,Z7089,Z87⟩,⟨Z1138,Z4464,Z1138,Z1138⟩,⟨(R Z1787 u39 39),Z5510,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2554 113),Z6352,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3637,Z7339,(R u103 (R u72 Z335 72) 103)⟩,⟨(R u29 Z1260 29),Z4619,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1972 u104 104),Z5641,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2772,Z6494,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z581 12),Z3854,(R Z7540 u104 104),(R u12 Z581 12)⟩,⟨Z1403,Z5127,Z1403,Z1403⟩,⟨Z2230,Z5779,Z2230,Z2230⟩,⟨(R Z2889 u104 104),Z6719,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u20 Z941 20),Z4232,Z7667,(R u20 Z941 20)⟩,⟨(R u93 Z1530 93),Z5264,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,Z6052,Z2382,Z2382⟩,⟨(R (R u124 Z3099 124) u128 128),Z6843,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,Z7204,(R u65 Z126 65)⟩,⟨Z1158,Z4500,Z1158,Z1158⟩,⟨Z1824,Z5538,Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z6380,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3694,Z7378,(R (R u72 Z402 72) u104 104)⟩,⟨Z1324,Z4703,Z1324,Z1324⟩,⟨(R u103 Z2029 103),Z5667,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2796,(R Z6538 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z693 u16 16),Z3883,Z7562,(R Z693 u16 16)⟩,⟨(R u12 Z1425 12),Z5153,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u106 Z2269 106),Z5855,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u124 Z2973 124),Z6765,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u20 Z996 20),Z4328,Z7713,(R u20 Z996 20)⟩,⟨(R u29 Z1567 29),Z5303,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6114,Z2435,Z2435⟩,⟨Z3201,Z6876,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3273 64),(R Z6963 u104 104),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z4376,Z7777,(R u29 Z1044 29)⟩,⟨(R u80 Z1646 80),Z5453,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2508 113),Z6192,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3563,Z7251,(R Z270 u8 8)⟩,⟨Z1198,Z4546,Z1198,Z1198⟩,⟨Z1854,Z5582,Z1854,Z1854⟩,⟨(R Z2677 u84 84),Z6424,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u12 Z513 12),Z3764,Z7508,(R u12 Z513 12)⟩,⟨Z1357,Z5068,Z1357,Z1357⟩,⟨(R u106 Z2176 106),Z5711,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2835,Z6588,Z2835,Z2835⟩⟩,⟨⟨(R u80 Z806 80),Z4152,Z7602,(R u80 Z806 80)⟩,⟨(R u93 Z1486 93),Z5217,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z5984,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3023 u60 60),Z6807,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3333,Z7042,(R u1 Z44 1)⟩,⟨Z1118,Z4430,Z1118,Z1118⟩,⟨(R Z1737 u42 42),Z5479,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2525 49),Z6258,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z317,Z3596,Z7320,Z317⟩,⟨(R u72 Z1230 72),Z4584,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1924,Z5608,Z1924,Z1924⟩,⟨Z2754,(R Z6464 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R Z561 u76 76),Z3821,Z7526,(R Z561 u76 76)⟩,⟨Z1388,Z5105,Z1388,Z1388⟩,⟨Z2199,Z5746,Z2199,Z2199⟩,⟨(R u64 Z2855 64),Z6654,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u20 Z894 20),Z4199,(R Z7644 u104 104),(R u20 Z894 20)⟩,⟨(R u29 Z1502 29),Z5246,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z6016,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3044,Z6827,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,Z7093,(R u1 Z91 1)⟩,⟨Z1143,Z4470,Z1143,Z1143⟩,⟨(R u103 Z1796 103),Z5519,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2558 113),Z6358,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3644,Z7346,(R u103 Z345 103)⟩,⟨(R u93 Z1287 93),Z4679,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1976 u104 104),Z5646,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2776,(R Z6502 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3861,(R Z7544 u104 104),(R (R u12 Z588 12) u16 16)⟩,⟨Z1409,Z5136,Z1409,Z1409⟩,⟨Z2236,Z5785,Z2236,Z2236⟩,⟨Z2893,Z6737,Z2893,Z2893⟩⟩,⟨⟨Z980,Z4239,Z7688,Z980⟩,⟨(R u93 Z1534 93),Z5272,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),Z6062,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6850,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3503,Z7208,(R u65 Z130 65)⟩,⟨Z1169,Z4510,Z1169,Z1169⟩,⟨Z1828,Z5546,Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6386,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3722,Z7490,(R u65 Z441 65)⟩,⟨Z1330,Z4708,Z1330,Z1330⟩,⟨Z2047,Z5674,Z2047,Z2047⟩,⟨Z2815,Z6548,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z708 80),Z3888,(R Z7570 u104 104),(R u80 Z708 80)⟩,⟨(R u124 Z1443 124),Z5160,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2274 124),Z5862,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2979,Z6772,Z2979,Z2979⟩⟩,⟨⟨(R u20 Z1000 20),Z4336,(R Z7733 u104 104),(R u20 Z1000 20)⟩,⟨(R u93 Z1581 93),Z5309,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2457 u16 16),Z6126,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3207 u128 128),Z6918,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 Z3280 64),Z6982,(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4402,(R Z7797 u104 104),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5460,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6206,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3569,Z7285,(R u72 Z284 72)⟩,⟨(R u20 Z1202 20),Z4551,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1864,Z5589,Z1864,Z1864⟩,⟨(R u113 Z2713 113),Z6432,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3771,Z7513,(R u12 Z522 12)⟩,⟨Z1362,Z5088,Z1362,Z1362⟩,⟨(R u106 Z2180 106),Z5716,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2843,(R Z6604 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4170,Z7612,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1490 93),Z5223,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z5992,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3029 124),Z6812,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,Z7064,(R u65 Z64 65)⟩,⟨Z1122,Z4450,Z1122,Z1122⟩,⟨(R u106 Z1752 106),Z5497,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2530 49),Z6268,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3616,Z7326,(R (R Z324 u8 8) u39 39)⟩,⟨(R u72 Z1237 72),Z4603,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z1940,Z5616,Z1940,Z1940⟩,⟨Z2760,Z6472,Z2760,Z2760⟩⟩,⟨⟨(R u12 Z567 12),Z3842,(R Z7531 u104 104),(R u12 Z567 12)⟩,⟨Z1392,Z5113,Z1392,Z1392⟩,⟨Z2211,Z5756,Z2211,Z2211⟩,⟨Z2859,Z6664,Z2859,Z2859⟩⟩,⟨⟨Z927,Z4210,(R Z7652 u104 104),Z927⟩,⟨(R u29 Z1506 29),Z5253,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),Z6024,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3082 124),Z6832,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3456,Z7122,(R u1 Z101 1)⟩,⟨Z1147,Z4479,Z1147,Z1147⟩,⟨(R u103 Z1809 103),Z5527,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),Z6366,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z382 72),Z3651,(R Z7354 u104 104),(R u72 Z382 72)⟩,⟨Z1309,Z4690,Z1309,Z1309⟩,⟨(R u103 Z2021 103),Z5653,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2780,Z6512,Z2780,Z2780⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3874,Z7549,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1413,Z5142,Z1413,Z1413⟩,⟨Z2240,Z5806,Z2240,Z2240⟩,⟨(R u113 Z2934 113),Z6751,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z986 u84 84),Z4248,Z7692,(R Z986 u84 84)⟩,⟨Z1553,Z5279,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6070 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6858 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3512,Z7221,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1178,Z4518,Z1178,Z1178⟩,⟨Z1832,Z5553,Z1832,Z1832⟩,⟨(R u113 Z2617 113),Z6402,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z3729,Z7494,Z459⟩,⟨Z1341,Z4718,Z1341,Z1341⟩,⟨(R (R Z2055 u8 8) u39 39),Z5679,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2819 103),Z6556,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z724,Z4122,Z7575,Z724⟩,⟨(R u29 Z1469 29),Z5178,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z5871,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z6794,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u20 Z1004 20),Z4351,(R Z7741 u104 104),(R u20 Z1004 20)⟩,⟨(R u93 Z1591 93),Z5429,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),Z6148,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3216 64),Z6948,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40631 ok40631)
