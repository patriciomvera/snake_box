import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 108862791794726) (lf 57349)) (node (lf 303139) (lf 589891) (lf 303139) (lf 303139)) (node (lf 417835) (lf 117658348077086) (lf 417835) (lf 417835)) (node (lf 6376054863) (lf 738675560167014408) (lf 6376054863) (lf 6376054863))) (node (node (lf 13355901063) (lf 3408215) (lf 1098968476816900132) (lf 13355901063)) (node (lf 31339370061861) (lf 92369177608216) (lf 31339370061861) (lf 31339370061861)) (node (lf 1153027620231151800) (lf 7896071249239915102252) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 1269808) (lf 7986798663) (lf 7986798663))) (node (node (lf 3422740499) (lf 878297595049787416) (lf 8707836088069808390212) (lf 3422740499)) (node (lf 26941189316623) (lf 711654508266242076) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879339946054) (lf 11677728814) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1990771) (lf 1153055653616377972) (lf 1990771) (lf 1990771))) (node (node (lf 118209782210711) (lf 954857689941966892) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772698647) (lf 9298113862040845713436) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 954868679756578880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105537) (lf 1098955282677366796) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1204363) (lf 3424565) (lf 17180917808) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 117660831105102) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575917) (lf 9297969753449839362088) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 747682759690207244) (lf 843843) (lf 843843))) (node (node (lf 11342651529) (lf 3473761) (lf 9003056033251550101540) (lf 11342651529)) (node (lf 101716168319113) (lf 7895990173451506008088) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681079912863791333380) (lf 963864884029276204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 16510050422) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46732801187861) (lf 107212853280796) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 7084324429206577840156) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929188018558074372242) (lf 98962489573428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706483601589) (lf 7969732104954111623176) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 48932092846101) (lf 107214061240366) (lf 48932092846101) (lf 48932092846101)) (node (lf 100617327796375) (lf 774706002426953758) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 9298122889031309770816) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178761) (lf 91269397528596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 118760544075846) (lf 4630814725)) (node (lf 1368103) (lf 14362001475) (lf 1368103) (lf 1368103)) (node (lf 12684992669) (lf 116559507521576) (lf 12684992669) (lf 12684992669)) (node (lf 1990851) (lf 85221681004558) (lf 1990851) (lf 1990851))) (node (node (lf 42333143932933) (lf 3309933) (lf 8707836071577133973542) (lf 42333143932933)) (node (lf 15771984011) (lf 9297978751853001097240) (lf 15771984011) (lf 15771984011)) (node (lf 98531217821735768159698950) (lf 810743595673223214) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792233005) (lf 1062940781927301158) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136348821) (lf 86866653634590) (lf 117110136348821) (lf 117110136348821)) (node (lf 16308920467) (lf 7084360458003596869660) (lf 16308920467) (lf 16308920467)) (node (lf 121510599237781) (lf 864791189114060854) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880247) (lf 7969876220142187741192) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878684850667656) (lf 107214464090164) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953558569) (lf 98966650126366) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 14227767372) (lf 680011) (lf 680011)) (node (lf 3211543) (lf 107762206408726) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764803079) (lf 3440973) (lf 135255903092846) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 702645109854011416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292319) (lf 9297942734051098345516) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 972858891627593748) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750407) (lf 3187075) (lf 1062968266563715120) (lf 25840603750407)) (node (lf 95119232770189) (lf 10201186328) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 9298023799943902789678) (lf 5302231115) (lf 5302231115)) (node (lf 1958119) (lf 1044942876092203076) (lf 1958119) (lf 1958119))) (node (node (lf 84023517546408279848181778) (lf 1134999476013858856) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 134702591025331) (lf 105563585773596) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254295) (lf 12214452278) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153060609204256956) (lf 81373255860236) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 846763051944411276) (lf 105558351282211) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101716973658265) (lf 105563719991326) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389402717) (lf 9298122900026426048596) (lf 8389402717) (lf 8389402717)) (node (lf 3490079) (lf 8781623039076013375510) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548871) (lf 3440943) (lf 130853024677926) (lf 548871)) (node (lf 1351843) (lf 10939531340) (lf 1351843) (lf 1351843)) (node (lf 1548467) (lf 138549069316126) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 882790748243132424) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740061028098481635332) (lf 3539287) (lf 7969822192339821985828) (lf 9740061028098481635332)) (node (lf 57728185999397) (lf 6715389545532692463640) (lf 57728185999397) (lf 57728185999397)) (node (lf 1597507) (lf 94563100852268) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 13154607172) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 107212584878104) (lf 8707836089169320017990) (lf 12013723795)) (node (lf 91276186993368266130636814) (lf 86871887822876) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644899552838074382) (lf 100067638165556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 91268592222216) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 107213927219244) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 138548935098396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 1135012667535753280) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 81373390077966) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3424567) (lf 127555697705016) (lf 1597587)) (node (lf 99517145063557) (lf 1597518) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074909) (lf 864783493874843688) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 891797947766325260) (lf 1892581) (lf 1892581))) (node (node (lf 5033271307) (lf 3162467) (lf 891803990382477350) (lf 5033271307)) (node (lf 828755251310133384) (lf 810731500911099928) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 125358554259650) (lf 7896161321232462676012) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638241449) (lf 90170355744804) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108257235091) (lf 10940022812) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369129474381430824) (lf 7895981168451274506268) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 64327135158293) (lf 963869282075787316) (lf 64327135158293) (lf 64327135158293)) (node (lf 134705544077493) (lf 7231871349203642138632) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 84122774184073) (lf 95663954616366) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 94568603549726) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311374647448) (lf 622664) (lf 119311374647448) (lf 119311374647448)) (node (lf 3293449) (lf 118757188632596) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 127557845188696) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 1597536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 1134999473396383784) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1044920335231418382) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797121270128132100) (lf 3285391) (lf 9445777892120896274470) (lf 9887797121270128132100)) (node (lf 26941055131661) (lf 7896071238244798824472) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035945575395639430) (lf 7084369475098456277038) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 108862053597232) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230220957885309074) (lf 89620801650718) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638579221) (lf 98966515908636) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 864791190456238134) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 9445615746041636225032) (lf 16577650871) (lf 16577650871))) (node (node (lf 253979) (lf 1135006073083625524) (lf 253979) (lf 253979)) (node (lf 35737953542169) (lf 819741998834958366) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 786508) (lf 1810635) (lf 1810635)) (node (lf 3424537) (lf 134150485868566) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3359055) (lf 140753998184566) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 9297861658262689251352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564831) (lf 810742496161595436) (lf 1564831) (lf 1564831)) (node (lf 15906676901) (lf 10067337238) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480971) (lf 3416479) (lf 7969876246530466807864) (lf 10671480971)) (node (lf 130303739076749) (lf 9298113859841822457880) (lf 130303739076749) (lf 130303739076749)) (node (lf 128656485138570) (lf 95663954690094) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040911023) (lf 1153029265337311300) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615582834835) (lf 810742495423397932) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025317) (lf 954848888547278876) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 963870382258569270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249001711) (lf 118756651761676) (lf 17249001711) (lf 17249001711))) (node (node (lf 8117414155484147122316) (lf 963875884313002048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864792845495992472) (lf 954849988058906654) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241820701) (lf 14362083414) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 11006246948) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 13153894448) (lf 1138821)) (node (lf 1351717) (lf 622659) (lf 1351717) (lf 1351717)) (node (lf 1564843) (lf 774711500119310376) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348696) (lf 1062934733338279944) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9740205152083657170950) (lf 3440987) (lf 8560181053094384680996) (lf 9740205152083657170950)) (node (lf 57727649128457) (lf 7822194189957278826520) (lf 57727649128457) (lf 57727649128457)) (node (lf 680003) (lf 1135001672419442732) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 13288562758) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944596496403) (lf 10200834072) (lf 8781713147352444665944) (lf 15944596496403)) (node (lf 131403384938639) (lf 756690504405811228) (lf 131403384938639) (lf 131403384938639)) (node (lf 7718232147) (lf 864790090944610356) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 108860778528776) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 13087637548) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730988573316399126) (lf 756691604051656734) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603593) (lf 12885540928) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 101164599672846) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3211577) (lf 135252279214136) (lf 1409359877)) (node (lf 125906229502117) (lf 116554675683395) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107741) (lf 92365419773992) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 1071941932861472780) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3211625) (lf 1153012772662280230) (lf 11476787339)) (node (lf 1044936279962452104) (lf 98966247473176) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1026937276495052932) (lf 963864884700430380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 1044925283906158628) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657349) (lf 774708756708950046) (lf 86321931657349) (lf 86321931657349)) (node (lf 7717953587) (lf 6715398554930970476572) (lf 7717953587) (lf 7717953587)) (node (lf 64327135043605) (lf 954862083492184116) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 882780298319101960) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119309428007063) (lf 13087653934) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651925142) (lf 7895990176750040891422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564360344) (lf 14362001480) (lf 14564360344) (lf 14564360344)) (node (lf 3211535) (lf 134150351650836) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 140751984918616) (lf 11074183301)) (node (lf 96218610196615) (lf 16912449603) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228309039) (lf 7084333445201925619756) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 9932333076) (lf 7852630117) (lf 7852630117))) (node (node (lf 10537246853) (lf 3178869) (lf 1153022668266995760) (lf 10537246853)) (node (lf 26941055082509) (lf 10201137176) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 819750796135940142) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484269) (lf 882806692436803640) (lf 16980484269) (lf 16980484269))) (node (node (lf 17044108140563) (lf 1134993975838007326) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339638464533) (lf 7896026204447548293148) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 100060793241654) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2072701) (lf 9002902895471056437256) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 107214598160438) (lf 1269907) (lf 1269907)) (node (lf 106115288719541) (lf 100066161770526) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 1135023662652096590) (lf 1826971) (lf 1826971)) (node (lf 3440925) (lf 738672805482364950) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 8560036937906308562980) (lf 9597689991)) (node (lf 22542605918217) (lf 711652309242986520) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788228421268288241712) (lf 7084369473998944649260) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9003074085041038983332) (lf 891797948437413910) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745353871) (lf 3539325) (lf 8781623057767711047736) (lf 11745353871)) (node (lf 1062952877763674252) (lf 10201333784) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124504285601153092) (lf 963865983540903982) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17248936169) (lf 1153030364848939078) (lf 17248936169) (lf 17248936169))) (node (node (lf 118208171548823) (lf 864785690951942188) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 1134992876326453276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1135007169977778230) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753999085758) (lf 140746884644876) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10551960982613777399830) (lf 12886237248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516157) (lf 1134993975838081054) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 85221278965768) (lf 16980353237) (lf 16980353237)) (node (lf 3162407) (lf 127554355527716) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 15838576688) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 138546787221571) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1400987) (lf 783718700582027304) (lf 1400987) (lf 1400987)) (node (lf 1585337444088905816) (lf 698140415009931276) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 92919001325703) (lf 3318163) (lf 8781623046772594769956) (lf 92919001325703)) (node (lf 128104447402149) (lf 6715398552731947221016) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728707) (lf 94564443062316) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 15838961772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004497941) (lf 1134996726496591896) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071961176664260750) (lf 9297915703657241051164) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 12080185396) (lf 14295916691) (lf 14295916691)) (node (lf 13724936101522781798452) (lf 135249057988616) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48929945346057) (lf 810743601377476654) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505339063) (lf 6420241643651337650206) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106505241) (lf 116561118134336) (lf 48934106505241) (lf 48934106505241)) (node (lf 3482023) (lf 129751902421006) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 127556503011396) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 14227767363) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980123837) (lf 1134999473396219944) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 10403037198) (lf 1892515) (lf 1892515))) (node (node (lf 24740957888523) (lf 3342697) (lf 7969876236634862157862) (lf 24740957888523)) (node (lf 11611234443) (lf 819738700300075032) (lf 11611234443) (lf 11611234443)) (node (lf 47834057990151) (lf 138550008840236) (lf 47834057990151) (lf 47834057990151)) (node (lf 1071986469458493610) (lf 91269867372582) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108257235077) (lf 810734798842003486) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170899) (lf 7895990175650529263644) (lf 12148170899) (lf 12148170899)) (node (lf 102762974708232082422267924) (lf 117659824472116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1684411689229664342) (lf 1098953083654111240) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 828746454143238280) (lf 107214463893556) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515577) (lf 810734799445983262) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 6443089996) (lf 1007709) (lf 1007709)) (node (lf 3178773) (lf 9445705824631253565460) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3293511) (lf 140753058660456) (lf 1105927)) (node (lf 100617059360903) (lf 6641530511643681980440) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 7822203208151649861676) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 828747553519894548) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907278172292) (lf 3252619) (lf 972886377069330480) (lf 774704907278172292)) (node (lf 90671650296583557193433100) (lf 10201169944) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745221) (lf 7822284274044454305838) (lf 57730333745221) (lf 57730333745221)) (node (lf 1648378493627318318) (lf 891820488761327684) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 47832447000599) (lf 107213658783784) (lf 47832447000599) (lf 47832447000599)) (node (lf 93089501971846011145191444) (lf 864776895597117468) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 1135007169977614390) (lf 1761367) (lf 1761367)) (node (lf 114852565098911132447113276) (lf 9002983960264349253640) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164980977407000588) (lf 12214362166) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288719513) (lf 864777995108745246) (lf 106115288719513) (lf 106115288719513)) (node (lf 999920077649821850) (lf 786510) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3359007) (lf 1098960780235505686) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 828752495148138532) (lf 10134610055)) (node (lf 57727649128487) (lf 86871619387416) (lf 57727649128487) (lf 57727649128487)) (node (lf 11806492703664571351088) (lf 819749696624312364) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7047274535) (lf 11006861348) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171593) (lf 711652308504789016) (lf 8707755023276515573828) (lf 1171593)) (node (lf 26941189349415) (lf 6641539521041959993372) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939107644646129676) (lf 7896161322331974303790) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941737) (lf 1071984265065775208) (lf 1941737) (lf 1941737))) (node (node (lf 100615985488019) (lf 94568939356204) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424645268) (lf 10469621788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 963875879145504832) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105473) (lf 8560027917512914272268) (lf 2105473) (lf 2105473))) (node (node (lf 999886538786652302) (lf 1135012667535679552) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1007677) (lf 1134993975838097438) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 698134917183275016) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 140748495257636) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3506477) (lf 118758396592166) (lf 90117)) (node (lf 319523) (lf 1597512) (lf 319523) (lf 319523)) (node (lf 1007667) (lf 9298122870339612098590) (lf 1007667) (lf 1007667)) (node (lf 6376054815) (lf 747682759421771784) (lf 6376054815) (lf 6376054815))) (node (node (lf 13356032135) (lf 3424599) (lf 1153011673150652452) (lf 13356032135)) (node (lf 26940786647049) (lf 9297915701458217795608) (lf 26940786647049) (lf 26940786647049)) (node (lf 140750441922748) (lf 864785692898099244) (lf 140750441922748) (lf 140750441922748)) (node (lf 6912794663) (lf 1007664) (lf 6912794663) (lf 6912794663))) (node (node (lf 82814444134824463330082835) (lf 878300893584719896) (lf 9002983993249698086980) (lf 82814444134824463330082835)) (node (lf 61026184060967) (lf 7822131141761518780444) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322848423038629232654) (lf 1135002771931267118) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679251) (lf 81372987424776) (lf 7852679251) (lf 7852679251))) (node (node (lf 6715326495144419672198) (lf 954857684640227372) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424767508503) (lf 117658213859356) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 963875879145537600) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249050817) (lf 8707691942095406694412) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335435) (lf 3522869) (lf 107764488110136) (lf 1335435)) (node (lf 99517413531813) (lf 10939531342) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575901) (lf 819747496393097256) (lf 4362575901) (lf 4362575901)) (node (lf 843811) (lf 85221546786828) (lf 843811) (lf 843811))) (node (node (lf 756688309476966532) (lf 3490145) (lf 9445777891021384646692) (lf 756688309476966532)) (node (lf 128105521160357) (lf 95667712540696) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115941660810297348) (lf 94564443078700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621353597059530792) (lf 16509788278) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 83418980840614172431630340) (lf 89620667269148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416605737) (lf 774704902915325980) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 12080218164) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 9002749773083725561864) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48932092846089) (lf 95668450983982) (lf 48932092846089) (lf 48932092846089)) (node (lf 135801968418983) (lf 774706002561171486) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691760790363645214744) (lf 12885688384) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211529) (lf 9932505108) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 127556637229126) (lf 9463472261)) (node (lf 30239724216359) (lf 14362894422) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091053) (lf 963862685677174824) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 882790748645785614) (lf 1990819) (lf 1990819))) (node (node (lf 42334217674757) (lf 3342701) (lf 9002983976757023670310) (lf 42334217674757)) (node (lf 8633859947400709554314) (lf 864774696439644184) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 126458200121538) (lf 810743596881182766) (lf 126458200121538) (lf 126458200121538)) (node (lf 13429788191944845590572) (lf 1071947981182058534) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136283269) (lf 107212987547678) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929043885775664726162) (lf 810733699934355484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 864791189248278582) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805995245751) (lf 8560172030501967134728) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 972878684850651272) (lf 12080930868) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953558553) (lf 9297969747952281223198) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 1135023662652096588) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3277079) (lf 108861718052886) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 140753461313646) (lf 1543626759)) (node (lf 8486322024707362447522) (lf 702645109988229144) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564855) (lf 6715425585324827770924) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 1044920335634071572) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3219847) (lf 1098997064119550000) (lf 43433863667727)) (node (lf 130303739125925) (lf 1134990677303214104) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181295691) (lf 11677532206) (lf 7181295691) (lf 7181295691)) (node (lf 16040911023) (lf 1062957274601717828) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 783720904101576748) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702322573477) (lf 9298023790048298139676) (lf 134702322573477) (lf 134702322573477)) (node (lf 47834326425623) (lf 7896161326730020814902) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609204125884) (lf 90169349013516) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 990878240020267148) (lf 105564055650368) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288604825) (lf 9298023791147809767454) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321693) (lf 14227865684) (lf 6510321693) (lf 6510321693)) (node (lf 3522847) (lf 9445705825730765193238) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548883) (lf 3457327) (lf 135251071254566) (lf 548883)) (node (lf 1368227) (lf 6443073603) (lf 1368227) (lf 1368227)) (node (lf 1548459) (lf 6420241649148895789096) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 891797947497889800) (lf 1826975) (lf 1826975))) (node (node (lf 9740205143286557491204) (lf 3277145) (lf 8560118002699601379364) (lf 9740205143286557491204)) (node (lf 57727112224777) (lf 7084324427007554584600) (lf 57727112224777) (lf 57727112224777)) (node (lf 565315) (lf 94563235069996) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 13154345028) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161207443) (lf 83568118751256) (lf 9002983994349209714758) (lf 14161207443)) (node (lf 91277957943850287122169870) (lf 9297870667660967264284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 864790089602433076) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 9127198728) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900678) (lf 11543085091) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 6346436652957855711262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 954868679756595264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 6789077437138304417806) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 129754720993336) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 138546787237955) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389107765) (lf 105564391079976) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 972862741059141644) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3228003) (lf 972868784883105830) (lf 9597722763)) (node (lf 1044936279962468516) (lf 810731501045317656) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 116561454579844) (lf 954857685445673004) (lf 116561454579844) (lf 116561454579844)) (node (lf 128108541542568) (lf 828752501791981604) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516339626131) (lf 10469531676) (lf 99516339626131) (lf 99516339626131)) (node (lf 1369129474381414440) (lf 94568469331996) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 64327403610181) (lf 98962489589812) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980628) (lf 7969741112153366380552) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101715094462613) (lf 11677319203) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968320663) (lf 783713201681711134) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311374647448) (lf 639048) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326217) (lf 127553281785876) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 130856380121176) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 138546787385411) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592311) (lf 138549740404776) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 1062934733740933134) (lf 7852597349) (lf 7852597349))) (node (node (lf 10537246859) (lf 3309935) (lf 882806686598234160) (lf 10537246859)) (node (lf 59926672416811) (lf 864774697781821464) (lf 59926672416811) (lf 59926672416811)) (node (lf 1035945575395639430) (lf 819750794927980590) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639725) (lf 127553751547952) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230218758660702340) (lf 86867861594142) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864371) (lf 9297969746852769595420) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 105565330604086) (lf 134704470204565) (lf 134704470204565)) (node (lf 1112522164304265398) (lf 7969885227341442498568) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 221203) (lf 864791188308672547) (lf 221203) (lf 221203)) (node (lf 31339638497305) (lf 7822239229252087496734) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810587) (lf 138546787385420) (lf 1810587) (lf 1810587)) (node (lf 3522841) (lf 135249997512726) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764917767) (lf 3408207) (lf 747687701318516772) (lf 4764917767)) (node (lf 1384489) (lf 6346391613663047041048) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 810742497369554988) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 738675561106538518) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222795) (lf 3441021) (lf 8707746009480191049784) (lf 11745222795)) (node (lf 846771849111306380) (lf 963853889584152600) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 42336231399437) (lf 11677564974) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960233) (lf 1044943975603830854) (lf 16040960233) (lf 16040960233))) (node (node (lf 118207768879251) (lf 878300894926897196) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025301) (lf 963856087936237596) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 117659958689846) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249001695) (lf 127552744914956) (lf 17249001695) (lf 17249001695))) (node (node (lf 1302559) (lf 105559559241763) (lf 1302559) (lf 1302559)) (node (lf 833265998702641304) (lf 963857187447865374) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369933) (lf 1135024762163822678) (lf 8389369933) (lf 8389369933)) (node (lf 3260709) (lf 101166076067876) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 13288128560) (lf 1204357)) (node (lf 29140078370853) (lf 1597516) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564827) (lf 774711501327269928) (lf 1564827) (lf 1564827)) (node (lf 12987084341976450695256) (lf 1071941932593037320) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 9740205152083657170948) (lf 3473755) (lf 8707755005684329529380) (lf 9740205152083657170948)) (node (lf 57728185999369) (lf 7895981166252251250712) (lf 57728185999369) (lf 57728185999369)) (node (lf 1614019) (lf 94563235102764) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 14496235547) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465171) (lf 10939990040) (lf 9445795934007196483672) (lf 29139004465171)) (node (lf 855780147877691534) (lf 756690504540028956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 105565196386356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415253) (lf 118756383326216) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31337759301653) (lf 1135001672419213347) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957927) (lf 7822176178857304195102) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 1135012667535769664) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326211) (lf 107761669537806) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 140749837434936) (lf 2483101701)) (node (lf 125905692565637) (lf 116561319559252) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559221) (lf 11274879016) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 1098963530625744908) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3228009) (lf 7969822193439333613606) (lf 13624270987)) (node (lf 1400875) (lf 9297969744653746339864) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 117659287601196) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1062939682415673380) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339658901) (lf 774706001822973982) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405331) (lf 7084333436405832597532) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632900) (lf 116560312827956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298262528114529304756) (lf 891787497708060680) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101715094446217) (lf 1135002774548742190) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 783713203023888414) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 786504) (lf 778333) (lf 778333)) (node (lf 3244303) (lf 135249863294996) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 129757942218856) (lf 13221666949)) (node (lf 127005338443943) (lf 16913031292) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 783720897994670124) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 738675560972320788) (lf 7315693637) (lf 7315693637))) (node (node (lf 11610988677) (lf 3195253) (lf 891820483057057840) (lf 11610988677)) (node (lf 59926672416805) (lf 83568118824984) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745223) (lf 100067235512366) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127590573) (lf 891813891691561016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 17044108140551) (lf 774711505823563816) (lf 17044108140551) (lf 17044108140551)) (node (lf 64325255864357) (lf 819740900531290140) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 963870381587398710) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 70926889558125) (lf 9445624753240890982408) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269899) (lf 954863182198366262) (lf 1269899) (lf 1269899)) (node (lf 101717107974313) (lf 9297978755151535980574) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728715) (lf 117654187327566) (lf 1728715) (lf 1728715)) (node (lf 3473693) (lf 6789140491931134230550) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3342675) (lf 8781397866791225835556) (lf 10134560903)) (node (lf 57727112241189) (lf 7822131139562495524888) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806492703664705601592) (lf 819749695416352812) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 1044920335768289302) (lf 1892455) (lf 1892455))) (node (node (lf 783713206178758790) (lf 3383707) (lf 9002983986652628320312) (lf 783713206178758790)) (node (lf 8707709974640019669132) (lf 138548666662936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249052438445024641036) (lf 95663954706478) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1958121) (lf 1153040260453302299) (lf 1958121) (lf 1958121))) (node (node (lf 100615582834823) (lf 878307491996762156) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759956) (lf 954848888547295260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 138550679928886) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753998954686) (lf 6789140486433576091660) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 10551960982613777399822) (lf 12885450816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499763) (lf 954849988058923038) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 108862054031430) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 129753378816036) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 15972810800) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 138551552344140) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 855787295240175770) (lf 95668786282536) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 843877) (lf 10403020812) (lf 843877) (lf 843877))) (node (node (lf 10268778629) (lf 3375457) (lf 9002983975657512042532) (lf 10268778629)) (node (lf 101716168335497) (lf 783709903146827800) (lf 101716168335497) (lf 101716168335497)) (node (lf 1613893) (lf 11543347244) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 15838699628) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 774708756574732316) (lf 46731190542357) (lf 46731190542357)) (node (lf 1071961176664227982) (lf 6420241642551826022428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 98961281613876) (lf 16309215443) (lf 16309215443)) (node (lf 13724904574675183108148) (lf 140746616209416) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48932092846103) (lf 878300895061114926) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107859607) (lf 6641602572536254922782) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 9298113881832055013440) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 130851414065166) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 134153572876356) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 14228676692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058221) (lf 92365419823144) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 9530466318) (lf 1990891) (lf 1990891))) (node (node (lf 42333143932939) (lf 3178861) (lf 9002893904764476096550) (lf 42333143932939)) (node (lf 15772000427) (lf 7822239225953552613400) (lf 15772000427) (lf 15772000427)) (node (lf 56630687883271) (lf 6715425586424339398702) (lf 56630687883271) (lf 56630687883271)) (node (lf 1941613) (lf 882796796832153638) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 864780749256523806) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308936883) (lf 783712103512260636) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 12080382004) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1684411689229664310) (lf 1152996279987863560) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 972861642219094152) (lf 98966985867316) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558581) (lf 810734799580200990) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 639052) (lf 761883) (lf 761883)) (node (lf 3195157) (lf 91269531746326) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 134156257230956) (lf 1006706695)) (node (lf 127005875364007) (lf 6715317487938654404632) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575583) (lf 7895990184446622285868) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 882790749048438804) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3309943) (lf 1044943972181000240) (lf 1171471)) (node (lf 90673421238059478307651620) (lf 1134990677303197720) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166948361) (lf 7896071250339426730030) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503516619794991923246) (lf 972885277557686299) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 47830836371475) (lf 11275624488) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025198314593337380) (lf 7822284264148849655836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 954863182198456374) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224719085) (lf 9445705818034183798792) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164998020038606868) (lf 13087719478) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101717107875993) (lf 7822284265248361283614) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810525) (lf 138546787385422) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 7305739397988488773654) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3473749) (lf 891802890870849572) (lf 11208351879)) (node (lf 31338833174537) (lf 9297870665461944008728) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197728441) (lf 100067101294636) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986864231) (lf 11141341222) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155209) (lf 774708756306296856) (lf 9002902928456405270596) (lf 1155209)) (node (lf 26941189349391) (lf 6715326497336932417564) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124504285601103884) (lf 116559910174766) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2105581) (lf 1108013062084804712) (lf 2105581) (lf 2105581))) (node (node (lf 118208171532435) (lf 107213927055404) (lf 118208171532435) (lf 118208171532435)) (node (lf 1499191) (lf 1134992876326469660) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 12885491776) (lf 135804250415255) (lf 135804250415255)) (node (lf 70926889394241) (lf 9002749775282748817420) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 999903581552459926) (lf 13086851144) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516147) (lf 116558836432926) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 698139315229851656) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 11140464678) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 127554489745446) (lf 548869)) (node (lf 352291) (lf 5235114019) (lf 352291) (lf 352291)) (node (lf 94905178124558540946620442) (lf 10603986974) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6375989279) (lf 85221278351368) (lf 6375989279) (lf 6375989279))) (node (node (lf 1122313) (lf 3473751) (lf 7231952429390097743908) (lf 1122313)) (node (lf 57727649128485) (lf 6420241640352802766872) (lf 57727649128485) (lf 57727649128485)) (node (lf 140750441922744) (lf 105564659515436) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040927463) (lf 12349038648) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 864774695634100248) (lf 9445705851019532632132) (lf 10134659219)) (node (lf 61026184060943) (lf 7895918118056491204636) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920488879339945998) (lf 138550143057966) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577896691) (lf 82472499068936) (lf 16577896691) (lf 16577896691))) (node (node (lf 7895918115861830975622) (lf 94568939520044) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 9298122869240100470812) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 105559559340096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 8707754992490189996044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3359031) (lf 108863999754296) (lf 1597579)) (node (lf 95119098552453) (lf 6443089987) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389140541) (lf 819747497601056808) (lf 8389140541) (lf 8389140541)) (node (lf 942147) (lf 828747552983023628) (lf 942147) (lf 942147))) (node (node (lf 1138699) (lf 3514795) (lf 828753594659766310) (lf 1138699)) (node (lf 128104447385737) (lf 9297942723055982067736) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115943859833552900) (lf 11543363628) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1621353596925313064) (lf 17180917883) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 86321931657363) (lf 107212853313564) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369121227842879528) (lf 774704903049543708) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 64327135158341) (lf 1135006070465986612) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 9445471630853560107016) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330573028832560988180) (lf 107214061273134) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135801968418967) (lf 7822194193255813709854) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441764505) (lf 1135012667535917120) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227913) (lf 101165002326036) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 135253218738246) (lf 10000343173)) (node (lf 56628003266567) (lf 1335392) (lf 56628003266567) (lf 56628003266567)) (node (lf 16980091037) (lf 117659019165736) (lf 16980091037) (lf 16980091037)) (node (lf 1597603) (lf 891797947900542990) (lf 1597603) (lf 1597603))) (node (node (lf 42334217805837) (lf 3162479) (lf 9445705834526858215462) (lf 42334217805837)) (node (lf 1417261) (lf 864774696573861912) (lf 1417261) (lf 1417261)) (node (lf 117661100425350) (lf 98967723868206) (lf 117661100425350) (lf 117661100425350)) (node (lf 13429720636300764741676) (lf 101165472088112) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6641530511650192507012) (lf 954849988058832926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 810733700068573212) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 7822284278442500816950) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 8707745983091911983112) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 12080144436) (lf 1269787) (lf 1269787)) (node (lf 31339772715033) (lf 7084369466302363254814) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827037) (lf 14362001484) (lf 1827037) (lf 1827037)) (node (lf 3293463) (lf 118757322850326) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 135256305746036) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 702645111196188696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 7084360466799689891884) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 1062934734143586324) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593105863866925062) (lf 3375485) (lf 1099005860212703280) (lf 9961593105863866925062)) (node (lf 130303739125901) (lf 954846690329395224) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214667) (lf 954858784151928878) (lf 5302214667) (lf 5302214667)) (node (lf 1958063) (lf 1071964473856475204) (lf 1958063) (lf 1958063))) (node (node (lf 84023517546408279848181766) (lf 878297596391964716) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916265447589) (lf 10469572636) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426781003799) (lf 116560447045686) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153060608667254972) (lf 9395634188) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 990895282651873428) (lf 954868679756505152) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7084382990303170461848) (lf 10603790366) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6241820749) (lf 1135023662652194900) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 9445804904922567524374) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 140748629475366) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 13087014988) (lf 1400995) (lf 1400995)) (node (lf 1548443) (lf 6641602578033813061672) (lf 1548443) (lf 1548443)) (node (lf 70925010329689) (lf 891787501265010696) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 9740205152082650513412) (lf 3359067) (lf 8707691955289546227748) (lf 9740205152082650513412)) (node (lf 31339370061833) (lf 774702703892070424) (lf 31339370061833) (lf 31339370061833)) (node (lf 581699) (lf 963864884029227052) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 13288128539) (lf 16577847527) (lf 16577847527))) (node (node (lf 7748434236364146507923) (lf 107212584894488) (lf 9445705852119044259910) (lf 7748434236364146507923)) (node (lf 96218744414351) (lf 6420223628153316507676) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 864790089736650804) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 101164197019656) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 11544059948) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 6715371534432717832222) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 963875879145553984) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 91268994875406) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3506487) (lf 130854232637496) (lf 1089541)) (node (lf 125905424130181) (lf 963886881576763476) (lf 125905424130181) (lf 125905424130181)) (node (lf 4094009373) (lf 9298023796645367906344) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 1044920335097200652) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3309923) (lf 1044926379994775590) (lf 11476770955)) (node (lf 1044928033423917192) (lf 7822230218754297856024) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 125357547602052) (lf 116559775957036) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449976939) (lf 882795697320525860) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 13087506460) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 9297933718055750565916) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 12080234548) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980596) (lf 9002758780282980319240) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715094462601) (lf 11678277678) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 783713201815928862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311374647448) (lf 963886874261880904) (lf 119311374647448) (lf 119311374647448)) (node (lf 3244301) (lf 129752305074196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 134154915053656) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 16912449571) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 6641611587432091074604) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 1071941932995690510) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988683) (lf 3342703) (lf 1044936275599491120) (lf 11610988683)) (node (lf 24741897609229) (lf 105563317338136) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964805) (lf 7822239238048180518958) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980484325) (lf 129752774836272) (lf 16980484325) (lf 16980484325))) (node (node (lf 7822230220957885309060) (lf 10603749406) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 29140480991253) (lf 7084369465202851627036) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 9298023804341949300790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1024123) (lf 8560181037701221892104) (lf 1024123) (lf 1024123))) (node (node (lf 1286299) (lf 864791194952532022) (lf 1286299) (lf 1286299)) (node (lf 35737953443865) (lf 7896026205547059920926) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827027) (lf 16912449612) (lf 1827027) (lf 1827027)) (node (lf 3375389) (lf 140747555733526) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3440975) (lf 6789149506826970382372) (lf 4765048839)) (node (lf 26940786663461) (lf 6641539518842936737816) (lf 26940786663461) (lf 26940786663461)) (node (lf 70922862534705) (lf 98967589650476) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443547813) (lf 85222217875478) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480967) (lf 3473789) (lf 9445615772429915291704) (lf 10671480967)) (node (lf 1062952877763674276) (lf 117657945423896) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710733) (lf 1135002771931103278) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248936173) (lf 1062958374113345606) (lf 17248936173) (lf 17248936173))) (node (node (lf 87421443301511) (lf 819749694678155308) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702322458773) (lf 85768350040092) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 9298122883533751631926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248936159) (lf 129751768203276) (lf 17248936159) (lf 17248936159))) (node (node (lf 10551816850382935736334) (lf 105564055797824) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 864792845495894168) (lf 86867861667870) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6241755165) (lf 138552827412566) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 107763145932836) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 14496235568) (lf 1335429)) (node (lf 29140078338053) (lf 138546787221539) (lf 29140078338053) (lf 29140078338053)) (node (lf 1466539) (lf 94569274638376) (lf 1466539) (lf 1466539)) (node (lf 1585337444088922204) (lf 698136016963354636) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 10268778631) (lf 3490139) (lf 8560262117887677497380) (lf 10268778631)) (node (lf 101716168335525) (lf 94568200896536) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630403) (lf 954857684640301100) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 14496522328) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190509587) (lf 10201096216) (lf 9445804941206451241048) (lf 46731190509587)) (node (lf 1071961176664260774) (lf 756690505747988508) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 9298023803242437673012) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415221) (lf 127552476479496) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 48929945346069) (lf 1135001675037114412) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957911) (lf 756691605259616286) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 7896161332227578953792) (lf 53332287348809) (lf 53332287348809)) (node (lf 3350935) (lf 108861181181966) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 108864805060676) (lf 4630585349)) (node (lf 125906229436549) (lf 14227767331) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559213) (lf 92365419806760) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 1107970729880502284) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 3260777) (lf 8560118003799113007142) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 7084369463003828371480) (lf 3154485291) (lf 3154485291)) (node (lf 47834058006599) (lf 11543511084) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943819) (lf 1071946881670430756) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525703317) (lf 878296495940796446) (lf 117108525703317) (lf 117108525703317)) (node (lf 92487031301390908245950482) (lf 783712102170083356) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762089264516544363790356) (lf 9298113875234985246772) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041811574325428) (lf 972852292208689160) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 119307280490633) (lf 1135014320159031342) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 95668115193886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 16912449608) (lf 761939) (lf 761939)) (node (lf 3326223) (lf 140747421515796) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 130857453863016) (lf 13221798021)) (node (lf 100616656707719) (lf 6346382606463792283672) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 783720898263105580) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 747682760227078164) (lf 7315693605) (lf 7315693605))) (node (node (lf 11611119757) (lf 3277173) (lf 972885277557686320) (lf 11611119757)) (node (lf 59926672416781) (lf 954846689524023320) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964745) (lf 9297978763947629002798) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135037413930598572) (lf 1044936279022436408) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 30238650343447) (lf 878296496611885096) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864341) (lf 100066027552796) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 100062001201206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658288700) (lf 8560262102494514708488) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 100062001127478) (lf 1286173) (lf 1286173)) (node (lf 101717107974297) (lf 864777994706092062) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728667) (lf 14362001486) (lf 1728667) (lf 1728667)) (node (lf 3490077) (lf 8560027923010472411158) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 9002758795676143108132) (lf 11208302727)) (node (lf 31339370061863) (lf 7895918115857467949080) (lf 31339370061863) (lf 31339370061863)) (node (lf 11806492703664705601584) (lf 7822239236948668891180) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7449944167) (lf 1071941933532561430) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722761) (lf 13087014947) (lf 7969885260326791331908) (lf 9597722761)) (node (lf 1062952877763625100) (lf 6346391615862070296604) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124496039062568972) (lf 11677581358) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2105583) (lf 1153040260453589080) (lf 2105583) (lf 2105583))) (node (node (lf 118207768879239) (lf 107213927022636) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002839869819446395028) (lf 963856087936253980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 105558217130048) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753462083774) (lf 7305649320498383061004) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 86441664369572064459407374) (lf 13087801408) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499755) (lf 963857187447881758) (lf 499755) (lf 499755)) (node (lf 16980353181) (lf 129752774959212) (lf 16980353181) (lf 16980353181)) (node (lf 3227943) (lf 134151425392676) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3195187) (lf 16375513136) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 116553870327843) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 810740298346299432) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 9396248588) (lf 827459) (lf 827459))) (node (node (lf 11342520453) (lf 3408225) (lf 9445705833427346587684) (lf 11342520453)) (node (lf 128105521160359) (lf 783709903281045528) (lf 128105521160359) (lf 128105521160359)) (node (lf 46734412161093) (lf 1135001672419475500) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621353597059760168) (lf 15973179502) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 46732801155093) (lf 878297595318222876) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941189365801) (lf 6641602571436743295004) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 954862082686812212) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 738665108900970504) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759285257) (lf 819750800632234030) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669479) (lf 6715389548831227346974) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 963875879816708160) (lf 53332287332377) (lf 53332287332377)) (node (lf 3547567) (lf 135249460641806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 135253084520516) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 1135023662652096579) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058205) (lf 11274928168) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 738675560569667598) (lf 1925315) (lf 1925315))) (node (node (lf 42334217674763) (lf 3195245) (lf 8560181054193896308774) (lf 42334217674763)) (node (lf 11745452171) (lf 819738701508034584) (lf 11745452171) (lf 11745452171)) (node (lf 98531217785703672605851654) (lf 7084360467899201519662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792478797) (lf 891803996086911014) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339626117) (lf 864777994370547742) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 95667980976156) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400518164) (lf 1135006070466150452) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13798700558169410289718) (lf 9445561702846107680776) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 972878684850667668) (lf 98961147322420) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339772813353) (lf 7896017198347805163550) (lf 31339772813353) (lf 31339772813353)) (node (lf 778323) (lf 138546787237964) (lf 778323) (lf 778323)) (node (lf 3277077) (lf 10066722838) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543577607) (lf 3375437) (lf 135255768875116) (lf 1543577607)) (node (lf 127005338427527) (lf 7084252369413516525592) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581247) (lf 783720899605282860) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 891797948303196180) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 3342711) (lf 1062958370958917680) (lf 25840603750411)) (node (lf 90673421238059478307651596) (lf 963853888912998424) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 864786792409727022) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958123) (lf 972885282054144068) (lf 1958123) (lf 1958123))) (node (node (lf 47832446984211) (lf 11274838056) (lf 47832446984211) (lf 47832446984211)) (node (lf 93091568025198314593337364) (lf 7896071240443822080028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 963870381587415094) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664395965) (lf 9445777875628221857800) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10478164998020038606860) (lf 105564055601216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288703145) (lf 7896071241543333707806) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 16912449614) (lf 6510321749) (lf 6510321749)) (node (lf 3440927) (lf 7969822184643240591382) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3539285) (lf 972867685371478052) (lf 13355835527)) (node (lf 57728185999399) (lf 756688305382555672) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115624304824) (lf 864785691690139692) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927751) (lf 11141079078) (lf 7449927751) (lf 7449927751))) (node (node (lf 9530605704) (lf 878296495538143256) (lf 9445624786226239815748) (lf 9530605704)) (node (lf 61026184060971) (lf 7084261378811794538524) (lf 61026184060971) (lf 61026184060971)) (node (lf 43435743043599) (lf 117659421818926) (lf 43435743043599) (lf 43435743043599)) (node (lf 2105577) (lf 1071986464089030764) (lf 2105577) (lf 2105577))) (node (node (lf 100615985488007) (lf 94568939372588) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772796967) (lf 954848889352650780) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 1135012667535720512) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105597) (lf 891789696731316236) (lf 2105597) (lf 2105597))) (node (node (lf 999903581552459918) (lf 116561319460936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516123) (lf 9298113863140357341214) (lf 516123) (lf 516123)) (node (lf 6510338127) (lf 10402988040) (lf 6510338127) (lf 6510338127)) (node (lf 3375405) (lf 101166210285606) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155655) (lf 3408175) (lf 129753513033766) (lf 155655)) (node (lf 417827) (lf 116553870311491) (lf 417827) (lf 417827)) (node (lf 1564861) (lf 1134993975838244894) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 828747552714588168) (lf 1827031) (lf 1827031))) (node (node (lf 40134926082057) (lf 3490135) (lf 7305739405685070168100) (lf 40134926082057)) (node (lf 31338833158153) (lf 6641602569237720039448) (lf 31338833158153) (lf 31338833158153)) (node (lf 140750441906360) (lf 9298023798844391161900) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577798375) (lf 13153894427) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 89620398833688) (lf 8560262136579375169606) (lf 12013707411)) (node (lf 61026049777679) (lf 711654509474201628) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339913230) (lf 819754093328646196) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 90169080578056) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900690) (lf 94564442988588) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93694038668630720082395158) (lf 10469769244) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076770979996205891734) (lf 12885524544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3187075) (lf 8707836057283482812428) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3408183) (lf 118759604551736) (lf 1335443)) (node (lf 125905692598437) (lf 639043) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094074925) (lf 100066832859176) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 882790748511567884) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3539297) (lf 882796790993518630) (lf 1006739467)) (node (lf 128105521160329) (lf 6715425574329711493144) (lf 128105521160329) (lf 128105521160329)) (node (lf 125908377182341) (lf 1135001672419491884) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257833) (lf 747687708499165220) (lf 15638257833) (lf 15638257833))) (node (node (lf 99516071190675) (lf 89620667432988) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369129474381430828) (lf 7822194192156302082076) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 46734814781461) (lf 954862082686828596) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 747672308155727880) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10330573028832560988168) (lf 95668451147822) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015642742935) (lf 7895981169550786134046) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564376788) (lf 138551351017536) (lf 14564376788) (lf 14564376788)) (node (lf 3260681) (lf 107762072190996) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 140750776959046) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 786499) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9298023808193998979228) (lf 11275075624) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8929278100447367282850) (lf 972862741193359374) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887652997285959254020) (lf 3244399) (lf 9003056034351061729318) (lf 9887652997285959254020)) (node (lf 26941055131685) (lf 7822284261949826400280) (lf 26941055131685) (lf 26941055131685)) (node (lf 126457193447558) (lf 9297969756748374245422) (lf 126457193447558) (lf 126457193447558)) (node (lf 16980484331) (lf 107762541953072) (lf 16980484331) (lf 16980484331))) (node (node (lf 7822122132367603810436) (lf 963857187447791646) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638579237) (lf 810733701276532764) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771093) (lf 7896071254737473241142) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 9002893888271801679880) (lf 16577781943) (lf 16577781943))) (node (node (lf 237595) (lf 13087703092) (lf 237595) (lf 237595)) (node (lf 35737953542185) (lf 819741998700740638) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 1135024762163740748) (lf 1810643) (lf 1810643)) (node (lf 3326231) (lf 129752439291926) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764852231) (lf 3539277) (lf 140753863966836) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 85772107743256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564847) (lf 810742496027377708) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 1071941933398343700) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593105864873598982) (lf 3391869) (lf 1153049056546455600) (lf 9961593105864873598982)) (node (lf 130304812884133) (lf 116558433779736) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 963865983540887598) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 1098986069003108379) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421443301523) (lf 810742501865848876) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973625493) (lf 85767142080540) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 9298113876334496874550) (lf 65426780905495) (lf 65426780905495)) (node (lf 1139544861982818492) (lf 107761535320076) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 990895282651873420) (lf 963875879145439267) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864792845495992488) (lf 86866653708318) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369941) (lf 138552693194836) (lf 8389369941) (lf 8389369941)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 12348489776) (lf 1106053)) (node (lf 1466531) (lf 1335372) (lf 1466531) (lf 1466531)) (node (lf 1564851) (lf 774711499985092648) (lf 1564851) (lf 1564851)) (node (lf 12987084341976450695256) (lf 1044920334828765192) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 79791760605869319544422404) (lf 3391835) (lf 9002893903664964468772) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 774702704026288152) (lf 57728186064937) (lf 57728186064937)) (node (lf 614467) (lf 11543314476) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 13288824902) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 107212585041944) (lf 9445777919608686968920) (lf 1220629)) (node (lf 131403384971407) (lf 7084306414808068325404) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933395) (lf 7896071253637961613364) (lf 5704933395) (lf 5704933395)) (node (lf 1108019665060905138) (lf 107761266884616) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1253401) (lf 11543273516) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 7084306415907579953182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348821) (lf 105559559356480) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 9529851918) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3178809) (lf 134152767569976) (lf 872488965)) (node (lf 99517413499013) (lf 116559172075604) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107757) (lf 963862685005971496) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 1062934733606715404) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3178857) (lf 1098969576328527910) (lf 13624254603)) (node (lf 1044936279962468488) (lf 810731502253277208) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1026937276495052932) (lf 9298113870836938735660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 891802896575283236) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 1134996726765027356) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 6641611578635998052380) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 1135006070466002996) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513849524) (lf 9445480638052814864392) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 119307280507017) (lf 11677491246) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925158) (lf 7822203200455068467230) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564376728) (lf 14227767368) (lf 14564376728) (lf 14564376728)) (node (lf 3293453) (lf 130851816718356) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 135254426697816) (lf 13221601413)) (node (lf 100617059377319) (lf 16912769148) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592287) (lf 6715398563727063498796) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 698140415546802196) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049483) (lf 3482023) (lf 1062950674377408560) (lf 95118293049483)) (node (lf 59926403964941) (lf 9298023787849274884120) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259987013) (lf 7896026214343152943150) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 130852286480432) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 13087522846) (lf 1237015) (lf 1237015)) (node (lf 64324987412517) (lf 819740899189112860) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 12214403126) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1007731) (lf 8707754990291166740488) (lf 1007731) (lf 1007731))) (node (node (lf 1302683) (lf 100060658950198) (lf 1302683) (lf 1302683)) (node (lf 11511025036863824265240) (lf 819742000042917918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1827019) (lf 14227767374) (lf 1827019) (lf 1827019)) (node (lf 3391773) (lf 6125057705276382412822) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79187223900077411688054791) (lf 3457359) (lf 7969741127546529169444) (lf 79187223900077411688054791)) (node (lf 31338833174565) (lf 711652309108768792) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806208975238779568176) (lf 9297969755648862617644) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 882790749182656534) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222791) (lf 3506557) (lf 8707836081472738623544) (lf 11745222791)) (node (lf 1062944631225090188) (lf 9298122867041077215256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 954858784151945262) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958125) (lf 1071965573368102982) (lf 1958125) (lf 1958125))) (node (node (lf 100615985504407) (lf 864785697394393132) (lf 100615985504407) (lf 100615985504407)) (node (lf 6936804533563976614036) (lf 10469605404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 12214599734) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753999085790) (lf 135249326424076) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 10551960965571011592206) (lf 105559559266368) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845361676440) (lf 10603823134) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369885) (lf 16912449632) (lf 8389369885) (lf 8389369885)) (node (lf 3326245) (lf 118758262374436) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 15570108464) (lf 1597573)) (node (lf 55528894341157) (lf 138549404860492) (lf 55528894341157) (lf 55528894341157)) (node (lf 1466523) (lf 783718698971414568) (lf 1466523) (lf 1466523)) (node (lf 1585337444088922200) (lf 698139315498287116) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 11342520455) (lf 3539291) (lf 8707836070477622345764) (lf 11342520455)) (node (lf 92919941079177) (lf 9297933715856727310360) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663171) (lf 963864884029259820) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 15570526312) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944596496389) (lf 13087473688) (lf 15944596496389) (lf 15944596496389)) (node (lf 1071952929991475342) (lf 92369446043676) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 963869282075738164) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 134149546344456) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759301641) (lf 1135001672419401772) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669491) (lf 92369580261406) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348761) (lf 954868680561950784) (lf 53332287348761) (lf 53332287348761)) (node (lf 3449251) (lf 127552879132686) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 118760409858116) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 14228414548) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559197) (lf 11274911784) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 698140415144149006) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 3309929) (lf 9445561719338782097446) (lf 1155085)) (node (lf 11745468587) (lf 819738700165857304) (lf 11745468587) (lf 11745468587)) (node (lf 56630687948871) (lf 1135001672419639340) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943787) (lf 1107975678689460260) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 783715955963707422) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 783712102304301084) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 963869282746941492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1044909887320358920) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007049) (lf 864790088998453300) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653868811560468630) (lf 7084360459103108497438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 116553870327884) (lf 761931) (lf 761931)) (node (lf 3522835) (lf 9002983966861419020308) (lf 3522835) (lf 3522835)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 135255500439656) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 6420169582758764707864) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575607) (lf 783720898397323308) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 85222083657748) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049477) (lf 3211639) (lf 1098986069003108400) (lf 95118293049477)) (node (lf 59926403915789) (lf 963853888912982040) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 864786791067549742) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 1071957876786708536) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 92369916100648) (lf 47830836387863) (lf 47830836387863)) (node (lf 64324987297813) (lf 9297978754052024352796) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834291348) (lf 12214435894) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 114852675792889672121417788) (lf 8707836055084459556872) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478020865789331144716) (lf 12215148598) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288719529) (lf 864777994974527518) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 1135024762163740750) (lf 1663131) (lf 1663131)) (node (lf 3522845) (lf 891795194289455126) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 9445480653445977653284) (lf 13355786375)) (node (lf 26940786663433) (lf 711652310450946072) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806492703664705568816) (lf 7896026213243641315372) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047274567) (lf 11007123492) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171597) (lf 734172511369134104) (lf 8560181070686570725444) (lf 1171597)) (node (lf 1433647) (lf 6420178592157042720796) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153036) (lf 1135002771931119662) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17248919785) (lf 1062977065811017832) (lf 17248919785) (lf 17248919785))) (node (node (lf 118209782161559) (lf 94563100622883) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 85768350056476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 954868679756546112) (lf 135804250415303) (lf 135804250415303)) (node (lf 135255903944894) (lf 7969732107153134878732) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 855771350710796430) (lf 1135012670153392192) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499739) (lf 10603839518) (lf 499739) (lf 499739)) (node (lf 138553297895580) (lf 130852286586990) (lf 138553297895580) (lf 138553297895580)) (node (lf 3260711) (lf 135250937036836) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 16509747248) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 116553870327875) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575925) (lf 98967321215016) (lf 4362575925) (lf 4362575925)) (node (lf 942183) (lf 738675560435449868) (lf 942183) (lf 942183))) (node (node (lf 92919001325701) (lf 3440993) (lf 8707908128071660404772) (lf 92919001325701)) (node (lf 128104447402121) (lf 7822203197156533583896) (lf 128104447402121) (lf 128104447402121)) (node (lf 55531042086981) (lf 954857684640317484) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282128667113555558440) (lf 16509747227) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46731190509573) (lf 810733698323603484) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737416622125) (lf 6715389547731715719196) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 963869282075770932) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576181) (lf 6789140484234552836104) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48929945329673) (lf 864786796906020910) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669463) (lf 7084324430306089467934) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 117660629778496) (lf 48933972287513) (lf 48933972287513)) (node (lf 3358983) (lf 90169885884436) (lf 3358983) (lf 3358983)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 140750642741316) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 117660831187030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091061) (lf 954855486422417448) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 747682759824424974) (lf 1925283) (lf 1925283))) (node (node (lf 24740957888517) (lf 3244397) (lf 8560262118987189125158) (lf 24740957888517)) (node (lf 15772016811) (lf 100065759117336) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 810743595539005486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792429645) (lf 1044926383417786406) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117108525670533) (lf 86866519416862) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308953267) (lf 9297942725255005323292) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 138550545711156) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 7305793433487435923464) (lf 16577880279) (lf 16577880279))) (node (node (lf 7969822186296669536392) (lf 98962489499700) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813337) (lf 810734800788160542) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 116554675683404) (lf 778315) (lf 778315)) (node (lf 3162391) (lf 101165136543766) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 140753327095916) (lf 2617319431)) (node (lf 127005875298439) (lf 702645109585575960) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819292335) (lf 95669054717996) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 972862741596012564) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863536651) (lf 3449251) (lf 1044953867785797680) (lf 43433863536651)) (node (lf 90673421238057828838834188) (lf 83569326800920) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 105564793733166) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943791) (lf 972885279906660420) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 13087604776) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 864776896805077020) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 100062001217590) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609204256988) (lf 78074720927756) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127663780156267462668) (lf 105558217089088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288703129) (lf 864777996316704798) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321741) (lf 117661971955796) (lf 6510321741) (lf 6510321741)) (node (lf 3473695) (lf 9002893895968383074326) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 1044925280483147812) (lf 11208417415)) (node (lf 57727112241161) (lf 756688306724732952) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 7822284272944942678060) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 393243) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 783715955561054232) (lf 8560262135479863541828) (lf 1543675923)) (node (lf 34637904994343) (lf 711654508132024348) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028197523471) (lf 9298122879135705120814) (lf 61028197523471) (lf 61028197523471)) (node (lf 140753462198504) (lf 1099008061853302892) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 118208171532423) (lf 107213927071788) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772796951) (lf 116558702215196) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 105558351380544) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050817) (lf 972854491231944716) (lf 17249050817) (lf 17249050817))) (node (node (lf 8191210140077751713934) (lf 1335368) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1007679) (lf 963857188119035934) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 9127813128) (lf 6510338079) (lf 6510338079)) (node (lf 3391789) (lf 107763280150566) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p34880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a062458035094546f60d591bca4ff124c93f52138f9e1f6a426d213109949fe02984aea4fb080c341824aa39f1a2c8e752198406065c1c09219012149ee1808248a4f30bdc079527790b249d412451f5809647d292dc4691173182c0fd47fb91721fea417c38106aa20bc92d527591321fe2939c6a123fe22ba2c4c3030491161e2c385cd0b1149c60419196a4df1694936c5150b0949ae382866b0c8d49a629684a2a267124c8995267870a496a45cc83d11721a72340c6810ace12fa932d24500c222dc04787a991321ea21dac1af00e6028a1d9c3b3081e0ed2931c65f0d5547e610091f8a4b7080c92d526188ba456a3d9c8d90f65497e009800f030549760078184a4b719e4034824a89871254261525991921f0a1bcc07d098d0dd61bc840906e945ce0419172a4af05c43048584a4ab04d42f98550a4a715dc2614d15a4a234542178c64a4a3109420f842118dd062e2e284630ee5061e0c5801b030d493e8338ff906ae3ed2781cf031e2e0d5c783524d8412013411b524b889e17fc8f05249820a051239ac71716fd1cbe39a862d0e5d491e4768801919e2002922c6770d41490e15a830aa48319bc11f523f8a7e176291ec7050e590e66382866b0e590e5e1cc8397083509a6230846504d148ee22f83aca47304140c2523790be23a44355235907a22e210ec20100720b5c10e5233820a052a918c14106e548be3828730a29b073c8a685d8a45304b4914522d841648ae34a82689053237c41444b1892619ac25885f30a9611e2914c5f308f1079e0e681e6a44f145c38748d391c6234a912c20d057200aa905c0612415488e89283e30289488634184bd891a12f290fc48d00da12fa46ac8c911a9487619b841aa437082c3488646a433092c90bc8a90f41485604687e78fce484e47187a2a42322cc40ac8d91029483e34f8249115222ba906c8e11021482e24684bd2413023442ac85511c21e82903c533240b23ac43cc8df10f1480e2498049095d11c622684708943122c25052018fca47fe47088549fe347fc900900504da3fc2900c28504f23f9a8ffcfe9202e09cc7fd51fd840208728fdc7070bb147e61a8864f007a087a417c3cf0fe2238441751f78e4e1d8a8fac105028d47ce27085df09e547c630584690ee944d62309134a3c3478430951ef8c0e1d243b951ed8ee20e7418d51eb8392114c0aa81f0a3d3072422a80e303e5470622691c0a3cf1c8c38e8646a3cb10bc3608756a3c718548f0c47509f7228c452884683f7073c0fd44f589ea16dc27d51df8bba166c30751dd88ba1dd28edc56d23b31e5c3ee51d7838e184c29781da829b1d8c3b287050cca191a0a4c14900260532243c209008e19b41b482a104791216243840709091e2e02984aa8f1300343c58788a3ab1ad427444cb8102132a3e4c8df0f91132e24a857f0d26132a8e9c4670eed474633084a8a39f082c1cd829d04cd4736327821ca35712548d551cb88c61dc28e4c5470b5513262bb84c8a38f1c141cf874aa38b0cfc20d51c3866e0eba8e0c42508e946fe8d88830a37b04140c444c5892a13128ddc4930412015401551b5a36a1a828dcc2b705d51eee47187ba918b238446251b79c9a17628dad1b1116146ce33780550959214644c8850a363238c3f351af8e0a1d2a262c579098946b634491a6a35715e42644107820e106a3f7c05106da052a3cac7950fdd02d60e980b49117232444551a9892a13128d3c495098d469634791a38d2e0c528cbc495232d1e763f186150f3a229a8d0c40b06314636010818c8fb346343ec519f8a0646763cc87dea33709a434891998d2a1dda8cbc697098d465634a8266a327082c1345191820a060a8c7c44103c921a6434918d91e6226a8c5c13f025a00aa8c4c129027200aa8c3c2b7063107962f981e4a30b12542655183892a1a5c265518184161a5c134517f886e120a8bec84f0f5b23643d6517b8872120a8b5c1cd22d545e647988688f7b23243de48bf91b222fa8bbc7050e55208e3ce8822a2eb238c42651738d2e099a8b8c89b10ff23cc43f486f8f9e22723ccc79910dd1ffe47487fea2df239c44e516d90fe23cc4724887914a221a3cbc7971105459e0e69166a2d710dc0f351699042237c3e851678bea11140f351659042237c4755163856e0c528b0c79b11dd457e05b86bb22ad457621a847ca2b70f7c8915159841a083c20d5157856e0bc28aac40b062944de3a69136a273112c89c5153a28211ca8a8c8410f9f23a43e7514f844610ec1754c91884a1084648514d821607ea40fc8e9103d452e24b84990bb14526286856ca28f0cdc8a2c2b70876106a8a1c1c70bde076a8a0c8e7108144fe21e813308f144f61858401071544ee1218ffaa2730cbc1c551378bde1d5289ac1cf02de07ea899c66b095d44c63f288a991c21fc2424c79d1091203e3ce880e8f0f1e1c45486269017233c4054d4f9a9e0eec68c480591e62012897c105005507f60e781fca25b14542a848e791d2239a895c83f225323cc3ec47e1914a1f82893c0b705e144961ee9123886611f2890c43b05d9447e2fe85ff17ed1e6e3cd87d483cb073409a81e4a23b18ec31981cf03f605c40b7874a88f307340f2447788f20fc423b511b838e178c21181da8c3307242ff844f03e1185e30c85b30c2d44661e1844b08ed445e35c84190bb1) (ReplayFast.packedGroup 6 0x1042679307043d484619b845f0761186e19292110c354c5e2e28584a62b18a411d53138876455a896c13b22594c460b5810ca61f09e41808c16a61b01cc0d680a2a6170a94023807526014c26331823aa60f46c44589244a60b14b4251530380ca0c0433c8328a6031a2c33192ff84ce099411e914704754bf620882f0a5f719bc11d52f9808e08da97bd1d125eb193c8da52bd8082128c10f852325794bce33c827f04914b16413838aa47304149629238a3370c448cd46b387b211f2172c2e50d6602b2978c45708fd4bbe40087b6a5db184c975c81d11394a560339241060a4a52974c33706dd4b9e34a8264a5cb0cfc91352e3857e191a970c6b7015b02b416152df88b6120a8bec653014e00ec16a80c922fa128296ec46308354b6e3e7911aa5b3102c0f34395872a062296bc8370f994b563479184a4e719dc25e864d24e54b4e23492d18c1607f2957c8af24894aae097810ca53f195c251529b86020922351c6a301c94a1e024927b8cc212b293bc6870d5549ae21b8478a117116c0fb507188c207da3c6c33902191a96838908b20da09e483c46a38f661e3230dc6a50c361a8a899c54b226549a603b91a891e701dc47952659d5e176290cd1e50c9a00fc45891750945483e2058478a3db0194180867904914796326869ea3af199c25651cd819600aa838d1cd20fe09d483851cd84fa0a3c835519b8d22099289cc7bd001923ce344918491d3178c8eb40e780ca039a471c4d724c9238613d921891bf118c8f648cf8cf2483a456c649250d22ae33e9276914b082c8cd48a389a64aaa44cc05b255d225e02f927a912b124c935468180da1a02449c06d2535224610091cc911f1d348f241db838e076a0f6c1c903d907ce0e481f28eb31d343ac421b8402086a110c201044108661008218843f080410f41dd838e07720efc1c703bd075e0e381d683b3071c0ec44a589161292446c3bb227107d60e481f483e307240f841ef839207ba123c203048d12fe24684be8493080c12447558e9a1d523abc74d0ead212e26c92688207212c08147e390961f8a3ebc84b0fad1f2e42587ca906b229441a4865914a228a41ec8a510c91e4e41e8792903320f440c47ab907a1eaa3c8c8990f21216644c88588f8b22643e247af91321eba431c8cf10c5208646f8820903b23a440e479f91d21e7a42fc8e910bd20de479883680df23cc037482591e6209219ac8e306691e3e470878e8f0b23843c24627915a189a439c8ab0c4d170e44b85c2907722442e148399126170a41bc88d0b8520d644a85c2903b223c2e1451390e6144a202c83b0809206e41b84048f6f20e4202479f906a101219ac81d06691e3e40d833482071edc081406f8f3e01ba006c78f00191e363c6800c8f0b1e1400647918f2200323c9c793001948360e6920ca4fb1a3c261524180ce4a7a910c06d24f90de624a837884d3082c13451f98412490210ec655043947560369220892f125c8ea51e98c0a47a28e8c28923f11e2e249878a898b020426251ab89264742290c081235504360e8810c85870834161426584160992131c20b04c513a624b84e883c307340f041e3839a078a0f4c1cd03d108fe104823e847b082411e4239841208e211dc2090475098610582608957124c2554343841e0d0a24cc4990a4108de104823683f3073c0fc41ff839e07fa0fbc1cf03ed44de2189136895b124c25644a9892612a28cac07f2329473e03f91cea59f118c8f75181810646028d9c49323654b3620a8411075d4b2e1f5843307d94b2628a8580a58f059c01552c581d200aa17ac5f302950bbe177840b05e949a601f9268a41f09e490752c380ee4b0634791a6a57f199c948514788be451a3eac7d5080a229441d52bd868a052a943c28f0d3d483e1018303241d20be13e882e8f8f4a1c3e3519584160eac8ca52bb8c9a491295cc20b073a1a54131528384164a0a929c69324a54ade44e887791d221da95ac345024549a6245864d24d14ace8a8846ea47f1a541ce91ae8a93152491f44a38916128a958c64b0d41092e101824aa4ef080c94f830724ed48ae03f820b075648aa8b9c20b22e5162610185889107170c44188df112145ce1cd9172a55f19e493d52ad8c9a19d434f52ab8c964912049c7050cd6024a941c695250548d63d592350d3d4a2691a87aa91b3213404748cd836649fa463d21701111ed60409288898f1a24260c49500ee131a126c59b15cd039e18086830406123427f92ab118e233446c883d10ae1fd43da84c1049a057c07352ab89fe4aa635686da917b238c45e52a791b2231a947c2d50ca613bc94752a58fe20c92194c20306514a8e0da927f808a028a464c6610a8a49fa419c8f3106610123e1c7c311921e9a950c45d0f02120a93dc20304ee49ea94fc67d09fe12f294ec43f06dd4a6e1c0927ca53311748925297841645ca2abc1a90145154e2a985c70aad12be24984aea52b03943d98856a41b17cc0f1432984920ca43f8d20d0fe14a4e345829f25091efe47087bea523124c02784aca51f1ab4362528d8e1a106a945c0ff02c54a2634491aaa4eb18dc31c802a8d0312341c2868124fa49d442c44c9892a1a1c26443a98e12106a1d1c3a30752106a943c83d11b9099e1058266a50b198435540938a960dac398409188ce106a000c0910002024a941c39d04cd)) (q (ReplayFast.packedGroup 6 0xb4c32a897b2942389c71480410de638b433b84cf236b0a148da8890a943124c01c84ef29421bcc77054a380c24dd2a50c2d3092a124c76c86550cee0a14448949fa36222c434e549d8c5e1254249949d05aa25ec2778ead1db208ec14b82991c123b8426b8974a93b07440e68e271c52387c329823b04d60a5414b82991c4a37e4716803509ba018433b869f116222dc8ba87a90946023c291818f033a051c70b549b9c6238bc324840d08320bc471181d10826074c71083150606258c1698e1f041246ec0158e27092a38a403684cf119d258e0e881d312ca258c015549985a6387aa4bc20b03a2074ca4b826b052237e4023802b0c5e08eaa4bc1d303a246ec71386750416486401584950c5e38a411d84cf052e1a7c6fc88b7006a01843d4808ca433074c0e891bb1c4e011c0288df91c2e137490c869f0a6222dc71987a90cda00040ce8e25052a524aa4ac15703dd47de2f8843f23ed524e1b48238a92303140ee548f849e0f6c157548d82760f840df548b8bbe03140ee9397280d522633386650a99521e3bd85e122a61d5aa42c44b070e11cc421c8291085520e35a85d8a903178c9d9547fa2ce012ca24417f82f605fc015547d8b0e162c28a85b0a8f70af418c54078bbe501aa3cc6cd0d8e191aa3bc71f0e4a191aa3ac4610c1206040fd54738c6a18a4398547188c205bc0fb546f8c1205c40fc546d8a061e64442546b8c1205c40fd546988c205f40fb546790de184aa32c1f328c71f6430954518b4a5142a30c24f062d517e2228762a8bb14342c98536a81f17d4a0754498bea5122a2bc421063e515a399c63b0e65512e2fa944aa8b70f6c18dc25505510c5e18d8411062d516609a920ca85710f4a15488f8bbe4edc4475457856a0b72a2ac50d106d514e372944ca8631d24a185451826a153a99ec5e52679513e22f824f259a0c52a26c4670ee9512e0999449888a11e2a23c0f70631511643187dea8871a5413154418e2e0d72a1fc779090950f622e847ca877147408646b3886e1acaa1cc4390ec950de21983df090150d603d8260a867031416e5405a80a23aaa18c177076150be410835aa85b181c8ee542b82660782407c30b101e14129e2c10f278950a622c915aa84f10b49ce87170fae23c4a0854258e1612628c8c39b00fe4642a11c43327451ff641987fd05b55076a0e830aa84301fc130541f8cd208e2413c79f104e0e1aa0ec7e110190d361a681dea83750448b081dea83313dc2df860ea82f093c18a54158f061212a09c66d0cd21d9aa08c6c10bd61d62a07c4450ec950362f5888ea81711140f2540988020b1c1ad53b18e2e4ec2a03c4e109ed501643c8536a807096491d54018e821d1c9ffc6cf0d92191a359c4570d654ff621587170ea94fee22080d503c204940988095014248949ea53f581a64fd29fcc2b708ce0c629fbc22306dd4fd6066802aa7e7088c15453f1866e0dca9f7c667095d20d641a88eea7db09541d653eba2821d5a9f4d39309e14f9e27084f0a76310ac9d88754a7cb20a43ee53e38cd612b29f0c69104c54f7e3728467062a4f7603d8318a7b7146408653d984e242b29ebc7d710f94f5606a81e105e20bac09893d483eb181407181f4a7ab19a411e53d388ba10d43bf8482a7a310c42f786bb0ead4f3e0998372a79b088c1b853cb886a4e8a9e4c5150b054f1e06a9166a78b1c441b953c384860e229e0c0d503c14efe2708504a77b04ec1b953bb80f600aa9dcc6d10ec94ede47788650c1d46768ce8504a76b1a4c26153b38232076a9d8d16506b94ebe0718504a75b0ddc9d5c41505d94ea620882eca74f050423c53a590f214ca9d1c45909054e861978832a73f0d3c16f539d884e1794062812103bd4e6e1f18484a7331a2c131480f901e21c29cbc8630fa54e5634984c0a72720f447753918cda08e29c7c4e90bb14e3606a81e6a717014c8eb512388ae0f44891538980a208da9c3c24f06254e163318238a70708e411b8629001e09929c0c08123514dfe32d931ea6fb198c023823aa6f70a0498f51bfa6620d4c8df537980b60222897c079225d4dde3418248a6eb485498f5353a6a6106a3f7c5470fdd4dce019921526b51ede185880b0f6d4dc6327869ea6df01f4960529f8a624a7a272d17500be080c01a864d0f12128c25084e50bca14143cc8838a33701ec8cd536d8cf21a829b5c43708f94da601884db26094d9e026823a84330d4410c5365850619641ab80890fce087a99dc05126754af632d92bca6c718240fe536180fe0e6c133436d80a219b41b6823ca6bf22042b4535d809e12aa9adc64f263d4d1e3379346892f115c8ad40af815e125a9acc84108e54d5e33b84d700664d563279342a6a71adc1615351806a023a9a7c63b0c561cc29a6c02f2697016c04653498af2460a9a3c055095d4d160178675268748d404652918cc24a429a0c055260144ce0299132a67f128c25085e50a1a4cf627b886310714c0614c93008b1319fc2c4533b8546198c99cc36704794cde04191aca6630d4c99853358cb61282999c68906f14cc632c821ea65f0cdc1d851bfa37e0f3a3fbc7bd0fed4cb6046921704914cae34593298cc61aaa993c6890d554c9634586aaa6471a5c132532180ea028a98fc03905a247f298ec03f06a2087a1dac047054a0ed298dc87910754c66336823ca60f) (q (ReplayFast.packedGroup 6 0x22f43d4928f1d5a014c72984c90112018433d44c983a2073c0c7819d03223aac735839b0305131626284c91ced1e562ff94648cf70de493246738ce61a5c3458eaf1d62018432484d7268513263ca84c5099209ac7018283050a09943458e0e899313242628e9d12fe08743f4881512c6074c0e780f31c7113263ca840d08320bc449a84c51d3a25fc2e585d10bae175488b802d1c3e37e432a828323fa1f9445489530992388402f858889931ab470f8655005a0a0c8fe91b111621fb43d487e50f7e080400a801712e638b4345829d232638944d08e27091613243c387010d52191a264c67b0cfa38d471484c9266638ac70a81a326f126867128e1f0402005400b840d082e014c3308e1706de191c1a8870112d21e1c33d87411c6925ce33a869f09ba135c26f8e271c5238ac02993492306460470b8e190ab20dec4b2c05d03224a2a4a9c40d08320bc40e981cf136a302a3cace1b126a0124206841905e2131474e897f0f2a254c10e87e9117e2054947896301f2390a4b1c3050649254e0248ead115b13bc04e8c0e8f2b012413587951d5a13bc62a8303115a3a9a3cac26b00920a14136879509de3b8436d8eba8f2b09b432a826b008a1ab401681cd16461b144618795013622b41108a8d023239523f8c1110f2113162628e9c8db71a2c13244c583a607448dd893500a2011c016840d08320bc435686db0fe2389c6fc8e170ca6131471082650ce61a2c71682912431131613b84c48fe3074c0e782d50fe213bc62a88ad01e625f2456c5d10826466413247f185aa38243f88ebb04ca1a5c3458ed91dc2018426b864905224d123f8c30304ee302a36dc051008e074c0e891bb005a09ac11486db05aa254c7048e5b115a3aec181867f00be0c943f88248915b09ac0e981d123760a5414c8ed11dc2067433a8963115a4a2400049638826105c26b84df1db23b748c091830d2e14842bb83b092a70b540e684ef0ca64a3c62a8b2318ce23041818851094212940908e551bf60a6426e8e628db709ac3568051008e074c0e891bb005a389c6fc8e170ca6131471082991c5a19d490c44c583a6073c181867f00be09243f987f50ff245d495387a926d21b6c71580f31c2a13fc9bc8e290322131470c4935881a106417881d10826074c49a8963041208448dd895312ca00ac24a8973134a0b54a4e8e311c4e38a4710949b062a0c0c71682a51bf213444d049a5892a10640e684131c5e3bf47718eed1bea0c547608303134a031448e4df58cfa00ec13582970532384477b84d100c252a24b9ce99081a106417881d303a2258c104802b12ca084449a8413293a0c547024963926a103420c82f103a2104c0e9897312fe258c18a820b132200aa4b1c97f03a2074c4b18df51c0a3bf475983031d82082c0158637294a099477b826b294538164b181d3039e03cc0e881d312fa082c01584931dfd37d64b181d3039e38c44dac30501e638524bfc97f293238ba4bfc2d105aa3aca4bec97d060a0c04761497d8bae17442e585d51c7e0c0c8db497983a6073c0794973881a10641788ecd12e6388a49ac40d08320bc449a8ecd1c4625944b9cea905ae07440e9897909de37d476349659c463b34206841905e207440e982092376254c0158ec7092a13bc76489fb099e134476582a51c09254e0e881d312a524d64b2840d08320bc4a5081d103a624d416982d51c3e0824015862f047609ac16a84951c52074c0e882d31c3e46ec7138e210832104c4be83131c2a25cc18086c1134925f6036868301f237e401a84d112a925ce7108419081a104c2e583131c2a0c0437a8765136925560e981cf01e60bdc996493592ca103420c82f1294207440e98e4b12fa24d407c826b1c06254e11d82090c5e00aa49ac40d08320bc4a5089651c9625f44bc80db0dae074420981d3039e03e44a98209005618bc4bf893512aa08fc30284e1224a14144b98871089e1f8c0f9495383a2074c4a9802b24f225524a9c95324f31bcc1564e65884625ee227847292f307440e9897912f600aa4bec41903a2104c0e981cf0626258c77f802b12fa24c473289789dff073c4bf897b126a39960718e4309de3852701ce6504da0a0c7014e659d4e09dc7004e4b83a607446fac493005618c42564965881a106417894a103a2074c4b2802b0c6237d42568ee29beb3b041048eb304da38bc31c937f0fca22a46fa91a71dd937d60e981cf0d0601b46fa4965881a106417894a11d8238bc36b81d3039e124c24a8ee31dda00ec341806d12ca3acc168865b04da47f472587e492cb3b0424a8eed00da1a0c2498ee3007618bc0e981cf047608fc13589651dee0a9470884d1011a1e84725c8a91beb4a6c12492791c9525961358ec1092a3bb4036868309263b8c01d8df5083207140e68413099e19347328eff10a2216425184a1097a12fc2f284eb0a1a180440e886b0a0a036c1808313123a03144b24eff8ff247b407c8e4a9ccb124c77184951dda133c34d826b1d8201b401d8e11055e0d9c1b4808d1cca3bfc3d19175253d52860e881d3041600ac24984950c5e52847178ee31dda00eca538eb3047609ac14b82991c223bdc26e80610cee52a63269342a94f0b44a5286f31ded528e2498ee30cb60b4401d84951dda255414f8e1109a2528aa52c4951dda124c77184cf12e952862498495293a) (ReplayFast.packedGroup 6 0x2a403d807f1d92390425e84ff0dde3b3a311c6231d960a2c754462385220a0c75844179c2a37f2072c6af1c0209ac20b85d51c221a446fa9361097a0a441418eeb1c9239cc758848d00c219a474780a91c5a007c007802f014e486c11e836706d2398c38780ff25720bdc07287b10f661e2442b86231cbe46cc77044bd9c0237d41358e2f1cda3b24765884d051619dc75484bd0cd23a3c42d80a91c461eac007802f0116204c0c88e569beb37d414982911d8937d66fa8eca9d1f01347474eaf8832104c95c93dd25053aae0bb81bc9d1f19a4174823a8087003c02180a89c1307440e98e088acf159c6784e1581f602a403a86f91c293a2633782ac9cd70a8c993424784ee0c040cb838126f2485c1234e5f89a212f272cc1d103a6082c041802a9cab196c020921523f9394e138808c898b13148d34e4d801e03ca725c07b01e5391e2f784310ead39168f48e37a25611ca717cecb09ae3b22715c4130ba21dd2713c4dd09be3b7270fc0832645386e420846e908b20044224e159d023a5c13c8e7a9c27038c71c4e119c223ae41488ebe9c2309dc13f8eca902f205c49a4e0f86064a942c44e0ba272048a275c4eb106d38263178631005502a60548c678ba2104c3778c669c0f199c02484ac849309247444e05899e4aea701d2f51269087675383011c79086610e82189c03174420986eb0dee1dd26fdce5f034639626fcc08d242e1622463c05f118e16226fac28d1da937ce34387769be300bc01a8e26974344c42c44b0da5822c3426e84d717412c3670584cf1c1126d64da8b0c992f0a442eb85d10b9617549328eef0c9e4d6c33a949e98cf1bec3ba4c558832104c0e981cf01e6468c1bc48999c9a399c73a889901fe0644761816306f6464a607c05b00ba391c2908e3697434b0476c49b5a32e0ab24d2c5a5230925fe45e8e6e92f33b644b98eac92ef18ec36a497380c24d5a4aac06d119d254e27f9294926b0a149ad48cb80c212fa461c6af243522f60e881cf0af20612456c22f05d52136030805f00ba3b2475c91731cd9204e135829305163b1499c8ea88ce709ec0d1808e898b07440e99274864f18cc36a43118cc24c9210ec7e7011102a674080a91d31032602e81910111031e05380c88153103420c82f1126a02a40638dfd043a012474482d50ce5092674784cf1d2d08760168df90092011c713897f1c3e08743798e2c843b194c1428891236222c49608e29099e4912063ce1b015224d4016840d08320bc4262881300c2031c1938e4912f20bdc1888ebf04ee1a0c12489550fe613448d88ee1043a0154758432780c2192414884d70cee4d0a063c061091a0b5401680a7109a0c9c770805500a63ac47318201050608743f287e90fda1e143d687a9018e0444044432789a20c9a426c6490522135c33b92352699204e01692c105aa3bac148884d0f461fcc409832505ee22b40298e5d12f239148f693791d7a06440ce8691232639c41cd8ed2915b3b6427784dd1911213632485d703a217442e585d503a645d48d8821d24ca46ec76c84ef09ba1282339c4ef1935186e426808c8a4f074c0e7831101e5131637980a8864f13bc8be40a9926a005400b840d08320bc42eb85d10826172c20b85d5222e131418a861b04d60c9c1418291051a19cc0548eb51df2149c76b4673882e175470f8e2d1c4a149e331868b250622b2054c5cb0bae24d42e885d5222e106420984c5062a186c135832705060a441468527063200b400a8017081a0bc43398e97015213bc9998ed881531a2c0548ead1db22066331932681530b540e78ba1039a2c8c0e28653251e230446187af10a2206425280a9234e37ca339c6731dc2194c94784ef09a21c064608851094119ce33e848d05aa1ab434586731d563b443318653251e13bc32388bb12ee1c043c346738d16105c2ea91cf250619cc33188ad8c8e524c38746738ba212cc2ea858b1d5a39ac75b84ef0ace325a293c015002e105c2ea80551d62149c75543278c3609ac20c8413098a0c542e585d10bae175488b8935002a005c20b8673064e126c45682850502383c70385278d161984941864724c61c3a193c6731bf20b546f8840d08320bc449a8413098a0c6474e802d038a07340e78e090ca64a3c27788c111862c8c5d087af10a2206425280a98bd2036c17b80c9064e324c054844f084618140f987db0f9e207429381da8ce7106420984c501f20c6230dc419098a0bdc49a840d05e2186c0168673117a37e402480471c4e25fc70f8653119522f616a8325102622f48d8928f043a22b6456805500923802456ce09008e3ab2339ce311c260b5402488ad1dc9186e20c8413098a0c5418c82f7126a00b430d897f0ce61954465d1fd102f1fa440a83248c37106420984c5062a0c6449a840d05e2186a3d2c8591195186e02881d303a246ec17b802d039e254c30d87a512e60b541928813102e22f43d4928f0112396c0c78191033a39bc76889a18736497a4b9ce2709a225ca3d2c1d303a246ec04687a30f4a45d440a832505aa389c70b8653253e38cca4b8e2d05321a2c931461b85ee38c477282d509de303c14c8ef909ba186a4a9c1d303a246ec030897312a619ec77749738cf638a24a9c2d5064a204c45e928f1db219ee34b83788ce700b42eb85d10b9617544bf8e1f1d6a19cc1928813102e)))) (q (q (ReplayFast.packedGroup 6 0x182c8f8884b226a1a343a54df588b651aa6f8c5ed2921325e2f692b3292131562f6847322a2524260bd1b3257e0baa607c47903ce02ac8c54b0d886217bc3e788e703b64f1489b4a5f8bce046c21881da936b093c91d49a181aa50aa4bfc78123b925f60aa861892f317ec2f1861292e7476c0f849538822101c17648e3887a0792470c0a7006e382a45ec60302ae07c2455d15508fd226606d81f2912f1e0c8bd48578b1e4522426c45f270d212e30584690ee5204e27085e50b851efe0b7846107591ece20a840904460bb23d8c315063202ac9dd468188764eac1b846238bde07722eac07b2459174623386e50ee1159e30287730ede112436b919d03e5158e11182b08a4f11a40fb43fb8802112c1fd846e8a43112c18f82b508de10141fdc37d06110ba602682e9047d0e3e01a864d11c619dc3269245006a22c4457917523fe128c2c988ca871b0e3c1fd838c89cb1ab436c44c98c0a467c0f7426984d207ea262c6010a1a51b42b544bd80be4bca20bd17523624af2209c0410cb6128a125c073020a06a40c4421d82ae05645e8415d83a2074c0ae40e580f203ca021c3e30551000e10e800300ee010c2624003800637f412580e51d3210642098e0701f602a403a8071062612f420b8e80897b01c471c441780ea092473d8097261d092e0728e96843b000c6fe41c58082196c8fe4003800603967008e988127196c98e4003810a039474c8419039a104c0498003257e1ec474b84d709ba389c76c81c5001e00b4025804d161a396c7568ee518aa0c643278e4300b60c144da821d0112231c3d187a11d7646c43df86972306460410f85210ab20dec08981631cdd08760c7819112fd071624a80e51d3207340e98e5901b23aec07b82c505d219e47218ead112e00cc898889082bb0824026802a80073a5c04980851d32000c24a81c5005a00d401980311cb24afc0ae41c59d321bbc0498003038a1254072821d1cb2013c025804d0495087604981c501ca3a6495f8ebb01ee017c0468ec712fa12f20e2c0030126039474c81cd03a6126c0e28417001e016403e86ef01b20b14174808d1caa3aa410e84bc882f3a6437781c50c9a126c001849501260214072841908260c5420b8eb91d9e017c264804d055a31543118c16899303940e881cd03a600ac06c8209058a3954754441781ee25f420b805b011a12f63d087a9115222dc9798566882f38fc25e805f119d07160498003092a3964026804b0c9a039474c8417038a4ab43778e66838b039400184951cb2024c025804d0c9a105c27287a30f4245d48d888a90f7e128c42587b30106125472c804d0c9a071402580850832073420984c90632387c8c082b107b60e6c2938ea9043e048452f45278d2e303c04192ad113215648c144c981b61322272c4951cb2012c026864d082e1a5c041808d0002016c0cf8c0f0a4e132695684bd8bae17442e585d501ee46da20bc00f039e22c445b917523621ea4251808d000201740c781c51c9e268445e8dfa838b0714264424b839e3ab472d864f1dca19d434f88b1116e46c43d491d100020324768818f134239ba0e2c11d043d05767568e5b0cd23a3c174823f06ce0aba001c7b3012603940e881cd039e0574105824b000607147778675082e4ab432688b1116e45d43d484a3011a0004291805900ba063c738818307363b4c0ce91f51cb9105e0728e9903a2074c76c8493009e00ac2b1805926a907160728e99039a074c0308677241602343d187a10f5245d48d891ff116e12fc20b81c509ca224416280d8838b37dc30080b7038a013c0268ee51d6a193499a84e1267d105e0728e9909fe4ab44b98417009e01344bc441781ee12f2001c20b01ca3a640e881cd03a600b40018035006613942b18953097a01ec0158493082e25e22b1c5d7039a17442e585d503a6105c93244e5839a074c20b8eb4897b07340e984171c79092e04980e51d3207340e980f7102600b425e415d812603940ae805f04963b2476788ab01ee390225ec0331d52105e17480d8849705740498e9d00be03940e681d30b12383c3fc82c50f52023401680d882bb024c0728e99039a074c75e89731d4e0ba402680d88127039474c80a9001e016425e841700f61ecc42680931c4200bc04687a9116e475c2b3409381ca02a420b807b0f663a6425e884d10ae01e402c867902ba37c401780311c4638a470c86811c62385c4aa88e10c9638940498e3282bb19e40548059001e039474c808d0f421ea445488b725e6057418191d723ca3b1a0aec0a900b2039433c808d0f4222a412591ff0f4601e406d800f1d3207147778e751bee123490584bf0c02158c0ae91d709ca3b9242bc0a900b23b2c7168ebf1df200bc6fc484d8152003c42b8c97109a3baa64bc4d7192d1a067168e191c4238d426b8680992f13748d98ed890b71a0c44b48578152003c717884d1dd638a43778c96909b135c26891d71dc1204e7178ec91c823b2c767867509fe482a3d9c6ef1d311ec676584dd1d8d188e1838e408acf3afc76192ad1d7512f6054807d082f021407e40e59d3209ac70084171c22188c74780a9010609ac70084170c463a3c0548df51c2201ec03f84190ba2104c2ea84bd05223bac7398e490f62039475783191df2162c77d83050acd1ec677584ff0dde3be225ece01082e384413586231d1e) (ReplayFast.packedGroup 6 0x167e2cf8af0a3b7476c6d14bff82b205545ff54b78c7618cc3a54235846a0dd2a5ad44d0ee2181ca59c6950e9552c603f8316a95f08341058314a8070964a018079062d52b63038776a95710f475e814126cd491e1b7949904750b7e92382dea953094c18b417d82fa05e401554a7a94e01fc18954a786320c4c3488266a94b10cc95053d9a7b238029eec5f5039a503c9ee86af23e14c0e21e813d2605528e2108474a9431c9c8db549d8fba526e3e481a4941b2824506802aa6cf52649b3836ea9330dbc3368372a6ab11849aa4eb1866e3ac2a4bc10f28914eee30185932775525615582b100ea464aa49c241075d4bee09b92faa92301e40c1548b886650f2a43c2b505b151b6300917910fe517e28285c10ad9516e8a08474a8a3450489b534d866e4d32a18c609030207faa0ec749265d42b614490aca7571f5c9d55411a6ee0ec2973d3b325ce0ec2a04c5c50a9d4da69b48f0d1ffa09fc81453fb8c16452a6f9c6851be54f661b59448a6c3454423949738a1a180c4b9506b8bd24fea78ecf1d20fe4f6479b4f1d9e3a09fc145906a94ff29fc9b08c28a7fb17a421193fb8236076a9f6c17328050d8e20a836305d94f7642591f10c161a349825323a646368a9d4d3a908fd4f3e79d90b104e2420a78ecf1d04e63c9a9e6c0170052051a240c45b09014d869b08d6ea78b10ec39286d30ec14f0e2189142a77714344b948998c0622627aecf2f1e7609e47ae53b3866e0eb255ec43115794eae4788758a74f07ec03c81fca03710ec09e80d703c10c1e7fd8f8f060e406a9bec43b26f94e363958370a70f1a9c3235343a6863cba9bec2310cbe0dc29bbc69500f609929bac6870ee14dce9b9828704f63f9a9b9cf0904de3c1a9b4d36904fa09ec78a5369a00a0a4c7845365904a1f329b0c3c515e14cfe99f807303114d6e9f094430ee14d5e03a826687234f941c8535582fa4fb28aac46722a939ce3678e72a293164c8a4534d83020ec29a4c15507154d160a781fa8b3f36cc2cf8de29d7b17cc75e53439e4a09cc7ae4eff88960f0c2394abda28644dc0878efe94ff29fc1e683c3184929fe55e83c114fd2296305846911494cfe19c810506dd4cd620a8376a27b182c8f8884b03f607f436b8737029e036c89e532d884a1d52992c7490eed4c8e57883cd188d0fd61fa846ea63b04ec1ba530f84460bba755c3d51d554c1e37491d2a2ab1ba43739154a60b452c0a6530384520dba97dc22906e94bd623386e9062a1a5475f52f38dba3b12971c13706dd4b4636b87371d7d4b1e0d881faa57b169c0e152bb896a404a95cc20f22e54ace15b84670dca174477e869522c54ab637291f0a553096c8b152a5a2c2188a94fc5db227d4a6e15d841aa52b05b4963528b88d2036c968527982ce4f6a340c2230d761c44340521b904a201412183c1243549562d2851524a949d62f78756a4e7074419c9144a46b17bc218923503b54996117813706e9494e3bc940ca46b458489b5231a8ae20043e9522d988e0f046b7521ba7861004184521980fe099290ac60b2269482e2fb85d8a3f337a42c98de2a3eb1cac1b951ed825604f401551e58c0a47aa8edcd6f07862bc28e8d15108e946ee1ba8e0b0aa546de21e9230a347057c7df48a5914a01ec9685199848642928cbc4150816106477b4aeb95d6057c53b5191882a102c1b85183824e00aa8a6c1fb229a06228becabd1ad2055c5e7517b86761c3a4c4c9851312191a5b6c5eb0bde2db28b9c3390055455621d914522b20cec3235139a3d21154a0e51178f9a44a40f94e8f9d1e0dda77fc71106ed3aee3a38eba9dfb0c5477683189df710f40e683371df3119c3a387411def4564971841a9ddf113c2258bce9dc711347714eed80f6099a775c3ed1dcb088c1564ee388963342770c33b08353b7631686290e950bce17983769db3106c8ac82bb0c8d3b5e03f88a49dab08c41774ed39c6e47aa768d12b08dd3b3e02784ae9d9b00840c44ecb8e16191a764c2431e163fec763c07504c13b1605882c29d8708bc1774ec186be106a75fc60b08d21dda75ec14103d13aee3a08646981f17cc6074eb98896454a75bc84908e53ad630181f29d671b9437f4eb188c2106a757c2230f660dba756c14f03793aa615d86b89d4f1f8c4094e21887a388274ec15f0c0607c274cc43b04461ecc1bb4e97857a213273dc3cd08ed0bce20a82f2900720f44014e75887a11e2739c43b046239c615b82ec8dbf1b7c37186469cdf0a0c9ba4e6d93424fea733c03d26c937de6fa8df691571164455438f899e0e3a463c277118d091e02f82469cc71094a434e5f885a522a339c05f0ce5397621394089cb70a149b94e598cb64c1a72bc2792605395626792729c9f19ac25448578bf6215a724c4632861390e04c945a9c831454a284e3f8c065252064c031019138f621e93ce9c7310a49d94e3588764f32719c03f26090e5608483948397019494d41038396040a289c4910a251e3e103878e866b081c19a482f832620ba6f8c42d1be1188e21886229c63010499a4e2f80da4dda716c5e727f938a601f929e9c4f06ac8c84e25885e5042711c441271938862f993a69c3309e48f64e17892a494a70ac4ff0cfa0c149544e11886e0792174c66905d1382e02a92fa9c0317d4a2f4dfd854a4df26fdc083230537e602a91f89bef)) (q (ReplayFast.packedGroup 6 0x133c7a550f589ae137487a55c98bbe17746c055c78bbe177467253118a3a4c4233fd1b309521e2c3358374865319fc19455c5a256528a563d5c5158e165c6ca55c58b3a163c56455c38bc6177c2ee8b68ab832fec2c78c0086c710ec1b155bf885a0c8c64b55bd887e51dc3b355bba0fa42ac1388f3492ef18b44bb4f2b887a4ae41b98371041247b2790d5bb1e5609b479055bb850609dc83755b9ab1a25eaadbd22b0b0156d60a78ec084d31a549158268ab370824acd41ef8bfe1e740f755b3a9960362ad8cbd72b5f2e7c6f88afcab5b2e9c60186c117d556ae19b846307594aae19c92aaa6230ce498843278c520c9aa31c5ff28c607baad4c44f08e9569e3948370ab4b17842f185df16e1489e3909226ab47103c9135559aab2165c2d08db0ab43522436a559f9d7e11a426581fa9db310ec76c416582d205925c0c5e10bc617745c0559d9b0e32146f88b60a307012c8c1559b84160aa2accc7cf1be1565e22a8cd6ab2b0c7478e559386423c729d6c43b2759564633384a89d9f199c767558f881e101c1bb556586720dda7afcbe12aca2e5a1d7c4630e820eba644cf971f323e547c98f5f099e0b542778c88ab1b108c21084251659562e3ec81f09d8317fca3181f086cb0d9476052dd866e4b728bbcedd22ed56262bd81faab0f5554576858f15cd56160ab8fc4ab0710542058376ab0355746cf557f8b3a16846d7557da68e0ddaabdc66324ed4ece03c807b276555e62f085df17e155de2f085df1b9955d62f085df1b1155ce21e81cd22e745648b9841aa0130c141809008aae318d4314872aa71b0824107938ca8b71094a2d932caadf29e42ce8bfaa71b190c318938c9eff3dfc16b907caadb17fc227956b8c2a1f640f95569887a073431d8ec51dc1559e6cc859b1af555961e08bd08713112c1c45563959a16746cc55619c6e07caaafc4550f29370e2f085df0bba370aaaec58f1b31556e2e3810ca8cb17fc2279464aab32bb42ca8ad0aaaf0dcc38291f5a93247d2aaac5970b3a377aaa9c5fb0ad155462cb8d9e9d9b0064766554f8c8218dc3a5554d8be6388aaa5d2131d3955266f891512945551e320862f0e6155160e78fc703fd53562f891e70ec549d621887cf11ce188c93a80b729a9550e926938903c1550609a81e8a2fb095c1574aeb95d645f29a4c453269154fe25685529c8317cc72047e7811e1f9c8fe4fc78212106a5ffc7531f8d2bae5ff8aeaa6a7008419e9352aa7b11a40e6844522b24f72a9dc0d72a7304c40f05537873e0fa2084c3a50211210e2258842aa6b06b40fd55338c0e1dd2765d14b1d961762917d22f0ee554c608d8d30aa5f01440e147b78c0e5132084c1090f6d54b66988aaf0b2634daa95c3e10452027c15447b78e1a0d0a16cc32f0852071c15a845106161edc40388090b721f3c3ff882903be0b641a8838aaa530cbc9f2c45327c9549e1098c28aa4b071c0e48b06a5e705a49795523884a0eec7169141a28211c2977c3d909090d1e0e3834725de077aa76c15529d954861e38da2aa3f09fc8584b7d82322df2936c60924d954767fc941fa722507c3b0551b84263fa2a67c32f299d546620f835caa2f10943ab4f379e6a3cdc2698f32870f0be41c353498fba20a49a45515856a109c3cf5349865e0efc9a4551388561d621a7c0110042052a16dc7ff0f3e0d3c16d54938fb61f7c3cf880b065a524c18452df886e4b7aa78d4f11a7554461dd8ed0aa1f110c20d550da2861f6aa85c22705dd210e1dd8842a70f1aa49c354cf8852533ca6f550988ba53d2a83c3bf0715535635d82ee8e131c2439647d59c72114419787d4a99b10a408c94d51c7151063a4926ea2d310a4a6f916928815316a668760a4bf2d7c56594c502323efc92f8fa4a9e7368ca798d6ea4bf497c92443af867e0eba1adc32f06b5521637782ee8a3f147c3874161865e05820b2c51f021905861dd9484800f05940038160aa0b1f3ca6f4b7d823a2df2a81d4df22c238b2a80c3c926c238e2a7fc225013e0ac2a7ed1431d6d53ee104820b0555533e09094cea9f30cf41d854f788b653d621a8482a9e70eec69d542f82ae0692167c2cf1065206ea17881aa9e3368c1e48af0a64b118c992543188c250c2977c35106924bbc16c4347884e0d1aa77c45b112d53ae8958e9c909b53ac42654ed88a62094894838703da090406d8312a9d710544da549b8f021212a08d49b0fa1450e2189142a5e70cf44da430f861e4bca1a3c7cd0fa620cc400834688030c54205847c868f10041a382d8858f0b1c20247bfa8e205bca0887bea9d3096418954e7867a106aa72c2b722ae0bb402694e38cc608f2a70c66305dd450e3e788e722860d5489b484390862232a20c1212881210e421846ea9bf10a42f4812103b5537642094db889611ca8afc4310bde1f3c473915e9d3b114c74e54d98c521cb28afc62322be1d5aa6bd44327c21ddaa6ac7d110420d629f2c15f0c060e2c9f281f0a9a720843ee54d18cbe1cb222cc45908fd533e8b4835ca75717bc21893ab0c45533617882ed2633013498c54cb809a012c1b754c98efa4ab2a63d2131be153165ef8acb02aa3522a61c459112d53061ef9414a97f108416d42dd88420b72a5ec37300a20dc2971c22925c552ee21f87270be21d9a9b3c43d26cd52e6923804706dd4d9e09993672855) (q (ReplayFast.packedGroup 6 0x22ac888830313610cae80a8903036a20bc47e829f054a1fc41358493217241bc86090c505a6071423687e9102a0caa481c6fd11f9071616981c48fe31fc437c904891fb41243f8c8f509261fc247ac495208120be24a90410c6e18bc355882e909f10d4950482f892641243f8c4cf206d1eb61688f868c7b435426890d88a6343d426a84df09b643da244c6070bb10bce26684d31e8508065168a3f0b2228ca0dac1b50402135426684931e1d092626c8f4c840306d410084950926136c81a4201892a3c420dac495092640dc82084d11e2506be2ff84532ba500ee01d892c80cf11940fe403b940618dc3178495003e005c2498ba1049200ec81a903909ae134c78790370a6206d430b889d0f9e239c9e191371c8e00dc3888067031e06dc0d790231f8220bc7ff820125fe4d5c7f6837b2022269c8df4201892600ec24a903514062e8481c84d3036a185c44e87cf2786135c78790370a62239c72391370e22019c0db9023035e3f044178fff06aa043c14b901124ea0dd416a896a80cf1aec01b810f016e124c24a90350912007c00b80a301f240447c982d500ce029c4ac82010f22044c088890305e623f2100c2030402213a0dac5310076124c24a903514062e8481c84d3206e135c7878489003e005c47a80f920223e4c03380a70f5a028c4878959036a3e9c01b87f0836b005c00f8a03092600ec24a9035174240e426b8f0f09a640dc0da90110f5a028c4e08531016e07549e685470c7925663fc87ed1c3224d4427cfff052e3fb23d6c493036e0284811828f12b106d601d8493092a40d45018ba12072134c81b84d71e1e07543a88345036a3e9c08c87ad121e06dc81141b58052005c0da81448f5b0d14317864109260d54396903a8a6300ec2498495206a280c5d0903909ae3c3c07d8f668077280c5d091fd09a2133c78a80fb14062e848fe84cf1ed6416480b803b05aa414a01dca0323fa133c5d084d11e2a03e47cb90591ed64cd401d84cd0052007c00b8025018e1eb44278531113a185c506453191ce14c489b865709494cd627790538df6414a8feca03092a2e8482184d91492185c44e962914252e8624a8ba10dfa411a5d0d33509a21bf478d862f0c6e408435586f904d60a9c152829f0de6417c8198ff9201a418c329804100da2e848fe533589261bf481f498982363ea231ec63d0c6e18bc014801f002e19040128a0d2c5e23bc3cd93c31be2043c4c4843b04464cd48a7562f8c7a18dc31786411c8e503435d930f13114fde19b843b27ed45868b08df0ac5b0814103879eac570cdc1e88b0cac531f3c473862309de391ab13c0db1c7d589623487812c4710cc24145318f9e239c9e18531226d5886388961f821e48d2952d2a51c8d587629884a48c3f195430f561b8df20bbab0cc0751199585e02e8033032e0a1c04754098a2a50249e45615886e4e8a9dec7272779581e21b8c0e9f87194cb034561a0860a14809452f8a5e3f0c2b090448a5f157c2ae8fca8a5714bc7d3852b1f6114be297852d2075288e32a91fc934f0a1414090289293288c4a480e3134d47f6169828123f9454e21891531c8d4a2613f86792511584e0db80a2ac230c0c25e56078076581a8b8d1710c21583e0308031033a023a99cc0512671583604192c0ac17193426e9280a5131a7c94491d09a9f353c6bd48d991b24a02b04c689055d581e27784a0a6a313749a846498c921a72898c68304da072c89881c4ac0b0b4c8fe4f7785a63dda433c8670fae37c2b01c43703c1580622785ff23c5527642088470f9e239c432931991d244da90fc15523d60efca4e47e7806a194c2514221807a1964110461f85a60a0c3f3455786d24c62039c073008a155a046c61f0e3500be017808c9ca700cc72951d180be023613b808c9c2b1a0c90f470189de00ec380928e8f4b1e9470a4f339fd63ff41388f0c9e63474488d45d39e621334799454d8ba617242a653a9886a4ea2618c49d186157fe88191050ea644027adcf571eb61d4c7ac55fd83b257ee4378610abf310e43b055f78bba17eca2e95f5a56e1842af9c15508a63b02179c43b04460bcaaf8d3c3242607c2af7ce39242622f29dec33707aa4ef2af6c4670ee157ae25a91790a0557a634484c2a33b038c8ce54059c5a1c5ca0255e78852076aaf2c07b0db5520611b8239001e18a413353dd888a4f72955c42325554bce1ed92f2a5f70f8497d4481886e120293cc12924f12db62f08b6c8a3f10a4a4043418682147aa57c41900061aec20682f08a43203429047b1a95e1ec29eac44127a948e603c9238992f10b464b55dd88465772addcf212b75578e54a8597196509362d0824cabc310b40ee4b21a81a2c82955c42d2555577e00c800f01b128b62ca859b145957769b081dca623049c9885161a2c25032aedc44f117957663e78623016e10ec17884151619575e5868623082a449aaeac3370319574eac5861485830b0435c4f4ba1ea3d2a7aac42323c53d2e7a08f4b1ea9574621681daab970824ae54f1d8bea1d9a1b2c3651e39573e8d98552ab9b105419b8efca55710c4643433980260ce409792469d7b10f475e52658a324aaa913cf0b202e09fc7fd51078676489a758c1cf1d6131562168c5486530c0c1944363887608bc932836306dd43fe21181dca1eb43d487f84d1220d572e10682ec9e97) (ReplayFast.packedGroup 6 0x257a490c4571241266e804830693230354175497582aa06ba4b9c3d12829257e3bf91dc929f10b4835492187a24cba352d34304e20a2c8644281872a106a137c6a504de0a04142826d216909be490826f2159250e22e8770802f005c52447018ca61c02496c5e70a1a0474a02488391064522492d06d20f209dc78f4921a14a09cc866491d838e101248bced12bb5240e2198f669203270428f48ab8b3a22aa033c0f100cd151e7008547289123d621682d503b9233622e88968fb303c4969476d8bc64222322d5db225625ea320c5e30846580231bc5e1084a5802317d5fb29bd15860af8972830b4bac308403b90c62282014c59720f6576a00fc77b2659005e3228029003e005c01d877d27ba28fc2228e010bea181c2b08185129e111470085f50ac240ec700944923923f145218157122d158689f81e52a8d124e37294608077284c50d88cd11ea005c0e68561007617cc8a585f9092628a201dc017039a00ec8a586070bf2233451484e111ea294c51d894f14861d340e4850d0b1e4bb201dc03b0b8a250ca2988cd11ea18543ec899a8ac3286c01d88cd11ea47c436b8a290bfa138430a889b22f24a2c282403b807628a227dc2b7036b119c7c3403b919a005c0e6803b27f6452c3b685fd11ea294c4a7956d0c2a036c071889d1362239c0da449394a6253cab6861501b6038c44e89b111ce1b940dad40d27f2264201dc0170be617f446688f50c2a227445388e7109218bc320872b039a294c51d8425281a38b44c889c71342245c51689db066e451c4d8844d238211cc19083b91c6a257a012c4fb08e5005e00b803b0efa124c81f89fb1405005e480892d0bc61de450181b50b1a005ca298025129e17fc83d899a892b226c3084025909644d47a64017919a280c0da858d0bc623d43bc86370c5e125400b85f90c0e182c2d38a431452253c8fb8025096a113c37285d10c22553c44d912903e6036ca3086ab12be08f446f85611206421a012c94f1452178c0e38495003e00944d880f31336038c89487e31f2a38ec44d8a130c2213842ad85c292032334480877d125a178c2118917124a248451485f10bfa247451d4925922e178c014801f0c0e182c81d81851486253c0ab844f1f8a57bc2d591f7138d248600f802528a6452c4d88a29039e03cc709894e92032404466491d8b3a1844437906a920323d401d48cd93ea117444b891d0c5e19043968a2103d627d422e878122fe007c00b8493004a1214a7a80d912024bbc9cd90990dca03cc07e81b7119a06d42a989fd124226e40908f96920327d4950840d08ba1e048bf8017004a53d406c89010c0e40ec2d781b512ea3da2480ca2103d624744fa845d0f0245fc492897f28a6452c36b89010bed288648e89f508ba1e04317801f002e190424294f5047e253c30592ad23e2212c6fb839f04d24b4c37983eb13a303e4156499b9452253c8f489b0923b52944fa4901928618bc01480170c82124c0a2872d0aa61634308889b113a44a43e7894f120224748f5845523d2274445e92cf1441247648e851f133542e683d91e8a167102ca1e4a1b8bc2177c50d50998f0211744bf87710c0e553a4a1c5fd0bfe250a844c61110de147a83dc7d90c210e7e231860b03f6212c1cf8484a0b31154af7490d865e5332484c4e1275d24062ff890912022434829d1e909c24672492c5e30bbe249281dc9170b2e290a811c4430da21d8280bc44327713ffe226846e9fdb084c19190789f83537c9eb85369f4f0c7c15a80e322713e5e2958fa89f271e0c36894389f0f1b9418c4f7d8f0647da753c6050392143475395da9ed711140f44f6787a24bc27a6c6370c821d2c7a1c46928d53cce21f83729e47134478a4ba1a10241d413b8f22947f07342fa914a94671ecc71a4a2d884a3bfa1d6c33707a2115c1d649fb892a411c5d084cf20b10dd61118374938321bc30b4975924227ec0628974934f4dcc799496b8d82397a4acc45d286d243e44e88e71c5923d63bd8a529157046cafe432b8fae204a01dc03b14a50806142826d217d06d619581b51492168448b41b58656080426984cd036a18dc317849301421aac81c482f88b64d8a272d0dd20f60b5c7be4201905e080427289f50dfa1212417c90f0656136447a44e5865622ac269882f09ca124c37e9038921f125424990349157124c4178495206920be27287790656133426c84951742410a100c1b5054e0802272c32b115620bc10084e4920711b480948fda04611b4808482f91fa20ba100c1b5003e233400b930d065618dc31784950926498c93b85530b0e080247ec4d9099a23d624a904291570cac0da849509ca0a9c41784cd09b2410a417c495092640e4269903489cb13941958495208e124c266903e89cb0cac24a84e5204a124c26690228fe31954b0244e588da124c27284cd2021139624a9012865723d4417826b036a124c3f888fd054a0a7c1539015065643a485990ef2112071403687e51152162437990f08657405441781b511fa0a943f888f504d60cac03686831156425c3799099060616243fa92a709c922ae47a832b00da4054481882f11fa1fc413584931156441488981c50fca22a42c486f3222922ae80a8903105e06d447e82a7054a1fc423688ab05a627d49d4899091574054236832b120620bc0da88fd054e0a7c3f889f50de6))))) (q (q (q (ReplayFast.packedGroup 6 0x3d8ea678f6d29963d947b1401f8bc2007a4d3c31f08dd241ea28847291f7073c4d348f791f623dc23389069e73108c9b093fc9e5b17fc2f18f2588e639de42388650c29241e48388ff063e325a4ddc20b041a11947c149239246241c28f89ba974316748fe49c98bc2516a4d3c46922b124bea3b8a4488f715ec2d743298bea3daa021c45d002a083400e820f0046010c21c950708360364054426f8c2621bcaf040438652010c137898d139210cc21b847b134e244c49786c1141d11ee021826f139210dc21989a7131a0ca431c86310416190c10481b707c61cb423d895b12ce154c9428ff088f718c4321872d041203ec23d49c9931a0ca4106820f0836082473b82d31d01269e00a802703660512137c98d08fa269c104820b04de09ac31c86310d5524be10489c9174224ba4d3c329086610dc4ad89291386553c00a8027028a08245d0891288f711ec16b82d5210111ee7bd82d31f01010e194847b134e121421b843300863c947964ba182322e82796c6310416190c104872d04e2256a792c20b04122634796895b279e0b4c792827720ed010e3188015004e190c104804324461cb479c898d20420b4c7fc4f3984123cb47d8891b203a0b4c7fa4f2d8ea6293a5d0cfa305a63e7a4d3c48308f70ca4106820f08f6106c1048e771d020b4c4c6447b88f62e84104820b134d259e527896713852e8623d959b12b509c65d08f2d215e09c479c4f8381e20c4a194c00306524562781d06f04f2425272bd0a104f241d24ccd08d219e0b447c1432988660ca44e1820904163fc4106898d04263fcc7f486eb063a0c544d649678e2e28da194c32912b610dc21989671cae24a24b3c20b041a190c10494fb090a259ca6886f701ea40648158ff3200e416c1898f9906a60c044cc4e57886e10cc2358015004e0a9c1f19223138626341058209122604647d18fa11f3e3eac1688f611cae03d47c44329886e10cc318820b002a009c321820912b60aa4156804324461cb4494846b1226270c10582091e0604647d18fa11f5a017c37583291f5d010e10582090085259e24286f70c8608247b6902b1fe6533ca68896706a6416a633c20d041e10d4ae58c67083526262ce89889e5b0a0c1368f2ca46b0d4491a557387765372aa7c0a12b35537693a94dcaa8f112c226899ca2d30cbc8b4523586a648d2a94c4292a013d961698f64aa0f07342229158a9d30d444e1491b92ce23ec08c891aa9ab1b9418a54cfa9963fcc1689018a9970b5c16a8fe893ef24644e483c913ed3fae7f58ffd04da403aa3cc9f128ef1dec5275439865e541aa1bc3bb2a51506e363941b0eea17142e7876508161ae2a0dc40708221d942e486b8a3973aec8e554058e8a4a8aa00c3bb299d4ffe3728776a25b1c9c89653fb849e470a461c31911860c4a79fc2f31e7d38de71b81f0a7eb0a5c9ab53eb8e9a179c40e45c189e6170429a53dd889a0c7caa453cda52a1f329ddc1570b2e3b029dcc46501e207da9d9c5df089e1dec9d4c6c125714e1e89591e8a6e70c7c23853718b2e184a9b1c6af0ee54cf60748016a66b07f49d38c0ea5ff17ec8fe52f18e8a1cfc32352eb8b2e25e296dc2db2a254ae621293eb08e94ade2c7850d0c224adc29b4a53856e461c189915714a60baa958d1290c314a9e01d84f0a547181c3b75295a25247a28ced19d23d13f062f481211f8149760ab93ba85c70b8c173841aa3a31a1c386864690ab1a0c465885523a148e613b8588815702ac0258016a44f07f4912c40703cd1abe34687650d5e05321f7c3ef201d1f0603e91a8866b1abc3478646820304041bf83350f82058a8fec5dd0c2523869e188e10c4547b628685fb0ad5479e2ff958b0c21473696e874aa25f013c76784af0cd61d9a00bc017225d46fe00b96069e57005c7954ed9802e3b628dac0172b79465e00b92b8a2e7005c8b9518b802e55ca8c4c01729a9460e00b9182a2ab005c8f6417d802e05f28a5c0172529452600b91549def005c77b5139802e465a75dc0171d75445600b94009df3005c77c4efb802e3bea607c017181d1ec600b87b09187005c4615113802e4ffa36fc0170dbd05fe00b817ea223005c8c450f7802e51e287ac01728ed43c600b918aa1df005c9fa4e6d802e39b286ec0172471435600b9224a19b005c8f3414d802e0532323c0170c8d00ae00b802aa19301740cb8088a18b0a8cabd50c1a35a003c93d408d8c96023495850bf80a24c02251c4a1267a128a85acc4d18d2038c5cd50ad8a1a105e2f39404835304140d48045082d426642490878776536a836d3950b0540ee00b959b270d402603a829f25454016345829f26ad394e02f8e529f2f54544204f958cee4dc27c3c65300820b4c8da4f69879219120ecc11b03b13d9e00b845f056e0cdc8a3927303a652bca65802b276653a27a6c45d29593c7e21880c528353b4620a840b06dd205e14282d1102d38ee00b80d12399384e60f83c91855290e5638a4294a7005c33488c282bb005c0ae80a89493004c92e4a439b2e36742c98aca947f489c51f8f1504ee401251fc29104f23c2251dd4df174928a61e3832308ed28861ea921094370cd44194a1381e251c2430c87910c1280e96d889c93fb03c4232918693f7107c1e4847293eb109492549db8c12019a4e3d1f70b5526e623187749337036c4cd49b18c16) (ReplayFast.packedGroup 6 0x4a447b781a3201646cc10c8ff68347072c0cfd1b31fed01b67d9806d00f201c403d8fcb1e32402c25e8ff7203e00c407f819100b2003c13b93470a46067c81882a3250a538c342834520c2048c3fb858880db3ecc75083111fee4d04805901f00da0a941518f192062067e01881a3118e1952036c3111fee01540cf904f203e3a849a0900b235a41140369309058a23248308e0f04ea09dc3fa48c98d0a4a123facf190fcb584c818419fa35a411480f83111fee4a1c78c8ea12682402c13b8fb3033e00c402f84d5011e1e8445492390ca90c467d984bd2016407c94893331ede411410cc2d1007a4a4c78c828300c20c4414e90310432068e0d1819d209e23247d944bda03e072e0e59045097a3c6426390570fca3e749b79061060603d440b8f6e8fcb12f478c81cb208a1f9481e84c720ae09b41808e19102e1fd47b78815257e0c94944c2d320b91f9625e8f190fca380e07c8f9c8fcb12f478c87e501f63dba3f2c065097a3c640e5904504da4dfc3f288a90b12216e9619060897b380c82b885b207a00cc0e59045097a394e9998f9c9c07216c81e865b00661374944485b80be072c822826d10b6415c70185891c3241849b78f9c9c0700cc3f991b1126a1fc4448cf6f257e417225ec30104da22443f8905d097a1be482b44bd84da19e426e84bd11525142448c05f0fca22a42c48e1920c21bcc82b485b839641149998f9d04da4a447b782d10caa019470741cb84da01b442d81cb11223c64268903d25223dbc16886f31c1e418232ac6f320c1072e957885b00da072c7b78e6f0caa394c82e86eb20c1072e019885b04da072c3f287f10d071be482e41cb8d0622a40e5947690b7415ca5a86831c06216aa5ad4b520ad216e82b885b296b135c957c8911e31216e7b7868304da4abc78c94511152216ca3bc0f71f39514632788af0d3d4abe327826d255e485e45480f51c323e72898c0f51edd2246341826d01f603e47b78f9d05a200e40e591310fe640f48d892871122415a729ce53242e48e20d4cfb3035222c2a20c19f03323ecc0558fcaa83717ac27085c29e3b111478e53ff8cbe19743af522583f207dc2e2922491b300d446c53fb8026003c0c453d581fe0e0c0c98162a643011c990439387360e4c0864e03850a380a9e7cb0b1c5a2c0a9dec1d121de52ba529c45f08120cf419f90ef14a54e3622f82b706260964221938d21de0744a73538d8886117c15b94af238a294a9b1c42323c14cf6303933c832b108c41f884122521f3c30c819503b541ce2289072a6c326849ea51ed8b1e47b2896c5a522593da620f8f6883b317a40ec4f1f8bda3c7a9a9c03f2c390bce26a82f2805f017c017533d82ee5102324c6750c9148e602f9238a5c71df4a0d51d1841e4742952c46727fd4a7621f93bca4770a6cb0c514d8cbe48f2110c357044144e62089138a27b114489e42db884e0b6a1a3c42d068d14869d3914c87f7211c29043f387e60fea90dc1d126a5431e23394b4a0e70c8490d4363826e0d8a7f3c40f2b99210e20f884282c3107c0b04e6f807239ba7cdc60b2b3d3e261f092e2942f181c9788772941b115c44b49f78c0e257e21c845d12bd268e19f870e92bf1dfc9b1895e92c3178462548b991724cf49694025804a184a4abc33d02d248ea20ec443218d0bf631c820b0c860824aa780a107b60ab4305874b0de21dda17cc98d05f210d4ae586d1086a083410482eb01aa0bf21a4c20d041e117420d42fd949e0834104843505d602dcae586bb254a24a217ccfb1131a083410482fd2b960bbc890841d088611044f889c3016e24a44d6844d06423e6c1dc82f912c2553c4fb42f9838e02dc10582090e9a188c3e687d711e244dc1a5835310660be47f342fd9f6226344f882fd080e083410482eb016e1aec368820d0412264449492a5149d0bf635d8003041a083c104950f1322255c49485ed135a083c10686bb0006543c10489911252108c105844d06424a7417e89610876270ca80891901421be415642fd889a24a421181c70d76082c104874d1c8e454c47288ef07721e6c7c493c313860d241a8883305f20bf483b86ed20e5255e104820d132224a400a801d004e008c50b89a3141a4a94723844d0642398c05b88ef12ae0ee43cd914f2a9e248a9acc3b91d6d4a7635d800322b1499e4e183c91225415693a93589f37005400e80270046577494e85e314193db6211957293370f847b649918882264249bc99b1f3523fe49b88fe80d301a42c4906124ce415294ec5ed2bb9319e6338042a447113ca888e9ca19f0eec1979518a18f1b44ae550a18bfa478a7d8c20b041a3ec284ac3bb192d3e6e7c68f9b06063e3a846c4231e6141d610782092539267622288fa926f24dc0aa899ca0df0dac1f449cd939a11444cf505b8dde0c5a803c1b107d93fd60d681b70b093fce21185ed03b53ec623394d49f5f10c43bd83c108e53eb62ca89789f57244c1e189d69f1310ec7c44fa1942e17b4211820d0412077405b82ea9f330f4c9fd4f89841e08241b8962106dd3e0e0e3883f108220cc3e782cd2bc13db610782091ed93e0689b8a4e9ef709b414290c69edb0dbc09d938c9ecb3dac7b283b9125211dc42087cf2786293a7b5cf650772083c104810f06ee10fc7f4847710821f3c4738929149e188c72382d713193d9681086fd29f5)) (q (ReplayFast.packedGroup 6 0x48e483086850d5500be01f900b03321fe43d487f322ea00fc8058017206200cc81e933b05463ecc71490650aae3dbc017901e802f00fc805805f006640f401a8e9f1d4609ec02d8ff700ba005c3f987f922ea1ea442c8673011e413c0c7819d032e3ecc7e581050f6a1fbc82290651c2a475432b860109424a0427085e50a4a220a02ec033207a00d401f900b09a2136c822904f0f6a4ccc02e8fca802f00fc805827b00be00cc81e80350c36005c822806d011a3f2a036c017208a00fc8058033207a00d4999805da03e091c7ce4017807e402c13d805f006640f401a9209007e402c13d922106fa38bc449805b1fee38548ea801720ba1bac8309239203d005e300805f006640f401a82031d3e3a8c32987e7094214342f284e1002e20ec3d187970ce615b200bc4e10c023f2c1048033207a122c74f8ea30a1a127c2f2883b0f2e15b47198fb300ba01443c480a501be005c7ce405d8a1e040c409405b84fa00fe019903d007e09ac14f8299053a3c647fb9031006a016c26884db208a413c3da93331f963e740cb807326f1016e02d8fb3006640f401f82991fee196c14f8f19053a40c480f826b041601b482280611cde3dbc02e87a3236201fa02ec033207a00d49a5961700b901fe019903d007e0a647fb901f053e3c6401a829d2062288c341406d807e0a7c78c82991fee01cc019903d007e0a7c78c803504d64d2c729405b806640f401f829f1e3200d414e903105323fdc135819d00b61fb43d493791f3a01b4999904480db1344b07405b850e024a01fc0c700fe3c64019903d00da3ecc01f901f03223e7402d808310a61eac9bc808b050613447fb88192089020e80f868300fe3c640c88f9d00b6031c0368fb30d1600cc81e8ea10ca6498c83293531c52399c27784d11fee3dbc822804d01064c020c8c0c700fe3c64019903d00da3ecc01f8ea100f6466c9999061208a134403086f920ba187c3808ff71ede013498040c780fe3c640368fb3033a064481891cf1f9501fe0368fb30d163a849858ff701f63dbc03f8f9d0df2417416b8033207a13bc01f80c70f5e1fb4931822120c901fe07d8f6f006640f4750930b1fee196c345806d1f66466c80f90610df24174277928f11822144931935320c901ce3d191b1034501b60398f1900da15647508dfb208a01fc7fb933b217e40c480f807b051a086c7ce407380da156480488f3209e01cc297406d80da4cec7fb807f24763c620d1c033207a1be480f905d0506071203fc033207a196c34586f920ba1bcc37e9061203e41a4356828305a607143f488bf0d861d4c931906480db08647ce81a31e3240c403f806d043700cc81e84d1006a4d2c3d091ff2482195210cc1a31e3240c4019903d1d4201ec8cd90bf203e418403f8ff726661be4822905d09a2018433e81c5240212fa0d1c07300ea1b6c345935708be48441d88045041601d43459357067a00ac36d8ea126163fdc804904f006640f40758a5300da12cc2668587185e345c1098c8c83130a940cc408d810246b203fc28d203d00ce018803320ae014c93d405d9f9602ac7ce40398522407a019c03100a644cc832864b034601740c480391e3246cc7fb8033266246c4458807f27de4174324906104324914046421989ae0236b06904480ff46cc7fb805d006244cc83281a300723c640199331236222c43f588d506a6148c2a2808d09be413a01cc1890062014c03a80391fee19bc9a38297047a04ec051403980fe413c0c4805d034600c489990650c960864018913320ca0d4c998821b00723dbc95f9289203d08668d888b1114601b203fc07f006106268058031031215149a38199897a3fda0c4c1a3209e062426f84d31e32411470392c320ba418432488b3102a03ec07c8f6f203e3e7416a8962831301741dc869b034630cc8d982aa80bb068c018913320ca192c818805d1fee08249a382190a4615141508295209e407c78c900b09be017c9b688cf115e22d445b90611152222c3d48e19005e3e747b7936f0156510429785a280bb40c401884bd2016017403fc5450f150176144829b1e3200cc80f828b0062413c03f8fcb00ba066472d861f112101fe0828e27035601fc1cd81890c121e2c29f92710b010a2e144827d05360a4c78c428985123c6425e900b05160a4e26b806c8517068c6194289806248ec13ec4bd2015068e018826b034640c410c8ff7051609cc78c923b201508663379338834709ac018805305260a2413e8f191fee402c990866f268e04ec11e40318062407a0cfd27120150156135828f0fc900f637790608063067c01e8f9d0062415c02a81a3116246c449a80f71edd068e78c9057050a08640d190448433072c33d900a8347135c7ca40558396402c82b828500aa46c4458867b0346411202ac935226100f68d98ff70396402c0189057050a3ecc01e805520ba1fc48d888b10062415c03681a38c9e19dc34e4055a3663fdc0e5900b0062415c7d9803d00aa0c14830869105ee0a1433392bf1ede24d43f687a9095a003c024826523263c6415880c907363f2a02ac1cb2016205c7b7805500db49c482240558cee0a1432792bf20ba527c3f840319f6601b47ce901f034641142638f1900624cdc80581cb04ee3fdc02a91ad268e02042918fcb032203fc12380c920621e8c15187bb256a538a0d1d01f1f66) (q (ReplayFast.packedGroup 6 0x459ca24877d08ce118ca078e01030641bc7de82ab055223fc37580f5060d018610680230412264431f86310daa256c0118065002a08341048991041601ac0388061011d01ae4b78995130a01ac4984015841a008c104895b1322019431f8631002a17d436a807300e2082c1048083011f03ec156401592b6008c00a80830efa1be4a0740838df2018603286fd00c101ce4b7899500e6261200ac065041a08244c8863f0c7218c41058015003a0ab407d80f922ce079c2038313234e12b436a8c89129201c44b7899500e71dec17c407184123d8a030c05d00e1010e4ad80230086082c10480a10dfa0ab2021c0430c62190c030872d00e6079492a84070c72082c32182092a9e02841ed82ad0e961bcc3b8407380c2259c31886430e5a019402e906680e3082482f90211ff20b4c17c40438c62082c32182092816512c3988f1d1c021bdc05082ac8047008c02184352b961aec0018348804724a44f8895b014a040c01180c701ce4084038807304123fa400a8027028a53a47d140718846039c23a88410f9e107400a8027010605147d1891b2a9201c2041c0e7084611d442087cf20421074047875b01063dac798408f883a005401382092976051c0478fa321fe244c08d94cf1301039e17c818901ce01cc62a8a0e80e7082c10483b91f560aac37b80728313499c17c842308e6315442087cf00e1031e01189f112b602940818015004e06240a289c3018e108c1048fe91f460d4408c8357120e24620c4c4230412031c23a88410f9e062421d92751f41062621180c708ea21044738f650e223e02063c2f9063e031a011c9f1014a040c4978779002a00740138209004610740c4843f23ee051c06c907501520ee48ac88f7146e046c7d181911f3d062600a8027028a06244e181191225062620e82091f463e7c0c481919ec20b444c64189883a005401180d8820727c4052895b2a9e24a408183e1077208242118a451386178c197818900ba293caee915329ba532c4c64189948a178c2118209083a26347d889ad063e3fa47418f8308dd040e1ed89d681cf107400a8209004640847fc82f905a203647b840df8c72190c234860b1e8644d43a582fd0ee5029605280df00863ec4aa389cc81bf010c31c820b003a037c7d8899f08aa24eca3a89e9230a278c4ee84b520020bfc80940df889a031e7d889ac814b02942248c66814b27c42268449083a24bc20e80a51f6226ca052c929058a18e43188643041e082417c92751fd23a044208ed908ee48d44e140a3a70e4702049d1eb22564462047c5e30bd228ba046c41f2445022e1e395be8107249c4c28c97141101fe06292311be101de17a81e080e7005401394bb07a6051c83a407192462822036c6a5268641dc13f90a280d71dec31b40698bc24edc7164065839a10dc1a44061887a266a02fc5e10ef64ae202ed479125e27b202dc2271ce10156705804780a2154a020c549094e382201fc32f077e533201ec3a70742106a01cc20900560af486a931504c900d63a7873c806703fc0318784805f018c05386a2802f407c01a801720ae00cc81e802f09ba3c64267904500ee136401f904e806b005c82b8033207a00bc2679045008219343fd801720ae00cc81e802f09ba3c642679045006a3fdc80f8047258601dc26c904f007215e47e5806920161a5c14b837927ea387c0518a2109f64be201cc01720ae00cc81e802f09ba3c642679269208900d60178033207a005c82b84dd1e3203ec7b7901f002e415c019903d005e137478c84cf208a4b0c830864d263e072c16887e92016205434b896306f23e72017c01720ae00bc78c803900aa407c45b87a9115e22a401e9045006640f40178f19006a005c82b934b1f3a4dbc1bc90610d2e5844805403d806640f40178f19002e415c1c78e05209e22c48ba960b0a4600f202ac033207a005c82b864d248a1a848228041802e415c33c819e807b19dc03088af116e47fc3d488cb26a215640c785ac805f00bc02a8c32805f407c02a801720ae00f48228677005e402c019903d052e0a6c7fb90310082381497b81a880830a5c7fb8fcb00d6005c82b8677006640f47c380410c9a3a7c7518e051caa22c44579175236247fc7188413126a12fc270850d0c02128a02ac01720ae01547fb8285203d0156135803d005e402c03a801720ae00cc023901f051e0154818904f090e4c3491d852f0aa614ac2c38dac807f0a1402a80471fed00f60cf802f802e415c0178279203d00be017905d002e415c019903d0c9a407c01f904512aa00f201fd01f1c0600cc81e801720ae193403288cf10b500be019903d002e415c33c864d0d3e22c48ba8fc31ede22bc90b901e802f00fc805819900b61a1483080171e32131c822802f01f23e7480f86f924821e9482e405b80b64ca2017c05b002e3c64019903d005e413c26684c72089016e00b8f19007e0624805402f80b63fdc331802f264e4112017c03f201600bc81880171e32016c7fb86f301f241847ce84ff00ba09d480f405d807e005c78c900b20620ed47e583810766308a017c03f2016066400b8f19054e06dc01f900b0cc6011c1da93270d56028c7e590450d0a01c480f90611f3a039c3414017807e402c019903d002e40c401784d1208a407c0e58ff70cc639aa017c017206200fc805802f00b63fdc33182a3203e) (ReplayFast.packedGroup 6 0x28f408781310a1e0ed22c4c1c90916265c4c194490a56043c74583b48af317742ef8a06892b00741d08603092a180c0e48491091e20dc2bc848b1d1638749a38e792b220b5c74d457989160344287c4ab1d150e861a986030392122c248848f149628c450594490a561794087853510ea3a2c41b43538c0607242458491091e1d341a9913f285626842ed80b7106e104c1d0885d11ca1cdc0a7815f0a1e15b41d689870ad2282a2b6c48b091e25c42b489de875b1d341d6450f924225644e7925312d90d4e3a8874d0c0607242ab8dc30a1e0e840af856d06a627122b6c6b313a5155e5188353137d151607685448a9751c41d8854581d200aa287c1c90e9a178428783ad8ef60eb224fc491091a127a287c9e506a626da20ec5e708390d4e3a6848b0922123c2f3871706a50ed62458491091e17741da44b18306496a00ec01d122910de246848f0a0221a430843fd876211842f981f703fa05e42e781a9052a14e21d8c0ed28d10eb6248848f03924bb200ec01d125501ee248848f0c2601ec44d83f907ee20da1a8c5e1084a01ea00ec3b102ae291c2fd83510ab200744f983fd147225340ac814f14a227641d6907087fb122c248848f0e9a17843bd842525da01ec2878e871d26064c2a28e50875b1114a24814500fa12c20d1c41f079201ee248848f004a0ff41ff92ec803b10dc0ab814f003a11e42f98509128900760ab854b0bf6122c247801d128a24fc2f985df22d602dc1d6401d829e055c00e8159211601ec0d18a38803b10dc09f804b128a079c22d801c875b184c01d84f280f7053c00d807d00f612c40a583ad13a512c6245848d0961152e3bc854a896340d42a290408763291c1d8892b0aae1de4258854ba5be25322a3c77925bd12c62ab8351148e24ac1d884b087e70fcc1c544b18ef2122c2b69449096238044f285470a9640da258c48d092217ec2b588890f96512408781a528fe1de47008445091611b425890108adb123424885fb0ad61e5c44f856d089229422b6c5fb091a24f44fc874d0bc20e842508e8c8ad31b0427c4557948e123424885fb0ad61e5c44f86130bc2177c49583b11432131c49f4549898e2512224c5e10ef6184a110c5f104410ec624684910bf615ac44487cb0fc607241d881f107fe0e842ed85df125607c422489df24d6043c0d2853f87724daa29ec0e90a73020c90641cb886e116c0e5452b888a17d4897832900a644cc25786671e39143e2d48e928a13116c00e926a86a30d44495850f14a225342f38491091a14ac42587370a1217ec297d1712aa514268f886d710961cdc248848d091e28943008569110a1e6494585088a571e042f3877909161244295853510ee227497f8a468a571de452385fb23fa179c3a68491091a123c44d88a710fe20dc424856b07fa0fdc0c9847313e514960a7925a8a1f13bc2ee85fb0ab2122c248850f1c021c44afa85328a1f177422285f50a46122c248848f0ef247f42d5889b113a21dc29a8533021e1c440f48f1d1d9e3b7c76d883689df252c263d25b22ce512405592d286a3124424781c90c06055c1a888890f2e1f8c0f883ff1076177425fc5e5141512f615a880e882712442468412896713cc4308534870311541c044a3a78617bc96b43a1892212341d044a1a5a64dbc7cd449f82be3a748ec856a890f160c1bcc69306f1107624584911c5a1c5c90344178ea614ca209c2a526bd0ed698d85348763180c1a891d92bb50e060718380875306043a4926c874f0cdc1ea8e4887430a94440856a87375034360838f91da218c27c4381891a123c302919f03e50df60e48491091e170c3f181f086af10944bd4353a74a20ea1a8c491091a055c2b543498c124f2219ac5390b6a14f2188c65b09b62362183c2270d520ac2100c2011e050bfe390805c85c33af40a0843d29560b841b742fda9761c9c74742f9a79e2be217ac3371e650a9e71c936528710a96247849110390a8e2ce8e2d082e23bc2de886517410a8622080d522ad0a7e2128eb926590a6e14d83bf0786344a14dcab107762b3214bcdb10b36377a14ac1a925b202d2149c12503510a4669d8de30e2e37ba147c17d03f50a2e52f859d138109ee79d827b21610a2622081e6850f0cbc9d8428388ce458a13fc0f1062d09f614b9320802b00549c64247802a4ef2110c01512bd086e00a89f68433005450b420f802a22e2055c0150155083600a91ca8417005419a4209802a4bc2101c0150d5d072e00a9334838b00547b341a9802a38ea0d1c015237d067e00a91b4833300547654197802a46220c8c0152305062600a915482fb00540be4183802a452a0bfc0151d75053600a9114828f00549824145802a303a081c0152225039e00a86de81bf00540bf40c7802a4442052c01521ed023e00a90f4810700548784073802a43ba038c01521b901ae00a889480cb00548664061802a053202ec0150c8d00ae00a802a80870ea43b14027a10242bc13990e4804707840f18407003b17140fd4015802a09ac31c8631041608243558ff0802b008c00a801d008601941068209132226ec01380728087291400e801512b6008c06f806500ba408447d84690c16496c21e891313fe168480a847b0b5e1ddca3a86f107d253ea013c9f1063e26b200ec023133a00564ad802300ca082c00e80270412010c00a80612a0e)))) (q (q (ReplayFast.packedGroup 6 0x185224fc569148d0ece0c295a884af06147524005948e14bc52084a30a46007452385e3030a12041fc85ff0c2622743e781db07fe3b040a7889b10fe189400580050922188424693bb093e554c39b873b11ae23743dd87ab024624544ec843713e601ec1dc83c707662574864825504ae02848c28e0c8947007452385e3030a12041fc85ff0c2622743e781db07fe21dc44d887f0ea218942488621091a29049dd849f2aa61cec46b87bb11a6128ca6f8a388947007452385e30c4a122c00580050922187409187190a6510de2f8818509161dfc2b88ee90a863bd2209cdf512990e060bf818a830b0e0422e818508721de42414185948e289c2fe83810ef200742f181c7030a1b748ee89430c0e1cdca5b8a510e9a2904209859725de24520c2ca47144e17f40c283810ef200742f181c709221234247845d043229443a688390b8629043cc87e30a4a14044a686d71d3a08344ec4185948e18ac31483810ef200742f1848b091e061421c8197147210dcafc86bb0da6263c30d8a10886f007452385e30e22023c4e2853b27ae537a0c2ca47030a18342c6862b0c520e043bc801d0bc6071c248848d091e2944513874d094620e408787990a021b5c8ee89430b9a171430385490a9e01ac2a84185803a291c2f181c70922123c21b8a270bfa29443a68184886f18ac31483810ef210e421b8197011e28e42dd89c4886f1b34afc438193e6187c52387790ef6294451384370c621b8437286dd135e0e044a6863704321b3431c946b0ad118e62f880650ebd18de3bc86dd0dc2291c2a485f100ca1bbc3af4631948e10dc3bc861f0eea181c297ca410b2a280221bca470ef2187c51385fd003a178c21b86d70eea1dc430387370a5e290230fc46908ce25344d78381144d068e08d81a28c37219c278452f803a291c2f18491091a14ba292c01d038e291c2f182a511021de442587370922123429244cba30a132c2f4c07d0a4d16ee523801d29be04843e888790345128e00e81c70922123c25145ad863e42522b8c4390efe1d8a292c5250ae1168e28d917a828f1dd47158407028e176435887648b131b7497144ef9d7e145430584ef0a4d15e63a492a48a7700742458491024214ea00ec01d148d152e3e38162813f110406a81e88133027c979809900550d4e1108548803b24ac00e83530a9628e22b6c1a922cd0d4e00e83530ada502c528456d922a165c528850914810d4e00e8353122a16845004569922a167451c455791f2165c4a3420f88d2083a1a9c557142228e48c78e1128b202dc4f985e10ef60d4c360898e8aaf00742a5c59b14011526520858f14710e860f294590812101c06880cb07410a7e1dd829e8a8f04cc988942b035205d404a81ba8047008ca378131024a151224ac4412781008e0b8946b28de008c207840701da11e4aad81a8873718242a281f9092a489a0d1c48b0922177429a401d948e007449581a307362944303854714721774263894d0bfe1df4a0786c70d9a08243b78a270dae10da2a3c92b0a131df4a078e010d8e019427cc6e1280907fe303851508d2037c75f81ff09df4dbc2c540ab8c1220bc22d9167289202ac0fd44bf8efa4b3a24ac0cb01bd0e6e00e8a408347068c520438f8bfa223a0d1ca4703460e6c4f9835188ba1e048bf41a3834612344f9894d24b6151c3c0838e8347291c2f0877b129a3d0c48a8351138a12540d1435186a20ee41e189d908d21d249a643518ef60d4424ac5fd144d1206248848f039217fc976441da81a0c7c8a043b58a3a05ec095878c875b3bc42bb8ef4873717fc2f083ac871f212c2bd857f2219007600e892a86a7122c247838f2a2d007600e83531c22502c8c781e528b2102420380d101960e841cd83b51432177c52543b58bc217ac505439b816e122c248848f0736292c505894b130e1d340e486030d8220dc42e84f8873702dc248848f0bf60e6c0e48a510e9a0eb441b885d0ad905ce0b4817303510e6e1cd8950874349e42a2818303ed0d4e00e835307420ed427785492892459c08780b70916124429a887b10c6131c49f91f312810ed62bc84bf14610e861d085db0b6616ec6e1913f0aae292a1d0c3a10262049420e83b512a110761d081250262043c2458491091e142429a887510f621f443f88631046107405b80d5090224fc2b489328903035406580b70a8a060c845839b0ada1254505441d82660494098810f0b12252c4df854b0a1e107438b89d503561de4867848113dd16260928131091a47b40a7894d0a1f15149124509928a0ed62a292d28743124424683b5146228f44a28a070bf60e84b0181e100462794220814f0ef6260c2b5916d28190e8606880cb07420e6a1dac3b51496282c4a5850901a2032c24a83a113dd14262458491285607844df84410e2e261c29992051c491256245848f016e034406580d50306261c9dc86c1135213e44019456876b0ed424a89510a12034406584b08a13123424781e303c2008c2e28407029e07f406d84c5145512562fd8491091a0e6ca1581e108821254440856b029e008c49e89390ef6107224ac48b092221dc47385330e2e26f44db89690ef650321cdc0b701a2032c06a84b10916123c49e8933127e1dec1cd43b5ac060344065894d0743060c2844353803a0e842bc83530c06072424584950b12110406a93c703c2) (ReplayFast.packedGroup 6 0x1ad68a487b081671ad405984e88e334b3c38c87018e020a6c6a547398dea4b3a396d11f0c291c0614d87008e334b3c1f490328e1f17fc5f3470b9b2247a466f4701957e0f2468442a39b9a348c56c82a31b811bae6698d05145a2a8a36fcd7307862bca36dd19b076d1ace6898da70e2e3662358c4690d921b3c10482190dda3afa1a1c3430c6a099a357c4e1254d1a863508e408d4b171c98b46a38d720172350d3e324a90ede19b83b685470474151469f8b36185a34ec42b0ea91a6e37d82ee8d2f172405a451b8a361c3a348c0210a3a4e3a0a5c01102960ca232ac41f210d035e0ba8654819f033c06b46858da2455a341cdcf0b3a2b82340c33d2a1d19ee2ee85df1b8119e66da849d1bcd19de6c48d811c5a342a339ca7913f62f02337c5dd0bbe2fa2331c71717d1196e9f094431e99195e38b8bc08cab05ac01546538bfa01a2327caed0a3e34e2326c17f0ba1170e00d800f029513d6ac38de887e7170c576430b889a05541f981ed0fbe44a439b880b107e0c2c3b7403b8bbe166c24e8611007613d2325d5870691035e06b802a8c93053c421416382c649640064499a3924142085c70b02161262323c6d30d960172321caeb1f7d18fe453841f213118de22f94168c631b84081462b87c6526a313c425228625ea312c3a30e1a52ca310c1030dfd0dd609983748c3f10a40ee44f3893a13ca04cc6a90132523a30ec4412a75186e3c09452890317fc24045718aae15c2306c7cf2bad0c2e36b830a87e7113c1e1815503da1f7c3ee9129101620a441f83f28b870f2469c45bb844644822b9c10d005500ce45f8572800b0014019402f800a00ba2bfc00511c10036002800c8aef00143c94575800a1e122b9c00510e515c600286268ad300143c34557800a1e422a5c7cd2252152667e91e91ba9150e8f48d8c8a7717bc71c4533856e11940e7860b254a1b9497a841b22c61c341d1874a8a5f17f46ea4525889a33f224dc5631dca0f4c45243f5816e126c279430b87ea0c2a265c5fd16e9127e397904c892317f456e448f996645846e2448d9dc24732245c3c31da512062fe8bf4886f561c2d59014882705548f3440d88d2073c21c89b10efe37dc187928d1095100e9c9940687674f6424243878fb61f743cf8829070d0eb612183c1064242921c2c6c100fd0e0e2ce908886fb4d248f54353ac420dc21a4c5ab20a10a963c092de84071784101420baa0a2272101d40d22de18520ffc44f063e57148f4414787721a0203dc2372722015201ac5ef0f9a239447a8e46803b1df480b4009835254e2002c203001227cc0a3858d000a007452385e3038e12442478a270bfa01ec48a856904160ea442589d9006a20fc0ff88368417291c0a38a2700f615a448a85fd040600244f9858d000a00742f181c70922123c39b874913b2112c10583c3006a0d2441f814f104a20dc201838a80f701ec101420b840600142bf925a8407051c2978a46830b1a4c2654147830a007452385e3038e12442478a270bfa4bb40a381ff8e9a1df452841a3841207fa0a3c01d148e178c248848f030a071c9768005091a212c77883ad276901ee7a18004806b007421181851dfd00c644d8614800b00144a64009800a25340188009148e182c6fa803506a6294201ac03114a2002492d8185282a1dfc0d89050806300240028413148200743a68185148e178c0e385fb054900260048a51030a007452385e3038e1d3451385fd054900260c2801d148e178c0e38491091e00240188437044217e497640318012291c01a85fd0062242a01ac77f0012061400e8a470bc6071c248848f25da16c477a4031830a291c2fe8617113a21dc50f8a4703460072004c49f0be2001452382210436182c2ab4005800a00243a68a508013007452385e30bfe071c0c282a4800b007452385e3030a051c2408e95000a00240a3801d148e178c0c284810be2086c1fc85ff0c2622743e781db021e0ffc7608559091612347458e910aee00c401a807b13e5051e00280090a2a17c42c6877d0c0e095ca44800b0ec61c7410192a3280a051a101c20304161602005c6070015095e30385150be21d7c3b287230017101c206821929061dd2004c01d04ae002c00484230a49002e12b844f0a49002612b8525000a156452385ff030a00742f186250916188430e848d0012186471b837d1cd21f6c8948e8b1d2215fc3e7883f002e07741d9873911ae46c49bd93471cf1002612b83850a4a163452385ff003a178c0e38491091a123c0a7800900160ee424f81bd0382043c0ed87cd106e4e54748400b8b1a291c2ff8185003a178c0e38491091a123c239883f108220dc3e78e9103b61a4c0878569037602548d3400984ae0e1429280050ab2291c2ff8185003a178c0e38491091e005c0048473107e210441b87cf0a66076a004c62500160024310819b0706152c39c4533802e095c29280050ab2291c2ff8185003a178c01a8f248a4b1dfc4f94385800a291c2ff8185003a178c24684810c263b0444e87cf03b63a5474885750aee15cc2d885591d4600d4742848d1d22002c004818f1fea37fc2928163070a49c473e4525891a3a4431286210f8a496446d87a70e7a03241bd838504d64a5c73e4035801218841c193d50f8e00d2280c4632839095e52385ff030a00742f181c704ae0a9615284a3913a)) (q (ReplayFast.packedGroup 6 0x56943d7844d0c2a227445388e7109222dc4fd829b084a545c23986bb0772348c98795d916210a6e3d78d25116a30e20c0c8b907360e0c0c0829b118221f462b8cf7281a23c406f884928ea1ed440c487d8bbe17f430a889b114e45e4424887d118e080c45f48c798c233542108efe91832a1454e860d15490a6e45c839b07060604460829b1bba1134234860901be496c96993a702f603a40d48539118e185c2ce8c9f1a4e0f241da48c7913a229c4738849281a27ec634429b8536037c92848c1889a23045478ae300bf0c7c360805e9183177c2fe86151136229c8bc884910fa22bc544865501be2a1a45cc39b070613bc0c0481993f632ec5168cc6834710ec13b41818302068c45c881918ae33dc8b08b369033177c2fe86151136227445391790f9e212443e88191be2318445fca2d189d22e65428a5722c22a920d1d58d03460a6c1d4cca51bba45845bc429b889a177c2fe861523c6226c453831f22f2212443e828b88e60f0c63d41a3889a56342ef83a90bfa478c18f8a948303177c3d7829b117233dc59b8a9d051633bc0c087b52a52068c66048b995c2177c5bc86b1089a1ebca94857b108e219430b8683034634b22bdc8b70af51bae1dc82768537177c2fe8615113645e443e88a710920a6c3754819967e28b4598429b8bbe17f430a889b22f221f44538849113a1f3c3d7844d053627ec45c81a3089a27ec45c88b70f5e22d440c48b99a7e28b468448b7864239ea45ac6b1261d0a6e22685df0bfa185444d917910fa229c42487af0d622bcc5338abf084a3ebca6d829b261e2a02459cca5115f113445748b1950a37c452b48af863e528a455d529084618548f1889d06421f3c87f80b70af70bbc696822318790e0e1c188ab0ef24b3c42587450e7e1fcc052825711121a0c2bd43a994c64f745474383898e17f41d488ab0ef2212c56c8b6f0e8a1cfc2f187f3014a095c4448dc10706348a455c4690efa162410c86cd1117222438c43a9898e0e6c445877910961cfc3a285df0bfa0ea44578aa3167a317c05280c504ae22ac67d48afa3e21b5c425873f0e8a177c2fe88af0fe6029444482572516216c43587990f9e2284308859d1a6638e45bf48af889a4b3c5338a95063e1fcc0528c9711121c02445c5df0bfa185444e87cf098e0ea44458b3d1be2317a445c39b0bbe17f430a889b22f221f445288a7109211a43be858923e2086436b86cd1112216c38083e908ee0c0485b469196621954597441d8846536a1d4c7af08d21df42c4841d204619b410c439b9b22361c1d4888b0c12073c2778da7115e14542f985d911521de48f886dd0d2213a4008839a915317f445448afaaea369c2fe95630c2222744738c851c4a037c35948a9840632121d4cd911b0e222c1d48b611b4e25ac64248a38c22225644e88938f9e56721d4c88b2aea2b343d7841d0422224c2c6956307522d846a581a3053624346894893959a222caba85fd0c2222743e7889316c255d471c8d1291271ebc0d188928f5f034c06687ae834710ec358841d05e208bc11882b90576068a43ec609264a50c436b887c9127222c5668d992aea2d84308889d0f9e297c6d34891818a22aa445c4690efa1624967884b04321d1436686392ac615ec444c43f0e4a1d82441c04501f92206210937289df496c0bd860908d24e9c0d4844103c21ac439e441d8d620bba1dac4250839037e30483b509de0344065854501be07e2277c609076a04f428780df0a8a13ba43ec0db10b504f621e813d03c121e6181838c8d2f0c0c42d460d8bfa080a277c1fd08221a5c91344e78ce20172160c4e70581013611f8051009a0ca2146c189293109eeac687f11a290126116867100920ab20c0c1810e9213ba13bc8e70c1909d613a90d1216e09dc79e427584f60a3413a41ef81b6053c0f7487582923ed2439d015200609dc789460da7a21832434d1812b6d219e8d98c1705d9214e36e885290c3098c9f0868b0dfd21762d08ce290b717f49df42eba1aa0baa42cc6a900b9214e22e821890a316746e0483b8eca1d842f894728687004c112834290733c147de82771f75208e06381c290332a046258b1714be310232ec65d29c1205e20a810d21a92056303932490173b448a74583a456160a352d06d0d4909ce11382ac8403080483e90ab04e6437a3fdd049200609e480a41d18fb644a43e788e711364c62083c1d1020d1fe62f085df15b509d613a8f2e819f0bc433482ea816b00ac06780b48fef17842ef8cec8feb4f34a6f47f38b12082402e86e125451fc6215842916c51fbe2f1859b0c5d1fae2d091e68fd3138407185668fcf038c39d47e5974221bc52f47cb8be244b23e3c60728a51b2e30386cb0da6452410491d28f8b408c2c484f9011d1eee21d8eae8f6b112c2268cca8f5f037c92d47ab96ca166c5bf47a98bfa138428145798c0e15e23d3cbdb176e537c57e47a590ca1cb23d0c5e10bc62d8a3c9c5e30bba2d6a2c2c5850b0205d4960417182e24b4a3c8c5f100391e369a382ee890f450c44e417182e2182424392568af71d3c2bd925a8f13540c6da47198efa1c623c3c89d114e212431344dd8f0e13742678f2289bb410c26e8f108f0f40d481c84d71e1d1e161dd916881230adc048475f8dfa4da23adc0db0e751d3e1f48701204d1cf617882ef00a2435239dc5ff2ad5) (q (ReplayFast.packedGroup 6 0xdf463646eda25247a46dd422d8bc23732055c6090155072e2ed8930815702ac0e58dc2805b00b4675800b005a08b4499892f001600b43768bee845b00b41168cea88b732fc71c8b34845b002c49a845b0c1251d40fd882f02f615143c0897f10a65894452848507d6027604e822d0d520ab249ac00b005a2fbc2f086ec9267176c1a8893184365692497d4ef1b991bb62ff84550e761854071889b15a644a43c091eb0dd924b65fb8ae10f0247ac9678d608b3b2a542ce8cac9257227447389299a0a503462f4921a4660782434c5fd10de23ea42ac92118111e9644d917910b5168622b878123dd160e5dd8b010a3e29c2016c00b0ab224ac3d2858d049a160c28a92cf0b4224a422d8609105e07ec0bd902110d2151407c900d005a3c6c181906326de411c26a88548b43177c3d2858308aa1cec07185a08f4b24ac00587a5294a0d4459e950911611e96496892b00162454a5287a492371b3c76a47a58f4a185c44e88e70c0e11741a887732a12246c493c927124350345d447a58bbe185c44d912903d61e94490492da59e24ae3c0800a8b4336ac2d08ae08d37089434d492997ca168453c48b18c2e22743e78df11162240462642358e52050c11a47a588aa1e92493ca7b17862404585485da02a400c181904a8b072174551423380e6191c17882ef05764354119805c8b03160c2c049238bfa23ea126d57f049a2b42490cae114f247a4551491bab12414248cc89b22f24a2c42d4915919a002a489c421084a3272486c193140502d686a80b48687003c1a1490b8ce63642004c01300110bf621f82fc920f1dec4e448ff8e9a506a0cac5e3032923ee2ef861491bb17ec46e48538f02214a3f9c77d0fe50dd61f0837491f3163c97f42e1882a0b822c9c59312591fc620f87f08d0b110c34248f788be3e62479c46922790fee21083fa91c3108c48348dd8bba4ada46dc44f1c6d2366218949c91af165cafb41c588760712014c60300512356226844f1755234e1e18d56919f11342278bb491831784460472d8efa162439648c1884a009243cc32123311cb621f8093011e171c3b086cd014a08248bd47198ef6373234bc42508462dc2341c5e308460092339c77b1bb910761e1841c8a135034545430b97c657cc6a64181823257c2049c43f011e1d8a005c09300160c2c3bd8d0501261de4967830b001606045518bb519d6334c22785df02aa33d48f3859d19f617c412b8509202e1aec59e8e5f18bd0c2e66f800b81260604339800b0ef62bcc6048779259e181c3bd8dcd1ae61b7c6ee85ff23d61f7441487df0f32055407187e90616216c39b887880171de434185150be2095c2c486cd00161fcc31a81968d071c6439692cf0c0e113433d87a50b3a1a0c6e08d6523d2038c3f483c302aa1f7c3ee830b0e6e1e64414869707191e962ff91e70c22055444d92951ac11cb63038ad90b122b848f487e90fb61d1439f82090f9e029412b940f11122b9c53394df15611c6653c8bef0bbe447c38c956f0be2142412b901716121aec03f8ba88e334b3c5e883c30c221c645fd850923ee2c248448bc08e33113444e88a70f9e21249fe8b09278e2ea421089a68ce7024c0c08be11b0e2b3433985a11af519ce2ef8779259e11542ff91e70c22055444d9129116915c63118e47018202ec35e86bf0ae115ee211911b032625ea0a3c147172d140606a8ebc8127230433985ff089e024c2bd87f70c2a226c4539129109207c40a78aa312fa113c4fd8d0506ae0ee4669850119891bb69678d508af7024cabb88c10ce6113c2ff8615114e2124457956d01c6181c38c872d259e4c943768ca50c2a229c42489fb115615ec06a8b788e5b17fc30a889b225225f4ab680e31ac11c66460872d0ce5024e3d28ceb0f4a19cc460877d259e1c6444586d7119e355c2ff809323d6055418f87df035e324c3cc85b7275d233e5468fa715a51e9646086730bfe177c30a889b22521e944be88cf0efa4b3c66948cf8ce617fc2ef8615113644a446087a512fa229c424956d01c622bc3be8719259e31ca3d2caa3118219cc2ef872daada038c570467383022fbc0c08bb5118206044678a790bbe19cc5d4805f181119ce2268673116e1e94423467398122e5c3968147884a227445388e71092545c3aa8673028e11ca02fc44d00bd233e2ef88c103021c642268ba908420c7c88f91e2911716243be92a3280a1cfc10480a51115232e2fe8bf691930ae415d84e88f5f17fcaba8615113644a43de889d11ce1ebc8f588c79a9a503463847bd958647ac6a0400d8f7a003243ec43b24ea21f413b48c199be361c0c085df1173224445c8614917f2bf471c8bb69173226c8948be10f8b47a46c847198efa1f1438c48b5978a47a46a148918bfa17fc5ec47e788aa1f9a43ec22307d920666e68b8927ba32e2023d1b3008d1ebe5618acf04062a2a277c5df0bba2b52145c44d115e0a2a1cdc5df11210e0e6f88e3918c906061cd838303021dec682839b089a06043bd877907064b3c42591f115e6377436f8d731b9a1b5c36e85fd09c208242778cb9056a0c7c945880e89df37342ef87af09de1ac41778b89042208c44868d3e85375694aa68dc283030604675818107060e6c14d8dbb0bfa37342f08425089a478c18f8c9a8f6b0c7c850429b83020e0c1cd8ad909de0a6c2fe8dba8537) (ReplayFast.packedGroup 6 0x12ec12282fb00dd25a620a840b06e5211e423886511f5107663b841d1651256e4ad8c5a92cf316c67f91611671258e594805f1709247e6f68a2d1ad5247647387cf066e10ec622822307a60dc41b78711021e007c88d8b8491af0814103891d123d0d268fb834889d7165c44a861287f314d41fc84ea8e4f047446b44998932512217ac72705e9257e2cb942e92bb2f744ba8d4692b7503467f4955960a38e45de424b83f2092c07e495181e2529c9dc494d9b26503463e494b88c20ec40fd81790e7a1bec1a44949830e08747e24941913a239c6f685b3a81a32ca2bbc89d0b6615da48acb7916560e3c5c4490d96ae080c58f448f967a2e0c12e8b088827123c6f6425d88aa4eea005c00b128100d641f80352945002e005841304b91c3e2fe870e8f7b17740124489857a102c2f981e90c8e03bc04144038a2a122212ec00b13b6252412e8403122a1ef400581a119361084486494984ba100c48a87bd0016181c952873f0e8a0a84489890d97de355c2ff844f0915100e201825d1b0d065621185e30bfe113c0ca8613004a243476047bd8016104c3de4947913a1f3c49e47bd8016276c00586d90f7925162f195f28f7b100c005825d2b4a15e43de8bef0bfe251430947bd84ba2fbc4538849113644a4201825d0bfe1ef434b88d312f525165b781951b0d250612e8ad88a3f341c28f8b4e927f2bfc71c8bb8927b2dbc71c8d2292732fbcaf98d5684af17c4a4482568f4b17f43d288fa878732945958c7b0bfa23ec21183c2926b501c6c84609877e069212ec25d0c12019c00543c3914e112c1e18eb68c7f227449143258c7e23ea12ec25d064a29e233ac13f0cea191a192c00b0f8e1df43bc85ff04ba0c944978a94864b002c30392a50e8a1cfc37285790436119c15b81031dfa16ec1f4832492632a546f88a66925f080c57946e38dc652a2289c45f24390976005841304ba144c465c5df11961852462c441056e03540674855856e2642289c25d0a26002c44e88e70c0e4a943e3873f0e8a1df4150885491172e745e9838f1791204622f81cd08820adc06a9157019e471408180e725511d9ea068c088d9704fc33ac12d07bb03ac077802a84bb100c005825d0dca222a12ec6750bfe144c201800b0af223ec372844f0bfe226c44e88a72252239c42491eb0c3207cc4fd814f01b64fe418b8d0904ba177c1ee940d1ae5097675e92650352094412e83ed1fce52aa35acd3f281a31b233ac5ff0a26100c00586070f8e4a942bc877d0e7e1d1449c889b113a44a447391eb118e0a8608182a08c8f117c18b947b04b2020a0d0c0d50d09066e58f940d16ad065621181a1032a25ec3e6819b2561068688d8423032a06844bd405b88ce181ca2686e704321dcc39f86e9056e110c33a864700b653122bdc8a7109222743e7889b2252177c1c1857b0c3119d62218467056e49cc33a85cb000652bc35d80d322421d9c3d882310e3e039a33ac467056e1b2c989912101a608c435a45138016104c00586750a261f1c3be8935113a1f3c5d48df116111b663be87c68a2719d448a84030a2519d6498891508060c9600582b7058a0bdc30384670dca4a940da83150e7e1d14776810304d624bc380902b201e40b435683251022231436c867d0cea409499990289277147c5b049398bfe23ea498c00b0826002c48a840307da0fa41dc892f0a261f1c3be8931126b248c499cb0117f245845d14931913a229c3e788492b5e5634a6d8afb1be22e72289c5ff0a2623ea497c2b71ce616ec364892d8c0e082495245138bfe226c289912916c225f45aa49158af2002a41ecbe3111e2e7a417cb9704262ea2400c6f5062d16ce44d889d22521f3c8f58e391be2318a2cece391be231ba2bbc7cf0b65144e44d889d22521f3c8f58df118f50f762ce83dc866315dc19885128fa722743e785b79be22ea22d9ce391be22e6a23fce391be231b2018c5df006106060aa84530301104e3bc87c68807002c10dc6070c35072e2ef8865107a5062055c243042641da04ec59b00d100b6a0686c1018a100a005c09d19d62454005802d013a1de41a895091a0a33d459e896b18bd02760168779001602742db85db0b66177c2f0860723ba086c0e586d701562fc48ce8dbc813b245404e43dd882631ea153c0b7288a501a0bdd21323d502760bd802d0ef2002c303845d06a216843b9809d15b21cdc5b78dbb1aae2fbc8f4845102aa0a9c3ee8d23105210cc23f83b907ba0e341218c36890710bc360874d1be203143e687d3275620cc400939e86fb0c74a8d417b805a1de4005837d0b4205ec04e8a7882f7002c016837d0b421de44968351013a30243608bf71cbe2c2204ec60712fe214c22e88a503f620bc241848502f64b2c04e8544925b0df4005802d294a181c22e87790ee61cdc1a885a12a1231ec2288b2b175231b49a282a686fb002c1be860712fe1b5c57089098bfe414a1bec00b005a24bc2d0837d06a210cc2ff87790c0e11744bf8773287a24b436b873707720f743ed87df0fba1f3c3cc88291be22d540aa838d04862424589437d8b4217fc3bc860708ba0d444bf87730dae1cdc49687db0fbe1f3c3cc8df116aa0df44848b44925b17fc0f5892c925f002c0168779125e542454a492f801600b4a52892e925b47a4496492f8b4217fc3bc860708ba1dcca84873718f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x227489487cf11ce12648f58d6d281a31da24ccb051be22e9a171c01700160b8c1a884990976131c2ef85fb0b2e184c44e88e7113645e44a692d301b61ea425a88a91af912ee64084c71b1a18346d0430b8616231ca0695f3173d126625d82e3001613ac3be84450bea1d8c2cb849889d712ec00b82e306a2177c2fd85970c262274473894d107a1ebc27085970bf620f40e485df27760ffc976850d0c26226c8948e3f01b622a43c78d9b0dca17cc323920f036912ee17183510753002c6cf42e3802e002c17183a911a2127e2ef85fb09d50ea62ef800b0502127c2fd85970c26226c8bc92d301b6182c4bf86d710b60ea2140c60b08d24e9c92d92d3039e10e44d89415061e0a0224fd2d301b6182ca77897f076e1b5c3d242e3802e002c171849f0efa12ec2cb85af20a112ee5ae8bdd0bfe15ec47d449f8bbe0f142fd85970c2622743e788e70706126e5908b62878b2d7464091611b410b8e00b800b05c623342ef85fb0b2e184c44e88e7078a15dc48695f307ef2bd4a068b0a878b1e042ef85fb0b2e184c44e88e7113621fc89483c50dca174439b83a9124e055c71f856f01b613fc18b83ab1fc90f162ef85fb0b2e184c44e88e7124e09744588b3c876f32846eb916116e90b8e240845d0bbe225c47d889d0f9e239c2d9859d1709069e44d889d22521f3c171412f89da04ba0d2c73d0d9e1b2437d81a18dde083200bc0170342213c0d2843b001603540d38397a4b64b4c9fd807103c1069e00580d51d7a2b1c2ef839707f20fda0d2c0170342213c1db800b0bbe127c2fd85970c26227c3e4889d091e10ec29988a5097605641e2822324b6150c1dc81a7034a14fc042810f109647c424d94b71dba1a348e891c706ed150e99f82a88a7f10ec299860b08d2069c0d28085021e126c6f986f70de23a648d78ebe878b12ec1f6853f078a069c04282758ebe09d229fcc2d10fa2c3a25dcb4d10fa353224fc48f16ba36342fe88fb113a21f46d0448f8efa408c2c4884b23e21a3404743b780160edc1fcc46724e60adc21d81b527be03ac1238073115a45ca1fbc48f2be62f821dbc1870bbe0e5c2fd8597093e123c3098159113a3f343be887d076d0e06a5b8ebe86e3177c6678d5d0fce2f320d0c0170016213c1b883f90bbe0fdc1c0844101aa455c35d82b70bf6165c309889d11ce226c89481a1036a0c2c06d87571c7e10ac5db43818bbe0e02247ccc904ba2f121c0c97101aa17ec2cb8613113e1f2444d912908824f1c1db8593070217cc0f4810f091e0564304448f916a33221fcc371072e0fde06a844124b655349fd8920872f177c4ae437192da2342194c3b928290b8e25d91e912a9005e1cb8017228e0adc9ef8246802f0e5c2ef800b07f2005c24785fb0b2e184c44e889f0f9221dc0e683370876118c2ef80d503263af41c083f70652043ca2e87111e3a0b8c1b883b912bd0fde2ef8193076e035475e83810a1a239c2fd853f05de1aec3ab83f107ee4eec9f584e117b114fe231843b066e073494d80d5123605fc75e809708360ae4117853f265e470c90c825f0c6a1cac795453f88c60d9c0f485c503161bd43bb448f8bbe336c06a81931d7a2f74563848e802f0fe41cb800b002e367a1c0cbdb04ba33621b7c8e70f9e2af200bc0170b121df49e28381202d005e2ef85970bf6184c44e887711360cdc21d80170a8613b41b8836f025e1c44087853f28ba2d6a276c22309d9150e2ef85970bf6184c44e889b07a613b40978b610a7f21dc3e781d924ea366a097c43b1d620ae42318337039e4a6c09783770e421ca476c817f0dc23afa097c143025e05f42a2852689db10ec75882b908c60cdc0e7929b046208bc0bf817d1d7e1b6c29340178bbe165c2fd8613113e1f2444e889b066e10ec1db849f161a0ee400b449f9666097457e43b799c209745f14017838e239c3e783370876118c3a68e470c4649d435d84ed016e08c441b94af05e24a6c15c817f002e15940d3808501fa03cc7258079076d0fe6891839787f220441fc800b072e23442ef85970bf6184c44e87cf113644a427d80db01e238fc45f44358f9e18fc6c6439787f20adc21a86e50f0250f4af68e2b072d0fe62ef800b07f2150c2b4853f0b2e127c3c7453f88c614fa2b4c3511b3d150e1fc854312da0ee4231915c8a87002c480856887f3002c1fc835112de150a4b8cbb704ba32f24b7c59712de127e263954d0d6616ac24f496f8bbe1e3a4afc95f17c11e3e5f0825d19bd150e66d8d0f0a862f74263954d1b1a3684563878e8a8717fc47d889b2252150a3c7c6531b29123eaaf80e31b190fe6005848f1202123c3c7896c83b3071c286906b03b2046c1fc496d8bbe17ec2cb8613113a1f3c49d8d1292031e3c468cb5d1a1e5544480478f8f0253da247c569091e177c2fd85970c2622743e7871b961238e45e0448f8bbe17ec2cb8613113e1f2412e895f198a046424745698ad2193e24088fa8ad322743e783f489772dd471c8d28891b2d7471c8d0e87eb193c5c142558d1a1232125c2bd0a2509162f981e907ea15520ced01b1c4607842e2812b0a8a092a0c9c0d50882406c0f083b102564354758409781aa0f4c111914f1da20ae40c4809704aa4fca037c5fb0b2e184c44e88e7003e1d34453884910ca226c22691c108e606740c9871b11a215a43c78575080a) (ReplayFast.packedGroup 6 0x2e0a0f4d3a3090a102c1ce831483b31de4a7a417d8b2e17ec308889b113a44a43e7817d0e3647a40ceccc51c722cf20bec5970bf62de42c1876d117a115466041459802152c1fa408387620ff407481450a72020c20480d1035205f49ed4193a426567208bc44101aa064c0ce40bb8bf6177c30880bb16fe1c9c5a440bb913a21dc3e7889b1c720764699406f82ae11548f3405f8bf64dc200bc06f00be131c037805f002e177c00580bb0bf6165c309889b114e44a442495db022e11142fa8ba9084222bc77f81a7976a041c5e8411780de4f1c02f40bba78e02ea083c5890efa19343668764817712042ef8cb318021084227848b2c0255b46b5831f0646036c67e84931889017e00b85df001602ec083860b00be17ec2cb8613113a229c4738849281a22bc30580671a09017e0338ded00be33f2083c5df020e17ec2cb86131136227489488e72bb61d9a083c481040637b205dc0bb00de005c00595e3020e32cc08b85df0bf6184c44e88e70c16019c49441178bbe17ec30988a71092045c65c84250515045e2ef85fb0c26229c424844d13f622dc44e88e71972305435a801f07a610f419b871127e252f410741078bbe32cc2fd8613113644a4aed8ba88177041c05d806f0016165c08b8147888203541cb41178c16110406a954d12960782083c0bb002e177c037800b0b2e17ec309889b2252576c22081cd022e2ed415b80910dca119c9ef81b522c618948e985c5056e110406a885501d607a402881070055045e2cb85fb0c26226c89495db028e302205dc06f0882005c00580d5017611a4305925b25a64e9c0f08071020a06949fd40bb8902211c22081cd017633f415b846710aa231440883f901221b949ef8315036a0d0c11e87090c4a094c075802b06820a8205dc44d116e27ec48f8c45012e34e2037c0bb00de045c00b800b1706069c2ef85fb0b2e184c4538849165622bca648b3c834f2e0c2ef85fb0b2e184c44d91292bb62c2205dc017022e01bc00580bb25d622743e788a710920bd49fe85df1c7237c40d3877d299231348fb8c5885eb3fcc08793fd1be2108c2ef844d08e60a2c23f8cad07720bd20d3c7cf1be206545d440bb996637c43e7889d12463752037c117002e002c0d383710b2e245400b81170016069c1b8806f0bbe165c2fd8613113a1f3c6f883b70175030630580c0876f182c1e180c181e21b9495283f10a4d02ee2ef85970bf624ac309406fab1a177c2cb85fb0c26229c4248eff113a239c3e7844d115e27ec40c898b194a2cac3a695170c461f9427081c71fe6207435f86bd018202ec03743718c160edc2fe88fb113a229c3e788e710920dc44b380f10a4e13ac20e86e5254a0fc618b946123290dc62098962834f045c00b85df0016069c2fd85970c26226c44e91290f9e239caed85b707ed069e1f88481040632ca08bc00b022e04463be90170be2192a037c11100dd045e0058017034e045c1b883c50bbe17ec2cb8613113644a4aed8c0886e3045c0058017034e0f142ef85fb0b2e184c44d91292bb62c242ef85fb0b2e184c44e889b2252576c3e7915f1c7210ec5e041178016005c0d38371022e34142268b890bbe17ec2cb8613114e21244fd889d10ee1f3c44d842303b211cc6f38d3f025e1b7a08bc00b002e069c1b88117167a177c2fd85970c2622742359275086a13b443e44358b2e17ec2ef8613113a1f3c71c8cc4822f177c2fd85970c26227447395170d76007c3888425114e212422688b713f611cc1dc8117169228cc58b41178bbe17ec2cb8613114e2124212844d08e60ee44fd889d11ce545c35e86bb003e1944516874d10ee1f3c432889b038e0764455911b21fe57642708117022202ec46b92ed00df144403743718bbe17ec2cb8613113644a4aed8c090bbe17ec2cb8613113644a4aed8bb5028f17ec2cb8613113644a4aed88a71092113445b8146834f069c2ef8371078b1b944fe43718a5e185444e88a70f9e239c42485251bda1094a8b84730d762e0c1fa83b92bb1069e32785df113a1f3c0d383f912aa06545c141a787e2229c4248a2d113a177c1e28371116e24740d343f1980606545c243c59762065459c430b9d9a149a171d3fb237a471c29082458bee3b742d7953e802f005c00582e309320914185849f072710f4305846925a64e9c074818901ee07821a4c4b9096e15c2185cc8109762d7421a8df0848b002c24c824506160b8a17ece9d18e1050619b81411d7a52841e982fc86175544170c77d0691091624c82e3002e002c1e2800b0936165c2ef85fb0c26227447382450bbe0c2a122c5df0bf6165c309889d11ce217c44d9129087a073496e894d09c220f40e493bb04ba38fc1f883ff19be036c97686e5057a142c286831728c209640c48245281a366c75e82e1072606a2122cc8718fe1d54388824489372f746408da10bfe080a1e2c5df078a17ec2cb86131136227489487cf11ce56bc9dd825d1c7e3a741f880db118e0cdc24d87cf0bbe37c40ee8c8718a202dc37281b501fa0c5c205827d06dd12661719625093114ce187838089330b8c00b800b093214cc2cb877f069114ce00587810b2e448c0c3853302b2055c44545338b5e3f8a24cc2e3002e12643bf91f70016192a24cc5df001612647108c012b0e17fc4a0861289d737c4a068b848933448c24088fb1136)) (q (ReplayFast.packedGroup 6 0x51c92d92d30fb24e9c76693fb231605e629982c2828308b41b5411d86a202ee0378017001602ec6e2811d0282234c6c341418b2e17ec0a0411d802e01bc6ab40bb80be5894ad2800b002e01bc6e285971271017e02f80bb098e182c0378017001604743808dc50b2e17ec6ab81419b0e112c3418b6e817705e4037800b002e37142fd859717de0a2c0a080ba8517341c4a28b42828304645b7405f80de002c02f828d24b63b34969860b08d201bc00581410be61484059819d870213a20cac15902ae2f1a02fc05f02f3002c00b8dc517de06741a88d868177487c6ab405f80de005c00595a50176165c02f889d0f9e24fcaf9851e8177371c6a98b6b17d60a2c68f406f80de02ec0ca813da4b60ec49698179035204f42a2419580de02ec263819485431784a8b4195817601bc0418141802e0a8a05dc195017601bc00b800b054205045f788511b8a19ec0ab85ff0392184c9dd946311360ffc227887f1b0214348f692ed09fa35fa049c77d0b12024c106c62904190a8600b8bef002e02ec005819500de37147108dc32776113c6c3419580de02ec23183d126d502ee0ca80ba8343576cacb88bc832b01bc3be8589281e380433281a08177005c00580bb1b8a0dac2f095792aea3da469240bb86a201be05d819500de09763be858923e2212c37082218e8205fc052888880df005c0058b6f0bc601ba08ec01700161dfc11088510b5605247dc81d9168604745b441d98232046c68e41958176005c0ec897316de005c005819506824baa0ecc01703b22dba106c6e10419076600b800b0bc607640ca805f1136227489487cf1c720a820cacd83032a2faa0ecc5e30176005c00582f517de371402f825d113a1f3c22d40bb802e2dbc00b8dcd051a0decad2800b002e02ec6e2805f114e212444e836f03b2326c45780c119d50dbe19b84ed08760dba1bdd5a50016005c05d8dc506d7017c1a0c89b2252361caed8bee8543342caed893e8177569400b800b1b8a017c44e828d16de0dec05d428dab4a002c00b806f80de371210ec7810dca0a820ecc0171b0d06767b48d22828b22bc64d40bb88663734b158d5680df251c02f4029abde348a00bc00b002e1de40378341017605142cb940f0d9a3804a9e85890052271c1b5808e805305142cb85fb2a7a4f1c2ef80290c222ea45e088a7079221241cb8bb506e2061c10e81d8828b54f42ef8c01089e55642ff91e70c22055444d8d6b22520dc42a440bb868201bc00b800b0b121de405d91f110964ab437081450bf6165c1e1819d087e023c3b086cd014a05fc146419d8bbe184444e88a70f9e212423f819d16560e0c5a44145a3e21b842c48b831baa0f0c2fe8cb31cbe0e6c35d86391bbd02ee3bc911f028a02ec1fb91f70bbe00a45848ba907362fea1fbd11f0bbe165c0148b090eda2f0205dc5970b12405c81185f10e2216ac05d808f278a0dae370820d129102ee2cb80ba828b447c3bc8c01170605146598df10f9a44a48f5854906e235aa0a2cb830ef2405c81185c50be210dca2985ab2b0e377c2368145204e0dac4c4438387920e5a1a0c01700de002c1a0838287eb036c40743418ef247c436b877b08d6177c6f6890b0bf6165c1a043838016005c037877b07050fc68958397884211344d343838bbe37b40148c0886871f3443f8856850353dc140424582325042037c39700de005c3bc83c3001601bc1229551072e131c00b8779109647c437086dd0bbe0fc43a5828d087e0d0c2fd8611113a1f3c1c1893b16810fc6aa885df0e8205fc0528889068617ec45143439b1a17f41a143c3a3e21b8436e884b0da2408c24786390e0a1cc433682ef01ee4b4a1cbc06f048a002c00b877923e21b5c2ef9551121617f41a0c9190c210c2e3a5828da3e21b74956884b08d2073c382870d2046106c1618ec506150916152800b002e1de442591f10dc2182c23494ef25a6496c1cf80b327f601c429091af048905f67e289c7076d05ee22991e680df002c00b817b02fa15a41a8877900de1b942e887790b2e17ec21e81cd0bbe2f840ab861123ce226c22991291a9638fc28983371df6036c15e88df28060a32037c00b02f601bc2b4417d8016005c0bd83511b3e05f41a88397030e07661a883b680df0d44037417d8ef20d446cf85970bf6177c03786e50ba20dc439b890b17c2055c308889b225221fc71f856f01b613fc18b83ab0b5e3f820a5c20d0dc2486c0cb80a5238a4b840a582c280df165c2ef8cdf00de2f820bdc00b02f605f4a5283410bbe2f746a3815508a61fac6bc417b801605f40c385df03b205ec1cb83b78e020fa47df439782b2055c5e2417b97ba351c24685ff02f50a2e2ff818083b3233400580170516165c2fd845d0bbe0764308889b113a15dc89487cf16aa3a7438d428b88ba0764145417d802e002c0be87791206367c1a0c5971122177c5f081570c22479c44e84550f9e337c1fc959c82fb1de42ef817d119a2244aa8834306820dc62c486e528a619342e286cd27fe1bfa1a1cb5d0eda343a17ac4390c361714083417d82fa0bd21a0c6111136227489487cf117e22f422a8b331c7232f217ac8911a2655443b68b6082fb118c2ef81d90516165c2fd877902fa1844372889b113a44a43e7871b1c7e036c150c1b511be42ca145c5df090237541fa87cf113a1844af18ded12d6) (q (ReplayFast.packedGroup 6 0x76c0eb835906ba16e416b82cd05b5144630186051ba5143e3e691291ade3a746f44233846634ea163c1c708420464163450b917a142a158c3e9009a0ac2285cd6923ca374a27ecb3b16a63a14194404d888a17d4a09804c89d71df41e18093177d127e72182b9024d062e045818b0da21df42c490172046171469d808f0dc20edc3b744578efa118c9678093202e34dc6618d2b0b8a180c27087750dae467221bc56305761c7c81d418b8116062c3be849f20461c4480b85f11ade50046f14435a70e115a0c5c08b15e2127c3be90170b8a44d460290170be20d1468084351fe61f3489491e91bb101ae80b85f1068a408c9a786d1088620ec967818b02fe01ac32f866d05de03ec26184dd1b65029620784150676230a045ccb515e20294275808b0a222bc421b8df10f9a44a427e8e9d0db237a227ecdf10f9a44a4227877d09fa48b4adf8c2481df3804a398060811732d4077834529e6143c1f3808b068a532436c877d0ba2142c5ca408b889e022c623450f81de0d14a79850f0a235324602450f889e37c462a87cd0ef244a427ed4530bf207cc06d86e3036a102c030c5890ba2514c2e2806081df0d14a7980ef07ce13f458a8fed25f24e14a40936889fb0d14a0584450a56550c2878fed09f9143e84290cb11fa43b416986fb21d5142e19182131dba08e483c44fd986230fa077cb870bea111423c9167052603bc1cd825120b6503a275c2f5014b0294578448d81d2028409381b8886f2e1ca258d3a814b34040528cb484af16243be8256814b02947718437170e123406285ed063e108477185890efa30140e7860b1e864b4c234884b23e2036c76280b31dba1b5c370924300ba13cc403870d0f9e106c0ef843f0869123618f849b09d60884246425784ae1fcc10c82090e3a568a275d4f3192d10de18f84211dc61df4a25940f22ce1aec05b94f328ae1ffc70d40a58efa118c2758cb51a02485427e40658b121df431c80650d9a10dc05244fd980a2e1c24d8dd887e30fc48f444f9911a4d949ce44f38b1217c476e819884ab073c9698469109647c4762825484431df427c872c812716243be809303161d1c11044eb839a459ca05944b088a503c70082e5238a12ee3668730826f0adc09b936085170f541454465856e119205ac0d50a8a143c0b680b4826f110430e80d503c204dc09283dc897304c40f142ed82e606e2163c5ed018a57843e888210f360eec1978359058e325a0cfc443056e0bb48ab846724e608c43d886e90dce45242e5819e88cb4ee4509846501e2059c0b6895100e604da25bc09500550a2e19b936684675484623401588ce0adc221801501de091c14591c50466096c3748282893f4f1c5c3449ba98e47a209bc0a101f9049e09381370055095e2d2851504ad12661ed884c891b328c6e9846d1abd0d4e11883532931122e10485a288ff088c1f0880a88e31694964446daa9637c222dc1270055115e4bd8473089a2eca21bc17f25c910d669d81211bc500360068122840b08141038832883b1e5c2b7441388e220fc402882511e50ffe300945487fb179427084f283d3115c3c086e503d217421fbc4b51fad0ede34386fe874b071c9ce832b8a1a0caa1cdc0ef04a22002095c12b01de0c5a1c1c2b509050dee839883f068f1134190834686e33b74355436b8dba05fa1a3c3c108dd0a3614684c2825710f473a812b066706a40f342dd910e203210fc74d03920ca4360831f056a109422687db22521f843ff88e70f3e20fc1fd82dd297e3894199839701c2037406186590aae0f043f6821e822f037c08b41a18bd606821a0d1e901c61f841fd4329889a0eec1978f97072d0c2e2f680c5068e325a17ac77d06e10b8e3be83c285870c7c04642a3855e3b941f4428d8f820972145c2b708be1a02140cf4b0a623cfa12ec68f24e20c5a10ec0ff0afd068618f844d275106561d28ef882fb00a405d8779002e002c0be953d020e061c6e28597032a06844e38fc48343005c05d8779005205f4083953d001605646e281950297061c1db4107a81e1b349e385f50b1211140e684630126041c0a5417d851605661a88029802e2dbc05d8779002e002c0be91f10dc200a40d08159087e05ea0ecc31f108505662f18dc50b2e355c0ac821d1a450686014800b02fa02ec3bc884b23e21b74370801704ba1d046e280a50b2e18e42d5814903b23ea2014c0bb00520a020bec02901761de400b800b0342061c1458dc50b2e06540be41a18052178c05d8779002e002c387828b06e237142cb8bef20f60682145c0bb0503005c11642459a4a1dec685422d8e32361a0bdc30b109500a600580bb0ef200a4140801716de178c6e2859717de055c0bd8187045a348c8fb85ab0b2e56145f7422d843a355a0bdc00b002e02ec6e2877900520a045f7859716de178c0bd89731a4505ee0ab832902810476308946d113500a6014845d0c1607f405d877923e2212c34680b324b64e9c005839f05c61212014c0290016005c05d8dc52b4a1de44818d570ef2240c0ca859702f62fba014c00b002e3714014811c843b0efc0a04029ab4a2dbc5f78453005104760058017023a37120a0c2451c7104765f78d5716de5694691893d20b21f3467591292c4e087205dc05f00de005c0058dc50b2e0b82037c05f00de005c00580bb023a37140a084690c16) (ReplayFast.packedGroup 6 0x501a05ac4951c46187409285c90169017e037805f0ef21dec2cc85691561166669280171565017e02f8ab0897b0c7c25e406f80de123c675925b02ce11a430593a725a603a40158191167a04ac14d8d0518be1dec8b0448f9546005c675448d87720ed21d9d5a52b1a11345bd87b516590ec618f91e285370a6c08c436f827a06243058469274e496c9fd919725a610f4710956902f247d20b7c461066e51c41ea816f0f7e0ec4246406f80de0dbc095c48f02550dbe0bd806f8c1611a403787790ef6212c39b83b3022e2e24211836f242a4b4c92d93a71ae6036c0748167024e0dec039847f18950ece037877910961cdc8f886e10ef60dbc7a18191242a4b4c92d958d01b603a40c18d730e961c141bd92fb18950dbe037877b02fa2bca037c60b08d2166421d806f24b64e9c0b3807307660a6e37d86ef23e101be08b846b00de0a6c0058af314ce124430a889d06de21f22ccc44d0b32064490a92d324b6563445280e9030656942ce8f430a5e478a2cec31f064254ac60a459980de002c2c18ad915e62a545708a67071e3884ac344918bf61242297c5fb0a5d165e210831f290d164e18f83868b0702ec2bfca9527ba2b620c8d13f2856034406581908af71b4405b81f90ec115de36b877d23e115c63bd8d3e8ad354f40144565995a166c64745578ef62e222a5d5fb1be1150e13b889c8a7f56345c091e0872b108454b43878bc64d8a0f6c1c902aa0e1c0f6830105f6209a025c04b110505e60e7839502f2106a299c44f122d0b260e484530e9a3a743ed87cf0f3e0b24311418b839e11a48f8884b25a6062c92d452581b203f21a6c5a510450b7e2f7874d084e031416f940d11ca23bc419879b0699143e19784512a2a4b120fac45503e90bb6a2c813505d9142e37285d10f8e1bfc76e94b70da90b3e2f7874d006a454c16795dc873f1e041cf42df8d82031416f940c89fb1e0437295ed08ce1214950840b27be4a0c18a44f5a8b20794068817308160ca43d844eb813606cc2b94457a29a48f433286fe886b420c9c292f92706439ca8f8f5c862705a4a7c430b88561d3447392da851f118414742cd8026003c0c6418b861e3f1a008c0111c99052e33287330da9022e1668de8802b022c17180148233034c7614015802a4f4c045406ba78a0adc36886852046405c38f85c901ce1ae437f808f0d1603dc18b40158316063c035811914fe0fb40a582210029075e20882bb0431052e0c386428233022c00a877d02324f1411184430eca1d843d989530b8a172c38f929b0eea1dcc346805c82331b44045406b8126005202dd3fb2491005604593d31b4601ac0eb80151ade34ec035846701160adc221805b01e2182c29383132a8a053c120884b0ef2058202dc32f089601ac233818b031e53c404582b70296016c3bc89fb023253b441f406b9b4601ac69d42b191921762035c06b0f22022a035c06b0316063c1f483c901164f1c185411997da13f4583406b8232022c27581d705621de4035808a8563062c0c7877d00ca2df443a411983160ac466e8d111b0a075c5af8429023217b428581da85630ac4045818b03ae115c0c794f1086a1de480b85f1029213d222bc4571a4113d6967808b202e17c40c58b7d0bb6063c2d58fa909ea41645c344358a1e115c22781eb083e10d427e8b768a1f07ac6dc8d2119d2107c21a430b831e05241858fa52a622d1a27ec5ed2a5110de2d381bc87670bbc178822f08220ae40c181fb03ee17340768127102d0b6e36885bb01420f8421b8a3284ab017481d917c8317062c045884f1b4507e617782f10cda104491741918306171c2e281fb03f2103c0768545032204320c5c46b01161df480b85c528a6062c6e44015802a022a0ebd3c7011732d40eb822103ae022c3c183b312b22bc448194ef1efa30145c3850f05b5022e0458da282f71df4049817a82571df412a408b8116063c0eb877d025613f40bdc43f23e20884370817a84ab10fc2c492ad1e860952289c0610d2a0c5a095c12b1b45142e3e6912923d2363a16bc1b9014252e2095c2d703ae2bc427e812b1dde1df48fb8c0504422e1c285921305b504ae27e8af10a2617d40eb8d010efa3804392871f01ce431c0954513a3b6075c3be8e010e4a1c7c3f98eef072e20fc894850b180913f604981d689e7073c3be82570c16212c8f892d30dc202cc279433d81d651ea194c33d02524f6a0ebc8cd1b46075c16bc18f01150b1e420839685630bd4680408b811637220ebc8cd196a34ec6d182c705620b5c5788d6f29920f245c381d7063e3402163c2b105ae476c1f4925f05ae052c36c82c6861705245be8fa4858f0b5c158952523b60fa47428af11dde13f418582c7065233a2185ccd11aaa0ad418f830a856332d416b804d056234ec8ed83e90a26368a0a5caeb029503be3be80ee85630b5c292877d1c02503c391871d0d8e017435382b101f6459a292c2d70b3e16c43a742d7941a0b5a032c77d0b120834032451f86460c7c60c45139fda311a16bc2f50efa16249678107041a01946d18af11a0232d418f814905ae2df47d141078efa041a206d24d25f203f21c8ccf3048630ea1aec40d25a50d660af83911d390b6e4a78df11b7d0b5e2d5952d2029075e225842108de21040e381d6859b16646d941d782320cbc0eb4163822a058a0ebc81f0f9e)))) (q (q (ReplayFast.packedGroup 6 0x40420a2c6c70076123c0a2827704420bfc2ef87e708aa17fc2ef8ddd16f21b8c30a42ff8bbe1f9c65281a127ba0eca13bc00b13421afc2ef800b02664c442a3942b0b1a06a4373864e828b1b1c01d848f0dd6088413b81450016115434b86ed027620fc23a847306420ee461b82230f7602842b18307263a1b2435382fe868346042c04145801609dc29195a5091e11542ff818f028a44a40f9861923d21a5c6de8b67140a324c10e9151115d051641f814484ef123c1a082770de337042cd8da884ef10ecad2869708aa17fc3ca8613004a038c44e83b91b7a09dc5b3434180160e9c247818f06811bae00589a111c6002c09984550bfe4c4435f89131b86151ca15858d03520094373c09502ea0ee40dc403b8d8e002c247803b0ef21b7c37588e30f962d8430386e70fb61f3c6f88c85121624243f486d70e8a1cfca998103081e10442dd86ff22421aac862937c8dcf1f2c37346ebab92088448585ff23d244a444d95670c211ba66f887cd22521b9e8f4890a8dbf0884116403b801600ec3e595750d8e123c3f38d908db72d648b08c7c8d9b10c42ff87951d82184c437821c8077123c36385ff00761b346cc8b6103a21f12366c2211b4d00ee2ff800b0d9a361c4d08d99190a50ac36080b7007635ea366c00b2896369a363c05f0d8e088435a46c780be123c36386cd089a1b6c36f86471612232c371c43b084a2274453935904ed1b7e02f8bee879f1a0c1dc83ce8db7002c09986cd084a0884abc844d2622151ca15858d035202540ba81b90772447c01246cd84423022363c05f17c11afea25800a83a310c40e8464f8bfe11544609465004a038c2108ca68b7304ec2d28eaa86830d04ac684550bfe16e40f991e90c322de445988410c9e1f3c50e821d1ba116e6ac685ff0fb644a43e788e7107e226c4578cb9003e2cac4748cac868307242dc85e10bc62dec5ab8341165914fe22a85ff170214fca32831f01c6329235ec7a108aa17fc3ca86131d82038c44e8b591b2627843e792ab04391ad65f0877b18111a6e2f185dd16051a3e05d8a748d033ab430c4101820220ca336c5e10bba2ff232fc0bb15911966050814f2919193e46c8ddc8c8f2ea458493dd17dd190e3ca80e31b2118262c786248a87036cab6448f80623312202c0a127e50f3e21d854308910dd619b843d026650ac0b982d6822b113c21285ff039217843a6858f11f2492c4608ec111362274191815f02b6239c1e7801f054220c438982cb143500be2f1844f0bfe226c44e91290f9e18640f9911b21fe047c08a802e8063123c9308030865b08740f940318c121d4420e805f176a337c2478609065a0dd459e8425135617fc2f0818f19d600c4894956d0c2a229c3eb821d0c310cb6196859b19c50dd61ba88e319f50dd6196858d0b1e151c67e432d884a113c2ff81c90bc21d3492586131182227443287cf11ce007c1508711065a2cf430e88f518bd0cb61dc843d026638f49f8832d19a610141e082cb18360dd462f461d8876113c2ff85e10c261a0c375889c843b018c10e81da8c13123c30494c11a0918263048d05044233f42c7836f19f5182602f8609176a1874682400d806e003230ec61d0ef247dcae38cdf19fa113c049863f99a618960af91e68c3b337c67e861d089e3b040af809319a518761b795c68c1308846824163885a578405c81db006e058a2ccc4210f79107666f877b1a090a6e2f089f482df02ec551405f82de017cb128cc480bf05bc02f8cde82df0a6c92d92d301d2060c04d9215114a3d0c0b7805f1a26213c3c0884b27363b7411c9277183e5654636438d896a10721b2c63529b10a6e14d92d301b6182c0b7835129de25fc42786d7005216645558a59150e2aa436080c510b648dca0343098032003c04a80ed0a490a6e0b7805f1a2505e6882910f213a3964886416f80be11a40bc915b02dd06160c292d51d7d05be92d92d301d2060c14d812b02de2294184430fa5a6182c2348ec5061e447475f4309a4b64b4c07481832a56026c0a780db08d2073c6428d4b1856369c15a845104860c7418488071012239c41487970c120ee41c6873710963afc378830f06c918262348d9128d6367c297925b25a603a40c1809b0c164e9c093814f03861634304877910961cdc2b784b51af5182664285cba81a361a1b7c77d23ed05e602f9625159a05e408b802882f311a4005817906de2b320bcc433224a448c96980e908d2182c9d3925b27f605e41079197248d0dbe005817b00524b4c07484690c164e9c1b7414382864ba22e4c22b2b4d16de6cf85951af512f62c78b7e8787231c6a04245885e2caa037cad3281a2a3a02fc05f00de331202fc06f00be485445292d301b6113423583c30b6e1de43bd91f10dae09145a484c7016a34bc63785fd09c212f2122c245098e2d0a2dbc3c324b6059c234860b274e3d0c6918d2d169234e426380b5035234fc6369459071e168e2c78d328787496c96980e90306026c06d844d0bc6108c2d187790ef647c436b8d2d0bfa348c42d886b10e21e643e788491142446c6f88611021e16340e183b908de0c8437983c3055a089463643c3981a0f0c61045b3888e062a2d1c4230bc6496c96980e90306036c2268d2d0bfa348c49193dd1eaa226c44e832122f21f3c42d81dd0dae02dc8f88c6d0d36307a2ced4571006) (ReplayFast.packedGroup 6 0x29c36c86e2805f047c0538b2b0072058c2ff843f0bc6184c44d91290dca1df436c809300c2174434a8459005d047e08f82070fb2047c34d80a704a21f6436c95c084a31f6436c84810c2622743e78df117dd081e3ec8b08823f047c10380a70db212f2103c11f16fe047c12880a7087e17741034251814e00e40b18b60823f047c2f180a7087e1b943be95ed00c21a5422c422986463112103d46501b6066e372877d0a2657b208fc11f014d058e21f8368823f178c2ff80390db250a4ac08613113a1f3c11440a782c61b7c0cd816317022cac1a2803928520bdc0c78c850aca0012017c2fd1901001622784310e9a17fc0e4861328ca3b0444e87cf11ce58b40ed81dd043a1d543ab802f023e029c3288529000a4fac45d84e309c21b120cdccb902c71f640b18b090336058c103419b82c61f64604416382c62e0401c819b171250a45b085ff0c262274473842f0eae1d3444d91290392113c92594651182186419182cb01b6053c58b88330d7e0dfc5aa419b82c600e40cd9429170210b42ff8613113a1f3c473875711ea492c114cdf11b0d066e5c081630e1e17fc309889d0f9e5744087889b2252113ca3286830c32036c1dc814f08ce1b9438981b5067a0c5c20a840b12d23b440cd825123ea1c1c11485728e2700e41ea83371d821e540a780db242206d420595568e1f00e437bd4291b4d058e3ec81631612058c3ec8c0902c6081e3ec81d1a2c22fba0b1c7ab02c6379c2cd8db482c72e040b191610e9a0d1401c842d0bfe07240c781d1089e00d489481f103e6053c06d81b5056620cc103821d0f9e2104a51847306460dfc62084991ac90746a148d8082c70d1401c818f0b1e1bdc080c5ff11b207443a6842d0392113c01a8619294611cc0f980630202036c47781b50f360acc419820706fe058a37bc0392852559a080c74d085a44dc72387130596040225ec4bd17051b8e3718cb286d30f7c1b446ed92f223e459346938d263212375c5e10bc62cb2371c58f19591b7e3ec8ba88d2750a401c468f8fb200e4a148be08cf31c448dd464f8bfe236c212870e8b33563446d4543971e2e4c5c58b8d08961662284c15f11b511662a18316872b163c62043698f0611621abd2970dc6099a170c3270dfd0a8603c94b08337491c0cd837284973a7461341d383a6092a0cdd571001e099a0bcc5950b1e36ba037c19b169d00e601c834507f2140201cc3450a0200e43bc85d10dca05f4005806f0e324a6489194b71dba1b5493b86fe80df0d1428080390ef205f43278751012601bc0bc94c30dce19e20bcc00b15d901be0be8a78807305f40bc836f05c205f40bc836f0ff2002c1a2850109221b94327861300de226c44e88a7066e448c89487cf11ce212437682a106d20d5c00f861928ca0ee4388814f01b606d442694032b5649948c886df00710da62848ac285430dbc71082a085c3002c24895e3125e2b62150cadb152e37c4534406f80161244309889b113a44a447386ed00de1bdc74e836882f3002c0be83450a02124437284ef0c9e561c309889d11ce1a3c0bc82e101262b34037946501b651841b4839505360a8454a86c1064629f21cac44f15d22a5c541832307290da60058ad715de0e3c54942e18c9e1a3c005817d092213bcac38613113a239c44d912905c21bdc74e8aec82f31c6c21e800b02fa0d1428095870b561bac3c184590a56018470085d10d0e48fc1b48693040205e238dc00b02fa124427795870e351a3e005817d092213bcac38613113a239c2d58a6f0d1e1bb45398a710efa14342708ef31dea4bb238dc613113a1f3c36d4719959a1dec57946eb8c9e1c64248861314f2226c89491230dd62bb238cc5e10bba2ba2298c53120291c3e2108cb88e132d542bc8b828def2adc544940d15811bb65378a7b281a29aa375ce9d157d1ba605d8acc8dcf113c2298ab4890317ec24046e38d2a161a298d0030ff621cc1368dfd1fdd0bce9ab83168503178c2ef8a6084933d2c140853105e6092236fc415081652f2037c06f15c50d8639483611ded1b6e4988ad88d8f10b42f181da8d7f0f4c4264697856e10ec456408181020612327c3450fb214020c4c18903c11406a52803b091e017c0be864f089a14043bc877b0cf3156453c8af3012647dc33d8abf2b0e1892280c05f091e00ec0be864f14f2156433c86972ab224442f08523089a0a6c366831f14ce140454a46978cf20dbc579467994f211342fd85592b0e19e434b85e10892230414d889d07720c8418f88e7152a545c99686bb0e2228cc54046978ab2561c57485dd28ca038c57146798ab21df4325464f82fa2b3210fc21f1d390e562fd85dd0b1e478414d8394896f4c44099942b019603440d480d7012a06e21d9c5ff21710e9e2cd8bfa865b026c25b403ba94a00ea17fc77b084617fc22688af006a210446c91290f9e0cb430c403b8076123c02f82ff074e0ecc600864f0ef637b4a258093170635ac211867919660b6c622854922560d1a33cc49b1ba9193e2ef85818fce37521d9c01715d90e9e01d8d9e85ff00ec6e2427781762b5a0a2c6db1b2500ee005848f0d8e00ec0a287790ef61b7c13b82210aae0e9c2118d730dd232e4485860701c624243f486d70e6e1d1439f953306f6040c20885bb189509de36f877b00162684a258cb9063e238ca15935d0cf2)) (q (ReplayFast.packedGroup 6 0x165464740dd8fce3292006c039014e238c00685e30bc204cc05c8345005e00c43d086eb115e20fc89491e916f50036053803911c60d14017803b0bf6184c4538849113a1f3c01884551d82056c44d879501c2037407181330172029c2918039031e064c22a83450072063c59292ab04a2076c0ee89930019064e45786bc826702e41a2802f0062115401c80a7027600ec2ac805f1c2210cc1ef81330b1a569411481bd0142025419c95d5297104ce01c80a71c2202e4ad2834500720f7c21980a7005e00c422a813b1d82053c16b840f08f9048e0c98e9c81730dbc053c345005e00ec2fd855900be00c40d780a72b8219b40918612814f06bc0538345005e00ec2ac8031007202e41658133097a1b8c2c79581023e28d46f38dc1043e3592099c0b9068a00bc0188455035e029c01d85fb0072063c3098ec1113a229c0af88e7109204cc5bf8b89165604545b04133823e0f0c4578c7a81730d14017803b02f20d1401c81af059600bc0188455014e00ec2ac8ec1029e057c05c8133092e2d52165d29f170106be1a2802f00be06bc053803928962c220d7c0a7068a00bc0188039035e512c16585dd0f262c9c457883f225247a45b942cb868a00bc01d8559014e00e4a2584bd035e00c422a85fb0f2a184c07188a710920b2c4578b5885970d14017803b0ab2029c01c944b097a00c422a879501c62c9214dc8af108a165a053c345005e00ec2ac805f0062029cae089790247229c4248ba9115e2f849308038814f0d14017803b02f2029c1a2802f006211542f1803b0ab200e43ca89791d82038c44e88a7029e1f3c42495d1115e043c05c8d90814f029c1a2802f006211542f181d500761564371879501c6048c29f8d90824707541a2802f0076156437186ed113a1f3c01884550bc63b040a7879501c6029c01c80b9021e4f0c65340a7868a00bc018803b0ab2029c091858f035e56040f8c1ff1b9d06bea60803882470d1401c80a70bc600bc01d8979113a1f3cae8810f0ab200c422a8ec1029e02e44538849115e190a07fce9d225622ba05cc3df086d029e1a2802f007615643718093068a00bc01d803108aa178c760815f0f2a038c6394037805e017c5d4402f806e00e401787d911c62c2405c80a7006e1f640e88c08817f0d243d440b98dbe00de01c802f11c604ec05f844f006e02e407f83d5040e048c2f08b1706460a6ca2d858d0cf1048e01c929d11c62e2207fc0ff014e02e401b80bf007200bc4718b89162e0c8c9d98b6e81ff029c05f80b9006e00e401788e301fe2e242f08b8316aa057c0d740ff8072238c2d282fd029e18643ed88e7171250345b740b9806e00e401788e31655018e44e88a70f9e21246f894a3064630e201bc1f1017e108c2f1844f068a00e401788e30392148c0c78037014e0dfc3a6803506d20814165858d0d9900de21185e3089e072429183450072063c1b780370e9a00d410291290d9a18642c68658806f0d1401c85e30bfe148c0c780370b1a0dd201bc5e3089e17fc30994651d82227403187cf223643fc6f880ff006e02e409187b9142a15d20f8c0bf007200bc4718395253a0f5410381f0872b02fc21185e3089e0d1401c802f11c617fc29182f7031e0e5405381f119720ee400295b90b32163441f82cb04a10e5605f85e3005e0bdc1a28039031e0dbc65c80050b1a0bf463d814f035d0dfe2f1844f0bfe39dca51832318950dd617e814f0f3a186217ec0a1291902fe01c802f11c650a45b08039005e238ca1480bf253a1e842ff869305fa18548b08039005e4a74a1492ab11c61e842dc833707aa4fb444e87cf11ce1d5c47a8d7f1b0646a495d8d7485fb00e4a14929d1b4d087625a87a8817f00e401788e328522d841a28039285217fc017818f0bc6087430a8c85085a178c2ff85231136227489487cf017d087601c9429005e321410e91611b0d087601c87cb0ded07c6375958d089e17fc1a280390276148c0c781f10c2616348dd871119721d5416582fd11c907c6375958d089e17fc44d889d22521f3c30c81f31972058e4c5821c817f07740ed80bf0172058c0f981f100c603fc09187b90aea272c0af89e686d3178422785ff006a0bf612892b0859700e409d87cf0fae210447895b9003e0ee433c4251a2521d340e481f3040a0872103c3e1066e093c97993ed2a5600ac0758e9682c7114c6a540a786de00be0b1802f0fb200e4165846b014e19b408f82071ebe0944ae084810c26150c453884908ee0c8c5d4425182c61f64165846b007200bc08f82071ebe151c2c68617114e21245fb84770bfa150c1288323089631ea0e9c3e1087a0cdc97981d327da4c0c01542cb82c61a3a114c1c303721634ada4163807200bc08f85ff040e058c2278251045235ac16588f91ac90b2e453884918f6528c1918c268453113c01c913f0bb6512c2ff822902be3b0432783c1072908a61288039227e176c30a88a7109232cc11494a284a300e489f85db285602dca258547096e16341dc86131182009444e84211226324442f8caf07fa329a0b1c039005e047c89f85db289650a42ff82512b02367c309889b113a44a4473816284a317fc01c802f227e176c2a3858d0c262274473944b285232142e58da6840f04cc1f080a1096e4af20b1ce9d0785047e1ea8374814f00e4a25802f8fb2047c5d4802f023e) (q (ReplayFast.packedGroup 6 0x5b63f38d2c81470c7c051410990d237c2080c5e30bbe2bfa033c02d175100160028d99000a0404033800d0212344ca6f81338f9a44a438541099a26540c0b88da6820300b45f0406796c200160028067021204040ef8cad29be540c3e78841113a195447c8c7b196612fc65c410182120404099816d03e233ea0b6c5e30bfe05c46f387870c2904ce22794df0242540c3e687cf211a44a4420889d063e195447c813319a6152425f8d04826705c46f685791ae50406084800d020234748b093dd02da34d2080c00d0266163c0068101091e07fc9ee8d1a8203063c00685e3020205c469f41338846178c22785ff070e1a0c760861302660c8c1dc814f113a123c3e788e703b623d40878757037e02840b88c2080df01bc44d419987761422037d12900dd04c64918b7880df18640a7889d114e239c4248a290caa01ba084cb2b2b862dfc5bc82cb02621f6c89488e7107e38b44578655021104c616591e9026223e459e817117121c5c14f8708826304c4165406780ae00b40338ba517d2064c6f8406780ce00b4a6f81938f9e22744658bee80c7248c5804005805a00342c695c3000a018c5f085ff0c2622743e7806d80da31fca6f8c6480db37c43638d810242342a031cb61000b570c2c6806d0bfe113c3098ec111362274453814f22521f3c4738849000a107c32a8025078e01bca6f862700c632b40998df119c9018e3728171062e32bc031824f1acd01be0378b3d115e47a4592406f82e201bc24c8b16800b1634ae185ff0c26229c424889d11ce5194227802d031e00340c98387033242d400682f702e2001463741998846184c44e88e70f9e04cc6f888f5091e1d5c0b88d24832700345a18b1d281a22bc5a5816d82e2123a036d5c30b1a00b40c9816d00da184c2fc85fd17e600b4a8181990c8e2eb20ccd4530efa3022036c89d00da1f3c51d416d805a1634006861715ea227401788e715ee06d40b682f8832700345cd8bb915f24f748b0848f178605c60da816d8816066a098c89d114e239c4248655115e04247168b7e82132d5459e82f5171101b644e88a70f9e2124a6f8655145222bc5e58b9309262eba033c02d001a2f0202bc02d1611015602b938509b900de34680b3033100b601b83a1242a13cc01680370742019c02a87d9242a13cc5c1805f19fa11440e38dc5196604c46f64055a42a00dc1d084f300aa00b66ab8b5518f635840168d7280ab00dc1d0921509e6569403387d925a603a492d8183013617ec234860b00be3b5c0a7832f02121e044bf848510964e6c37083b903621cdc76e91af00aa1aac0368c1b08a20e2c41688650c1e16546194109a42a00dc27987d9001a0e8492d830f08d2073c223818b083604240adc6f51d7d04ce226859282630ad416f40678b4a14540b840378266496c0b392d30a8a04c4234860b274e06a4b01809b00ce017c0ad92151e86131c67d8de71b8200dc2c686e30b6e12340e14037806e05b41dd83b5195905b66ad838f18e900de01b8c7e82b71f6402f813324b6059c234860b274e48549698f43098e15140d481312c06056c1028ded1baa194c37185b7032635aa0adc7d900be17ec2c780690266131c6ee8133098e48543ec84690c164e9c92d816703524b4c2a281312c0605b42c785fb00be17740a780db03a2056a0b6c5fb00be177492d814f25a6036c0b681d119e908162ee8ccf19ce336c67f8cf118b60eec143895b09c21b04329852d27d1056e2ee860f00d2229c64e8d891ab221240ad416d8b1e17ec0348cec80cf019c9dc80f10b8a173c0b6816703520a5425c802a83bf003463641338266081410f846b0bc64b4c0748f430fb2077a10fc7d900be081421481c702663d0c90a821f1ac632a467c8d95065e11441dd831f08260b3c3be8de0843f08142f1813325a603a43ec8f4303be1f6402f9215043e17ec1288c95064a31d2128d3dd1b81087e62c8ccd05fe3392102cb7f02671f6402f8f430266537ca8187cf113a23e4102835d1bae248c6e242058fb2017ca6f87cf108248547a1889d11f20bf496980db04a2360a099c5dd1e8604cc10f835d040a2ca45c2820316d5087e7a187d900be485419c8b3916522d445ae8427063e0eeca91821f08250ce62ee8f4304090bfe22583bb18a90bf632a8ccf115e31da16bc3bb16a90b2e0068b4883bf017c6e081c724b6059c90a81df06ba379c16586e319f6359415a845105bd0b2e6e7838f1959077e02f8429038e496c0a792d301b6182c0e7800d18fe33646a28d8b018a0ad4197845105be366c3be8589031647c442584e90dae1cdca12885b0bb221ac436875d0f9e545441481df1e020d541c5425180be32046c6939d284e1f346d091790aee216a10fc77d17090816099925b029e4b4c06d8b6f16f207462c784e10c1e226c8bc887f0a0a4b4442b41af8b1e42b20c9c31f2a45056e1dd8880826717ec26540e1911e2dba06cc36f0442169a05cc2cd2bbe463406c40a789d2482a01bc38f1b1500be44e88a70f9e212445795b0801b029c07080b9001a0d14017805f006e30240e88b08806f0d1401b800d817204ccad2800c8267029c070c8e3007100361a2802f0076003409980b9006211540e480390ab2063c07081930e9a10bc0ad85b68327369c0ff8ddc82b70c7c45780a3107e081417f8b7881c30d14017803b001a) (ReplayFast.packedGroup 6 0x2fec6008b09181204840d74005800210e400695c3000a17fc02694150efe0f641f1941f0c263fe444d82132252092c622405796aa2c5c0558b3c809b17fc69c8613113644a4a0a8e9d07b23422002c02d17dd00060008c85000200140268057026a483406886a10b6d015e02680012acd0136002804d026a483406886a1005a0004002804d2816361caba8066809b0014000802d2b92013402c80570bfe018a02bcbe300ae2f52033c01f00c7184c44e88e7281a369a02cc04d00020014a249167021e02dc6cc80891af5015ea0688ed10c623bc43286c101ba223c0e585ff016e51645ed404d8002361a017c5df0a1a14dc43d88631269007e2fd85ff17b9001e2138213005d00060038001000a007c64d81df009a01642ef85ff0aca184c44e88e7197238b4656404d8bbe17fc73b81df001a494432a897b18f632cc65c83b9078e018c60a8cad01420bb200fc005000e113c2ff8001001a0134a05944922ce0a4c04a8c9b0bbe007c20f8565004a0ee41e383bb182a0c6c63d401f8002077a003c067000301bc00f800d00ae00042ff80070406177c21085ff01ea04040868e7712f50436050842107720eec0e08d730b1a519492580db063e12646824101829e05dc46d83bb1ae503d662585df08420c8cb0040078bfe080c69f400180ae0014037801f0ab200b40c7800d01ea3024a0688ef11e2219442489231452195408681010e5e2e440508bf30cae1a7c7e48f1700021f0c003410d82ee2f22080c1350b4a14540f2920d037a06ec20480cb012a13aa07acbc3281a23bc43281f081bb177c24e91df0b7e13c2044c5df093a166c044889d0c1e16fc2de84b28113217c43b85c080df007c0028059001a00b400f805717de113c6e18d231b8201bc6e68907053e0c7c6ab857919d501be38b8dcc80b304d4720920d009e1a8202bc00d000a17d400f81cd2816459c06586070b121df4274940f1c0247ec25d401f800a00b400f813500de016402b920d016e02242ff80dd1bd9022660195ad281a23b4431940717e9015e02c806f003e001400680890842113c2fd813501ba34fc0cc8d7300ae03be0f284071ae61b9427a40dd889e503409888ef0b1a21942244089805a01bc02c8005003e04d490680b701ba3022037cdc500b2007c2108005005a00342fd806f11aa2fbc69181991aae015e02b81350842483405b81730352025417681bb07720f6c2c680250fee2584109829a80df00340168005003e01645f7844f08ce17ec09a842103ca4834204840b01a21b9427a81b50f62036c07a8519021a07cc0a787dd11b61e5c1dc82290386353c2da85e10b1a15ac25a8dbc80b30014a05801f803e01646e1806f052e17fc210924b02020c8c0508c4480df01646e1801f031e01bc2ff80890b1e080c6f340898bfe10849258613064622744738101281a0284625406f9b8601bc6e0405980b21df414b811480b302242ef801f000a0034026852b01de05143be85ff0842063ca2491670526016404a8101207e3fe478d858f04260c420a2c4210b46123c18f924a81df0014222800d01dd022600f8dc5000a14ac22785ff084205140d3808908ea478441f85dd2b8e44a48f48db681130034002804d063e123c3be8088834f051433d946501b605c20a2c58f1b8101be22785ff0842163c037946524963b0401280db06460c7c0a7815f077230e4676884d1ab102267008711031e51248b3903f1ff2043c1498217042a084c02c80951e3602243d1917511ba129200fc02d1802003401680052b8219bc2fd8613113a229c4738849003e3024016800d0bea11145e08655115e069a098d40d0d822394731912907721a0208ac5a720a104062278ec1004a053c1dc85a703810376a0686c111da218ca038bf6803f503400f8663177101be08a8063921e23e2017c3bd06b5001601780dd005a00bc031806f0202224400280db04ae019464285b70bc61e543098453113a56646a04101805e00b444880630bc6003403687cf0945018e5b0802f805e178c00280db2ada00bc033802d020203145f7405782d20ca2017c00500ae17fc06d844f03e644a444d813116dd0016017800500c606fc6428d91028a226c44e91290f9e47a46f88cd683ff1f9c24741bf800a05c406ec0dd112a05164918d8681bb05146bf406f973e2f5c6f887cf113a248c5ec4063800a2d82017c02d17c20016002806f005e018c0df81ff27ba178c06e41ff891e07fc102892318ad081645387871092318432a8065189d07fe6f887cf113a248c67a41bf99d6178c0df87e7192506fe675831f0c81018e017806f000a018c2ef85ff037e1f9c5bc41bf8bbe003458d86150406229c59f884900ca1a42031cb23166a22bc41f912923d22d9a017c06f005a00bc031802d0c8e2e640848bac80c701bc0168647175500be57a8aff15ee00bc03141638bbe1f9a037c005001a05c413d81712b4a148c016818f00de064c2ff8163037e185444e87870f9e37c465c41bf831e148c0b895a500de00b40c981630bfe18543c38dcc82c717fc0068d230c2a113c2ff800d1136227489487cf0c3207cc6f8816318dd064e5f789330fa6248a037c1712b4a00b458485ff037e18540378b2a82030404584819321fd07c65dc8923177506fe0068b1d1686080c5a5419b8bc617fc309889b0f0e44a468291e91bb9))))) (q (q (q (ReplayFast.packedGroup 6 0x184000800d056e178c0da80db011e1cec06cc453089e352a047c001056e06d406d803308ca447c2f185790c2a226c894917903e6113c6c88d9f043a361a030c001109e0034019800108ca2f842f1911f17ee185444e87cf21fe02dc4538849113645e415b83f9036a1a145e080db1812540c32a8bd1035212d43d48bee8063110c368877d10760182006c001109e00cc2f18001001a0d1401d8031000a17ec2ca8fad113622748948047011e1f9c74e8ddd0c3a068c1ea8d4a811f2f8406c8c08808f024c047400d8066178c0068cdf11720004969925b242a06bc45280e903060f9c615809b04e9003601985e3008e00340b6848e813b0c1c12a400d808e027422780330bc6065c2cd819b02fa06f43f3800d1ac106f6227803319a600361dd800c82fb4cf40be419b832e165401985e30b0233f20cbc19b006502760f580330bc6000422186d10b121df404e883b032e166c0beccfb0fce373a023c00102fa011c0d3c0051781011e00080330bc6069c2c685950b3606a40238f4318122f445fd829f1eda195438888410f9e579c08795ce808f163400080330bc60a5c6f68c011ad60a7c7b692d324b61c440748047030506a690a8c01267a2fea0d3c033034e06a422681bd1e862f441dd911f0d0506f6019802517a230041dd85fb0d05009601984230bc600040d7852f004a0f1c1dd8c26835300cc6698bb508960eec7a1852f0d05069e0199215119e3024a818bfb267a30042fd8fad090e23020bec00108861b442c482e30efa20ec0cb83a70139036622683ce811f1b442c4877d20460b6c06c808f10c21b8442e409d800200cc2f184430da21df400e90230b8a17c40fc80b7013a17fc309889d0f9e43fc30f81ff1a1902762f181d50c2e22743e790ff0f4d013607e82ef0142026c11e40338002069c73680d51c46176c04e813701fa036c39d845519c602742ff81a90002069c73680d501fa036c22081e1021e388c2ed918f278e2684026884f0d66559c307889b113a45e443b88e70cee344c34e8d931b36166c24e817d0f52216c29a83350ca219f435687030d862934019409d835200040d380b5013a213c5ea409d835200040d3918f278e268405a8c09109e22445db809d17f506a600081a7231e035473680fd01b6388c2ed93c7134202d4ab68be51812447c5fd809d1781069e5b78001109e177c0d381af16122d840d48b78835f02841e292d324b6182c234921501da03a40b381831dae01cc112961b0559069e2ef8001109e2d845bc81a7161206a6ab6816301b613ec59e41a7962e213c5b08005078a4b4c90a834505ae2cf4a1a8b55033f0f9c43c419387aa07120bed1df093a1aba06ec5e10e9a113c2ff81c9083e55b4b00861505f62274453879f11ce2124996834b12f5029623380dd24e6067c1ee86bb0da60294001914482f7002c32f41738aae2d820a3c0b5028d0566302919c828b002c13b413187c21012095c18f0ad1047e095817a822b55548fc40618efa0182086c62d091504060c7815881eb09342cf40e19342047a06ec0d30d2d02ee2778af0815700a414040898bfe1442037c6330419019e0c7817c80c71fe45784057891e330a026c2c5009901561a2850080770d1401d4031868a00c2016c18f017500a60c78028801b108c796400588ca017a000c06f009a00040028e1100ae00b40318781273613f40068c8b0fce314a006c0010f024bbc22e939b09fa4d6c8069021009a00b40028e1100de018c2ff8057001a015430a8ff9113609b48948c1123d2302a031c19315e9015e2f185df164501360318001009a015c1f180a10111015e026806700ae45846d4405780ce00040068d19186636d4109805680cf018c02685e30bfe0014006805500ce128c21687cf11ce5784a65875680cf000400680670002233462582130f023fe2033cc1f1a7e1e0ca619021063a123a026c0010c56013202bc4390f065472026c001000a3844006804d015611743c084fd25de4d6c033805700f6163406e406796322cfc109806681bb000403185ff000a384407040ab8002001470882ca809b00040028e11001a10e43c194c3283e01345a440898bc617fc30a889d0f9e1b1caf0810f016e06e40f780fc80ab49349c48df9046e08e497c807b00aa003c31489a480c70004016800d0f024e6c27e8bc1172e20bc0338bb4800b00146568001000a01bc1a8800d18da32e4a818b2a800f001c7bf82d51eed001e84b87ad21c100160008351000a1eac00380631bce4584378400780c60014006859b000e3462031c001000a003421c94c30f064e6ca0f80631a66022462040638b3601666718c3306fa3462003c78916c90016000800500b2178410d878106a216849cd8063000e540c8108c41063a33ea031c00106a200b4006806317810166037800d000200b469f835100b1019e18e843480b301646044063801a2d240338062800f109c39a8b55162e001c8b287548113084c7fc404d962e0df459e400580020d440378005009a019c2ff888f17110136000806f005a00341a8804c80df233400040678bfe177c062826e800b00041a88001005a00340028b81009a17fc031842700b2019c3099503113622746ef91290f9e239c8a18e9d0eae359447a83d9201d019e2ff806916fd018e0068d2280b317fc5c08b891bce519ca6f404d9782) (ReplayFast.packedGroup 6 0x212c8f8805f25a6496c39b86d701b6053c0218b73164a2cdc42b82dd2485010e92d814f25a6036c8f886d710961cdc021888d163e2d3c59882b509c20292021c82b105a1e64443945e806735fc5ec8c7d1b163434425925b273a1cdc0a78342804b005c2fd87792b4a08b4019877b004a4ab437286b51216113c0218cb927f2036c0f987df0f321ea425a80608087005c0b985fb1be21f3c44e80430c21009600b81730066108c3bd822d0ef2107401286b50ce617ec03180438b2a0182012c60b08d2212c90a8025035e07f439b8d731896036c1bd4033845a005c0b995a50bf61de4019804308ce17443729453067a242c2e685c509c2016c64283f9056e4fe422b93df01b6031c2a8858d0c220184af5889a80b7397c3608da68087005c0b981c7045a107402186b5121617ec03180e323d21f7c3f18da70f3223fc2ad87a8808708b42fd85590ef2182c234884b23e207ec0fe87370dae242c0a780db10b621b403085b7071900ce116801702e656942fd85590ef217dcac080370d6a00cc20e86e51216184444d889d22f21f3c6f88c8507f24fe468980db29be016c3d440338ab256042fd8032806f073c3058469109647c490a81fd296e3b7401b403380c6242a012c02500bd00be2ae8502804b0d142d9401786a21de400b85f5202e0094a9e802f00ca0dbca05806714f22b345588a9515460b0c55f402f802e1de401285fb005e041c02a806701561b9c01980af00862ab455580bf155102be05d8a990c122a7a021c10700ce38043888043292e02ba021c5fb156e2ae405f8aba8067019c2ac80bb148600cc55a402f802e1de4a0785f50d7638043328711088a00940e685fb2896459ca2480b705ca043c05587310086118c01780dd015e168c6968d2300c6123a06ec5fb1aae334c6b08d65017f163c031402f9b0e1564ac0802f1b3102be86794d31d3902ae00b9449021e00943bc940f22ce02dca9e85f5202e1aec700871117de02ac5d48bb50b3a2fda055c5592b8200bc5ed40a5a3e24b4c36b83f480c335ec3bd8db48067114c312401786a208b401980170e3100ce1a8822d00661dec0308db480d31cdc2b040638bbe42e2030c6730b2a1dec2ef8025083a138425a806107661ad2030d25b07424b4c0a78de701b61312019c35100c21ad41168025083a242c0718da70ab216dc2ef8d7b096a1ea4435885f10ee00cc6cc918f28b2321405b86c1280d01863bc925b109647c41d092d3029e1cdc36b890b01b617ec03088850f32216c28384b51ae90186aae85fb0ade215c02dc4b51aed00ce286849d082e4f9a012c025005b05c407b9166804b1de4b0a802d004a19cc3bc94530b8a44fc2e88737004a1dec3ec96150ab24ed435a8db51a7e165425a9437208203bc2d340258ef25854012802d80ce1c62012c77928a6171489f85d10dca115c2e684670ab2009409a945909ea15540688edd0959009622b96150ab2560435985590b4e413200cd40b289619942fa81cd0e6247ec2748019004215b2006c03915610006000802d15b2003442783510002009401680a515e645843068b78804b2334006c0010dd200040168ad9004a1b94019800d0bfe00b40008af300b6080c54a405b800200b40198063004a119c006844f0eb6461a019c061004a000401c800d005a00cc02d8421150d018600680010072009420f805b889e17fc00082f50e0205c406d9560804b00040168ad9001a000401c802d004a016c2474025801a0004012802d15e603740b7402580020034005802d004a2a840a2816315b90096019800100720034005802d00c200942478a8701fe2a9a012c0010016003403085ff005a107c0128199156d01863be80650c95009600685ff083e0664019802d000200940838a9902c62ae202dc163155500ce000800b02210096551857f14cd0036000802d14f21f6400682a5001a000401680250072002c4278781073e496c8f8884b27f6016c37091af249e3b7411f400d800202bc3ec8001005a0094006800100160184034400d82da000401c802d001a2ac4078802d00020f1437280c12992149c13f8033029e09040b08a8914b62adc8b08ac0801b0004016800d004900ce5618a8b14ba4584567400d801a00b4000803315862a2c52e8109158900ce019841f0b061134005802d092202ac1d88a54806700b454d8a57150a042454e400d80020b8c96980db02de002c01684910fe202ac30a8033113622748bc87cf11ce076c089800d120a05ec5628acf226e1c5405f8ac2801b11340068af280d3131c0008055001600b4076806915262a845648aef028a0fcc1da40698002002c076802d0922131c05d958715b2496c0a792d301b600040348ae303a22ba2076d2d301da496c24a80d50882051c08281a480d301a44478a9082db0004057c02d14f102960168a94811f071c28740618be6496c04192d30c1611a476680ed0a4214e4057819c806700b4533402580aa017c536400d88522274a7e88a6800b060c0724001806600340128db5086200040028465223e2f9415b884f07f206d46bd8d1901b6113cab0950d03e500960008005014a00c2002c005001a338c0068dab02c636a2002c001109e00340008ce31af62f94226800525a6496c7a19215035e22941a2802501d2060c6a783e718663fac2c6809b2a5d0036000884f0066)) (q (ReplayFast.packedGroup 6 0x1b5c10d8df5068a213c02192ef0cb6007c5cb8c3d186e242460d401f8de63fc200ec0b30bb1006600b84fd0032005c002810115d900660028017109e0d1467e8019008631141be8cb28033005c466884f0ef24bbc1a8845d000a182c4258df7006e496c969830901d24b1c76e870512ee17dc8de81830472154c0278f631965005e0028779003a1dec00b8019003e1f1c110800b00be123c5e08d231a5a095c88f80631a66166c68c401f80ce34e46e28aed00761f64035836f2896447c6598b83052e029200cc779006600646f64017803a00143bc80470b1200b43e38607259e002c00b8f4304ae447c018801f167a33ec3f78ce2803f007c6e78d6116f250041dd94df0e221f3c8118841072e329200fc41f23d21f6c3e7805529be37046b2832f0776007a02ac41f05ae2dbc5aa832f003d00c688f8b0917f61fbc5f2402d80ce0d146e28aed00aa30042278dd50a5e00b45c1805919fa00c40b88cb301b6445c6f840598936018c65990170be20a5a016cdd5005a503c8b385490d760a9a02ad2ad05c6212c90a8cfd19661cdc6b5925b063e1922023c01d083e1dec00287791bda4b3c6b9832f077600743bd8779000a37b49678d730f8e1074303822d00163d0c35a8673003f11348f484e11212038c3ee91290ace20a441f873708de0c0c1c4401d800a1de4023801d003e0884689401f9a1e00ec3ec806b06de00b400f8c811b0656040528b5c808f00143bc80471b3e181c3e383a91e86095c2c48345002e2f845b084290266572403681dd088615ea023c779000a367c3e3841d075208b47a186b5008e1fc40b9890b2aea181c48487e923d21b5c3a2873f0fb654cc3e78893080e10440ee8103224d011e0028d9f07523d0c35a822d0ef21f1c20e890b0bfe242403186d72a66101c0f29566803b1de40198d9f00331f1c01d40179c020064a07400d88560c7410982b50e9a114419783bd0ffa1d4c40d4005803a0014a618005003a1de49e580170052001400e81e9002e007400285590ef2142c95685d10e6e1a1c3a587050072061c5338a79152a00342fd8abf08520cbc229815f27ca2bccaf882c906aa3f6201cd39b09f9001600e884f0ef2007401c80170052001201cc95900a9001600288cd0039001600e8779000a4bbc570801714ce2a541cf8a79154647a43ed87cf1be22b62002c005008e29e401c87db1562072455f8aa3065e114c5798a950e9a5452023c01d002e1de4425925b00be1cdc242814f07722bcc3a68a67152a2a8c0478abe800b005cad28779003a4e6c242845d26b60014021804700b6016460d83b31879016e02c8531036206dc41c815f19a60ecc6b040598b2a01646474047803a1de49cd800500862e5c5d48bc106fa2ed2021c23700221032002c779003a4e6c22e935b090a005c2ac860b109647c46fb803725a6496ca9a92c71dba1a348e389770bee03a400281ab00f6154c02786ab008616547f88c32808756ec003c007182900e674e8ab923d22a62017cfd11f9e09e47ea4025a3524e0403e81f6803b005c3bc8025003a00bc021805b005207ac01c8559008e019438083e9030e468c55f404780722ac42d5958702922b9c0908fa8806715c4689401d804a005c3bc801d255a00a453c401d8066005c012802f00aa011c03285f10e02007401486db152a2a8c3e782c6808f1de400b8025005e05242ac95870b56011c2fd802914f22b645738ab105c604845708a951cc20e92023cb090256299a019c025002e00a4566402f802e00940148718804b005c2fd8779004a16240198047089e016c2f1806900ca17c41b7801d005e05c42e886e500c2036c39b86bb03e61f6c3e790ff011a50dc6968d231cbe31b2046cc7b018a355a017c5f1003a0dbc03285fb01260234057802f015502be669846d18bd00be27091e901c6126c3ef8c7b18da1e640179436811b01942f1808d19ea02ae2f8801d06de01946b08ca5058634b2049cceb1aae326c1618d22811b113c2fd80630c7d01a63bc8017004a00cc023805b089e17ec034817101b607cc894889b02f2178c2fd861080d305e43bc801700b601a4049808d1b8233ac6dd87f51a4502362f185fb011a373c3178d2c811b178c031861119f6082c24740698ef2005c02d85e3089e189406e405b80b601942f8836f16aa00745a48b2b286e023439b831f0ba22cf202dc44f0ab212f45bf8b7900d22cf417a805b0ba101a62fd806316dd016e39b856116a9011e0198025002e1de4021c5591b0e011cac08d990086337c17a85d11a960364034404780ca17c46a5801d0245010e2fd85592b02018c6c840338ef2005c01280330086016c5f780470b2a2f92023c5e30bf6011ca2985c5003a1f4c3084047919e2ed40238bfb00ca17c41b78bd1003a2f042d68ba8808f2ed42fd850d014a2ea48118711008e3f040d340a58bc6152a02dc779002e009401980430ab24ab442591f1242a0b8c02f92d324b61cdc36b84f301b6053c052805b0b1e1b8c6b28cfb018a0c7c16c40a599d6355c0ec8c9a80b7178c02d8dcf1ac213e465240438ab22c24956921505c62cf459584f3089a0c7c25e804280671de40128559006617c401b8be080671de400b802516c21564ac08be10bc6047c42591f105c64b4c92d80330e6e1b5c06d814f00b501861db863880b717ec08e40438bf6) (q (ReplayFast.packedGroup 6 0x16400a936900ce4e1449240e7882a4fb415f82bd0816117c09394bd29320574aab872101ce0a4a023c6f50dfa011c18b80f90521070607c81b90382031c2d342938d2a1a1c8b186d50dfd0a4651f8058851709c402c4233865a147411942318d9e08c439493ac83131c841b0417781e20374109816e817705dc3a1833f24de02ea056c117087a037c92d846900f21f649fd8ecd2316062405686b707010a26212842f02c501e692d807925a50a1e143818308460442143c41f0852044a12ec25d098108ce04a8232850346948d3427f86ca498a083c11d0256041c8b0810484f705f40ce811122c2066a0aec33708be4ba41b994992aae05743908ef6832f1a9c42c411b8236065a128c251092909e61e993f684ef1f6401b42759c3e00f42c54143887608bc0a1426f840603bc22a81a884d31064158403d807a508212bc5ef2a51095607c92d284a30144107400580f60012106c20d0ba63cd2106c63d09b6135486942059e6e081486c84df21b5081626a84d721bd007eb11801e832b56443c640ed82d604a4a1d40cd80aa084c01c40c1822a05e202bc0dd0356038c02b40ab81fe03b41df80dc813302ac111809927ee0334721845a814712d4031405b9022016a04bc08d02f101c604b92cf08c60cdc37289b5282e38ac524840b00e1025e0608254811b063c102820d077200c41e4803900f600143a6808d0876088c04b825125d2024c3bc810f03de2db411481c7259e036c27087cd00fa0ffc89495db006604bc01d408d831e081401883c90072083419b83b908c6023437280c1136a15e4a0b8a4908161064038408d8772063c106820500620f2401c80550146065401d808d0ef2095642591f104aa0daa046c07b01190956305833726aa1aa41158269055506560188037031e08341dc8205079200e4051809301b6126c0f740a3806201ec00284250e9a0cdc0c781cd260610f409e803b0392113c23192dd056601c401b831f01461de411292cf01b61f6c03e80e311ce524c39b925d006646dc0f787111c4901c619b86e5049e26d447b8579032a0c5c03894988147028c06d425180f6001419b8e350876088c04b871125d2587c04941db8bda458406281a303b6112caee424d800a024c52f8032811b07bc0188093011a0152125c03100be00dc1d6805884534f0c11440c981921f0c4b2424180b200dc190913b00bd08e6ab89262846f03bc12181dc846706b4275422d898637ecb0442299fe607c2112c03723d2036a110d2a3098500060008b7c81170004045421f80020e4210ec0010a3d086e0008290842f00045754215800253ca106c00123b5082e0008a7e840b0004991420380023bba0ffc001245907f60008a7683f7000462e41f980022eca0fbc0011a0507c60008dca83df00046e441df800235520eec0011a91076e0008d7083b3000457241d38002365a0e8c0011bc9072e0008cb0838b00046e941bf800236720dec0011bd506ee0008b06836300045e741ab80022efa0d4c00117bd069e0008aca834b00044f541a3800236920cfc0011b0906760008c6a83370004690419980022aba0cbc0011a61062e0008d3683070004688417d800234f20bdc00114c905e60008af082e7000463c4171800232da0b7c001194505b60008c9882c700046414161800232aa0a2c001188504d60008c1c82570004609412380022e5208fc001185104760008c48822700045af411180022d1a084c001187d041e0008b14820b000461a41018002376a07fc0011abd03c60008c3a81df000466e40ed80022b7a06ec0011a55036e0008dd881b3000460340bf81f606ea03bc077051102ee397851a81671b3ca8540af8e8a4c1a055c2230876453c24f92e8814b101c97e409988760f84a7f83631f121a9c19d8102812700045c3408f93320b4c16a8f7280ff0054018401981c60fea00ac00100320b1400a8b87088e000400a8def058a01fc60287d9242a062c68094f30ef20ed46e4407f800237a400a8def1a763724000844f038e1b046f8848300fe1f341598d01036a44a444c408da2c24f746824019803201f60008de88033000401c807b170e32d40008019180a119490a81af1a0253cc6b788a5033e311a00cc0011bde113c03e8d010dca4fe414180db04823ad43ed91290f9e20fca6f86232786189c6f180b7021e1de4a2985d108ae17342e287370aaa00648d98d6f029a0bba03ec0011bb237246d9860323d2138425a80e3233d01ee000801480db1da4160820880d720543a486e100d313042c340678002320ca938d1080cb00041194063800236ca030cea900b9017e0008d6e80b7074c14540598002311a02ac0011969011e3728467049e0f6ca2783af062a1d1c15e8099227100ee0008c048073000469d403780023402019c0011bc500c60008da2805b00046c740059bde00060028000805317ccaa0401f87d6121200cc32f08a60d6200bc41f078e3ffa005d24d2712078a002c779002e001400c939b0015006600b83510ef200149cd8029003d00163bc8005002e00dc00c8c1f002e1de42428017003200143bc8033006e00b40184037a84600ea019c01708ba00643bc92ef12b200e4427805f26b6010c7f880310de650b2018c0051a71006600c943f002d007e0028aec80330d143bc8019003e00b696783ea803f1de400b8019285a) (ReplayFast.packedGroup 6 0x191429d818a80e31f64049877900de514c2e886e50b9e1d04018803b089e01c402c8091029a4fe40308eb301ee1972038c637049e518415f9139032e1bfc33489d080170224049807b07f215e43ec92ab012e04cc3bc80310136002c02c83d300e104ce044807b0af20fe40bc87d9012600c404b92ab0076191403e412f81b219140de4089812e00140bc812f0126022409988cf0bde050401c853b0f9a44a401d95ef0a9105060978093011204cc4678751050e4b3c3bc8257006e06ec72280dc8267069c0d48183026614ea097c1790112496ca3a814f0072024c2f7814702810226044803100aa024c097803701260e140f7412f80f605c40fb831f089a325c0f84113863e0152044c031006e001422680930112044c01d842309da4152089c74d00f6024c0e38779259e05e401d80db00fa04bc300824d00660cac0f740898126108c0f581130ef24b3c0bc807d0112026c0ab8321040a016408782788227024c22684231c8a036a035c5eb022600b4270806a830b17b46f8939700d5020604085e90309056e0ad884a80c3040c030416987ae093c0b441ed8f02250a055c74d01fe0374055832f085607b211cc1ef008e036a119d1b9080e461a116c5cd0a2e1d2c95241c38e5e070a109c033023607ba0ffc4e103fb1b042f581fd100601aa0fec42d286506de36081ee83670fc406d41ad8d8201520c9c463066e4b9a0afc431048905265ff8fc881e744a411240cd80b200c401b805f068e00eca75807c818b07fc018409b807601f42998178812307bcadf805480d7031436084f6803b496c8f8884b25a6042c00e406980d2410c824821d207101a6034823f04b240d2034d041045a40da017c059005e06b40db806b005e0f541ec80310072005473692f903260152017c1b700b201ec048884f07be4be4013802f0e5e086c066807d0066094484d402f804e02441ef884f013601640d681b7036601a42a980f324d24a1c01740f3836606dc2a9809b26ae18a4256402fa5f20804017823f00aa475c07d8148805f4be407d80f31c0e03340178f79213e41fc2af82d5039503ce86d90bd04da4242034c0590122213c1ef92f900f60d949ab827f1fe1009e04883df109e4be403d809500b206b40db81b306ae03ec0af802701e60d9403491a7281101a61b2839900d1009e397821b004e3dec72b415fa5f201ec13f8233043607f4109815e84674a1c2a94213a5f201ec397821b0426087437c91ad02920152109d09b218609b4871415fa11e435c13690ba81e714542a885c50d4902461f3815f00f6025404d8059035a06cc21d8233012203cc932956504723fc2048c1b7035a016404a815f046610ec018824706be084c9329311268e49a4048805f006e0c8412190ab21520874853423387f20982109c09b012a057c21d8213048200c2109d0d500e60bc41ee905a8327084c1918fe882bf016414883e7006208cc0d6828b0fb2017c02a803b06460a4c03e815f04ba064c06d4293836e0ee42a38093192e07ba119c1ad012a026c0db80eb07ba465c119926500aa01f4019832304a24052148c03100b2021401b805f040e3b22145d25b0405018e26d806284b3136403142518b22018a124c4d500c508fe2698062846b1344031422d899e018a10ec4cd00c508360e3838281330f6c04c4205889e57c20cad35d032900562358014802f0c8400b410d8c760432085c57d021507f63309202815f181c05741ed88a207b20eec063041a46ac10241bb835603640fe8257037506060d48183005a07740d381130c0a0602103c21d03f60c8409541e38bae3aa20ecc50d0055070e10d902e8383068c0d481330c45034e77583e880a30f7418b404b80a2034c02540f380e60baa010c021003603ca069c0d3237200420ccd2690459064e1fb806282f747a401b416988be10020b2c12b020a3c7c08e415d8bb617bc2f68f9303e1052627281491eea0b4c7c2414985a20b54849400181ea16c43978149043600047db4087810e018a0a3c08b02f104de26e8062824b0924031411b893a018a088c8a504aa0aba073c0d5028e1ac412882ee817f384c1e683cb03050006000817b033204840ec40018002046c08840678c02204a02dd005062d011e270815880571d3427088351c49002e1918054801301ec0f4845f008e096c127825900ce02fc37d86f50dfa0cf402d807f039a002c18c840d082a102c0f2872f001200ac255812502ca19c477b400b83d2019c02d807f08be02fc37a833d0dfa1bec03d804704b2093c12d80f7061a039ca2c91d30e5e17342e285cf1346078c00586b90f16139a02dc45f017e1bd419e86fb00ce011c12c824f04b6049c19b83d500b604dc0ae830d01ce070c18991d30b4e0f742e78235220e1a8a0aec6f5026e0cf418c840b2b6603f209bc0f9234252e205fc6e5017e0f5422f833d008e09640938137066e117c18c840b057e526432640bf83d201fc023825908be0cf409b83190816079400485a7005604940b480bf03c104de3b880e7873a0eac0e0406783d204dc0c9807e808f117c02386e522c5011e073804700cd039e0f480a1040e0f6ca47807f05521aa4176823f00a24af2033c45f29aa07a403d840b00ce0f5403f954303ca086c397828b01f606cc0f04067857a102c20a81e900f64fb44ab92cd065a00ac00480e700ca)))) (q (q (ReplayFast.packedGroup 6 0x563cac18efc8067001c01583df07aa00041468034800f00042d3802b00320014003948b0cfe019c03e805b00c6014c092828d0065018e033802b0002169c002948b00fa00c402d8063003219fc37995e900860774233809a80b7001c00080050056522c033807d0b4e19fc00c80f924d2028403480330de6016a03ec0e10079019e015867f291600042d380970182084c87440638002169c37c802b0cfe00143a88019064e130c034405d92ee1d2c3b840538142066409240438ea21bf4af487711dba45dc34386ab0142026405d875300c657fc0898f5a804700040038022806b00ac00c80050002001c01983e1004716ac011403385120332015c00100fa036c003803b003201540028751043600cc0e486010bce143401581ee804f00f41f3401d814200ba00cc01d000216ac00380190047061c10b80c11f890076000884f003a01fc003801907f200740028001109e01fc049803b086208943ed87cf0c464f0c05b810f08fe033200ec0050ea2000406a89a11cda03f43e0819504361cbc2d380ba80330064427803080330074235803d01aa00040118e231cda171407e89b90f821bcc00c4023800a000400381ef02f21d3401d80db00fa3a9c019401d800211ac01e801d012e1de44088005000e233c212803701b6391401d401d81aa39b407e86fd0f8200660ca85a70249000600280070002007400c8093004600d40218027007600dc0d980548087233c212802701aa246c02186bb0d9208240f785eb00a6545c3ac87790e224a8c086863080a7239489482250075010e06a891b084a10f4303930f05de0bc405284150576075c10487790eee11cc370884100ba239c28d871106da4cb42ed809e806b00740184023803a00c430394530ef2007400083f90af20064049800704060a240118027877212dc04b402388e6015442088e7281a07ba00cc01d0c0e001c0ea803d006600ec00c808d0062080c79c802314be03cc3e64019803a0004003803b02f200c40ea803d0406075401e843100be036c00c805507f200dc8f487db22521f3c41f862327860d1c05b810f08fe016200cc607003247a401b94530ef245840f74019838e1d3430391290fc200d43bc9453003200da011c77928a50076a5280018ea200741a880930002181c30d85a10f021174397821b000e213c9cd848529ae009c0218271021204d40908164803b022401c803300621d4401183e70092086c00e806711d623b4410886300a6043c0f0844100aa07bc2f3811b0d824f9c06d40678bce544c71681ef0d761de43608055088202cc0eb82f0803b179c02487510436035400e9513035a07ba00ec04901aa00c43a8821b11d62084029801d00a9014e867805e803b001c00e817900460f9c02480d10196035c9ae803104061d4405f80a104d60854397821b0e9a156410988eb104223947738f4721ae3f7c72e93a1019101260498039006200cc3c2805e804708540114025811e058a011c751038500763a8821b0e5e02340c780890049001e003802302f1001e96980e9000e212c92d810b23e21b7403d860b039e029c0c7925b000e212c03d801d0092025c1c985ab022a086c397953721e5012600b91f10dba1f6423494750432037c35483e9022100961f4902e800f4b4c07b825525a6496c01187d902b60de437d86fd01ea16c4915812503ba12a40ca93470cd612ac7908049000d008e03d860b08d2073c90a946b24b64b4c040816701d20cb40ad810b296e3b748bb80a70322086c2d384a90175007615287810c16073c03d85f70039005e00980b500a61f64012807b074206440118e7f1d0602b406c901900ce06dc0b6816f02c206740fd81cb0a1a005c30088491025019e0f8817d03a207dc0de850d002e2124033810081b301ec0a5821b203902b609a810501e2042408e812b028a18042f2871703b1014e029813d015902fe20f842b034502d63ec82070049014e0bc82a50fb2004c05f8025040e0fba022c5f324520cca012c2a50061004e220954d092a388c06a80b50b8a045c2e1834f01ce1184a3a828f00260114029873d0df216a401281248177036405d4063824e092403190fc824f3d4c10e8f4881b303647a3821d1ea1044e11a910c81b3092403190fa8177440c88582351eb102761f08014813302647a78f57043a3d1204cc0992202092487c409980c608d48844091887a393c3c5957c81131ce440a406583a6046c0cf403d8126002c018807b242a01c404c809d011200f403280db119e108c23a883f225205ea032c00b242a00c4038807b013a022401e806501b100f690a807b08c6024c3bc803700764b3c0378015066e0f5421d80db23d21f6c3e78229021e526401e80912385027604981ef006e00ec02a83850936040204cc03100e2026404dc113006d02660388031011200dc190805880cb02240059215006201c4467807b0126026400a8065267a086c470409988c60cdc1ea8099007a470c3a38090807b0f54231809b0e8e097c189803c8137118c90c8091265d026621d8352812305343a0833708c605fc76c86dd03c500f621d83d5066e064c1328247007a18d415c90d5024e050c8fa40898016026400583db014201ec0188015102a181c05d86dd013901c62bc8009001702243ec807b0016025c038803b0af20a1c049803102f2399442087cf025e) (ReplayFast.packedGroup 6 0x4f6c1964021818a05e410b818707da013200dc4670dca0cf415f84e908164a8420c80010fb2002c03d801b0416008c0108e210be611e409f812d0d96011420683e500a20a8481692710806085c7c58fdb1fa613fc0bb402188164a843728020804703e41794021841605e402183ed0f6e3c343bc8087020d006e20580030dca119c000800b03ca0024133831701f2003c37f953306e21dc2007c00b00f61de437e8a3f020d002600d800f0011005e23386e5067a031c09481390013025400340038dca119c000800b00f60c9c4bb86fb2a661dd43b885cd0b8a004c89c86650cce155400180091db9004e23386e5067a00040da93df1dfa03dc29c8012800701ec00583270dca119c0008003081606d477e86cb002707a40384003a716119c37286fb0eea17142e6800b00f654cc00c87710df2000c18b80f9026d000e35d8003064e1b94233801307463bf2009c001057e16bcad04011818a024c03d877900aa076c0f7400b8052004400586fb0d9e1b2432692b2801700fc008884f0052002c1fc80268017002c37a8021002e00fc00882b70026213c014800127f20fe423393df007a03dc07580c71dfa0bbc1a681b90c520b3411e400b80223acc011800b00524caa011c011056e0bbc07b81b48043004415b80f90369005e008800b002e03e407d827d290a08ca00bc179001649c40148017026e46cc0108058802f00a44278017080e00fc00882b700161bcc34580711df9005e00882b7001649c40148867026e1be41fc94e48023002c014801701f601d400884411cda49fc0f04011801600a4427803d0021005e014800b109e004400b95e501fa035401e40178052002c42780130022005c01e4021810e3c1c78a82851e15005e93881cd01aa1104aa68e2303c203f42e385c500964ddc72580b126c2033c13a8022802349c40084013801649c4014802b0fb200469cc826104c63b1c0078629095a04da005c84f00160954008400b802200fc07c80330052002c017803d018a403c7fe8f91060200da005c03f002203e404280330052002c00980ef023e00b40d4823701c63e32009c013024606c40fc83211d91004e01b89370dae08e2008c84f006600dc02480d5006a004c0bc80870022005c793832103063af40ca80651e51005e01a801302f2012401480170042021c7854021864200b402d81a8802300a4024801701aa004c019834501fa110406a8011004201da02dc321033e13841818158809300cc01a80130092016c030824300bd018601a801302f2021c784405b80b6015c01e890307a21d7a02bc02b0336037402b81ab09c2115430281f30fbe1e64281800b0b42028c0c5405b8056024c0bc803d02ba38e43e6912901b647a401d4049806600da009c033006e213c018884f007e00f406d80350642004c427803300520124000813b046228fc37c86f30dfa1aac3438771014a00ec07b80e31f1d01261f3824a8027213c01a8033005200ac00980ff005a087c1908ffa802700ac42780350066004c11b8f43094206fc05190008027004c427803525a603a47a184b100fe046411786f92b2500d6014805880671b941414029909e00cc37986f503de00a40bc8097007e024c2f680010dca1b74370803d000a0124021860700b6525480782110446089c01a803704121fa4055405b8a2a181c01986e50de61bd437783e9261e16ec07d81d704d2034c11885410681012612a88a5054500feaa68000805300fc06a84410052000201fc0a100661bcc01f82af07b600140988049014200cc379803f04e604c436e807f0c0e169428a82090b0900fe01980010dca00fcaa6807f007a181c2d285150681014e10b818702923f32019c0012a9a00ca026c5af01163f72019c84f0066014c02693f907f2119c07c80f700c2016ca99807e80c300f40bc80430c0e513402dc6fb0dfa0bbc8d98136809b013401b405384ee0136427803d05ee01340d791f104aa229437e82a2809b0bdc000884f0066014c02d807f0c0e169423893c90e8a1cfc0b58175020601cc05280b3009a54cc03680e480b700f410a82f702f20fa4021900f205a181c18183051ffa3e4401085d5292251f2029c84f007a09bc0f780930bda000403d8223007e05e404b804300a61d1439f8103261e254c05b953303821de4aee4053a54652b437d89528087061c10b85af01163f1201fc0a107c204ec2b186f90f7500d60d8803f035500ce03d9271006600d402193f3060e0abc0cc90c10d4e00049518e1708ae1cfc2a68060808700d4019927100863b9411186f92bd2254ca9940438066010c03780890985010e0218035006649c41f4805309860884a99873f02061884862895280a7000434494050dfe0ab403f82e705d200a2021c033285a4ed44a14035806649a49ca92a2806749c437d8283006e00cc07b87c106f20294a564033a4e224da015c39f0002020c01e40238b5212bc0924019898649f4af482e0800f1b94233833d07ba1492000c02b0002169c0038019018200cc07d8023224600f41e9843d03c2079c02c83672476171410086fd0de626e2019c01902f2000406080070b4e00ac0198337224600f41e9809100b2021c1098f408067008c00cc0070002169c0158019000a0f541f083df003a00c401981dd040e1b9401a8467024a1be402140359c1612a43c586290cd6)) (q (ReplayFast.packedGroup 5 0xc1a8809300124984977939b006e01540e3800f0022066c0ef800d0209004615a84e103fa0c7402c400f81fe037400680f08013000c01b800902f2001c3bc800b001e004c0b6816f02e61384071804702aa1b5c264942d0021004e1a8809302f2003c22a8009000a2db4005815f0e9a0ad4a528013030a083427080dc8027071c0cd87d503bd003e004845d0006001c3bc803b109647c412a925b114a1284007801f08f61bcc0928e8910a5003e2d7800b000e1de403d80190012212c8f8825524b63b74379812527f612b2004c179000a0d445b680930006001c3bc802b120600dc02b80090075001e0028007001e002c144874d000600042918013005a067c0d280ef09c217ac360940d056a2394476912910c601ac27b8e21016e030c05e8183241a516409f8179041e06a40e4860508aa07d4419883702ae054c0a883308027000c01b81a103dd004605181ca801f0d440f7800b012601548b08004801338e43e6912923d2416404481c4800f002c02a400380021b94001800702d2518431b807101ee1222003c0030dca119c00087d90016003c15f80070dfa1a9c0cb95330ee208b4382801108ce1b943ba85c52a66102c950800103ca005c2aa91b32b0601fa003c4670dca0cf400782bf09d2102c9508419082a000c00087d9001601ec28586fb073601140048007002202740184007808a4a8423380af0c0e24b48d3801307d202842d280ed024a129c0034013831208ac1bb80410ce10026007840b0002000c03d800b0fb2119c372833d057e4a84285839b008a024c3bc8415000a002449685c9002605e40c0827b0406095a009c0a106990026007840b0002000c03d800b0fb2119c372833d0a160e6c022828d0022028406381b901720022008c04302f1003e00186e508ce002c03d8315001e1e0424290c7053a25dc37f400f8dca119c001944727be02a419e80010a720c5400287d9001601ec00786f90dfa0a7414c95330ee2431c38687050836014c98e8446801f000c23386e5062a094c005807b001e1bfca99805c801f119c37293df288e0a040da80f90013002c02a86fb026e46cc7b1400388ce1b9419e80010016000c00481b527be0c5400980f70d161a5412d85390dfe07b400840098dca000420592a1001201c42f9867508f1002637284670036002437e93748013002c3ec840b2542006c057846700420004372833d0006105431480c503ca005c00a801d051a002401193db000e1bfc007876b0d320c3407e804f026d003e3bb8695001d008e31482cd031a401c2568519024a153c2e28df2802b07940058023059a02e4923823b201e005401240238372) (q (ReplayFast.packedGroup 1 0x1b0401c800d00764b4c03c80f70a790036226831f056a072418587db23d1002600280070016015415a803103de036c18f81fe800f001400387790016) (ReplayFast.packedGroup 0 0xb000e01540028001000600dc0048093006238840f780db0bd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34880 : (runProg 6 (evenMask 217) (s34880,get4 s34880 0) p34880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h60 h72 h80 h88 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u72 Z2072 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s34880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R (R Z7414 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4579 u60 60) u100 100) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1477 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2393 45),Z5974,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3718,(R Z7509 u88 88),(R u65 Z129 65)⟩,⟨Z1000,(R (R Z4949 u60 60) u124 124),Z1000,Z1000⟩,⟨(R Z1655 u80 80),Z5458,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2589 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4068,Z7749,(R u1 Z420 1)⟩,⟨Z1154,(R Z5065 u103 103),Z1154,Z1154⟩,⟨(R Z1998 u40 40),(R (R (R Z5578 u60 60) u112 112) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2893,Z6707,Z2893,Z2893⟩⟩,⟨⟨Z557,Z4342,Z557,Z557⟩,⟨Z1368,Z5176,Z1368,Z1368⟩,⟨Z2236,(R Z5718 u102 102),Z2236,Z2236⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z6979 u88 88),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,(R (R (R Z7433 u16 16) u80 80) u88 88),(R u65 Z28 65)⟩,⟨Z908,(R Z4628 u103 103),Z908,Z908⟩,⟨(R u29 Z1502 29),Z5350,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),Z6050,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z184 72),Z3761,Z7554,(R u72 Z184 72)⟩,⟨Z1029,Z4973,Z1029,Z1029⟩,⟨Z1735,(R Z5482 u103 103),Z1735,Z1735⟩,⟨(R Z2652 u60 60),(R (R Z6342 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z478,(R Z4152 u100 100),Z478,Z478⟩,⟨Z1206,Z5091,Z1206,Z1206⟩,⟨Z2133,(R (R Z5620 u102 102) u112 112),Z2133,Z2133⟩,⟨Z2982,Z6799,Z2982,Z2982⟩⟩,⟨⟨Z581,(R Z4384 u100 100),Z581,Z581⟩,⟨Z1400,(R Z5213 u102 102),Z1400,Z1400⟩,⟨Z2260,Z5741,Z2260,Z2260⟩,⟨Z3351,(R (R Z7189 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R (R Z7454 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z936,(R (R Z4683 u60 60) u124 124),Z936,Z936⟩,⟨(R u93 Z1534 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2518 113),(R Z6122 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z265,Z3816,Z7613,Z265⟩,⟨(R u93 Z1088 93),Z5000,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1791,(R Z5513 u103 103),Z1791,Z1791⟩,⟨Z2754,Z6430,Z2754,Z2754⟩⟩,⟨⟨Z504,(R Z4223 u103 103),Z504,Z504⟩,⟨(R u93 Z1299 93),Z5116,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2175,(R Z5654 u102 102),Z2175,Z2175⟩,⟨(R u127 Z3038 127),Z6841,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4452 u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1418,(R (R Z5244 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u45 Z2306 45),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3424,(R (R Z7297 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3674,(R (R Z7484 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z983,(R Z4912 u102 102),Z983,Z983⟩,⟨(R u93 Z1591 93),Z5429,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),Z6207,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z317,Z3866,(R Z7668 u88 88),Z317⟩,⟨Z1127,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1127,Z1127⟩,⟨(R u45 Z1873 45),Z5540,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u127 (R u120 Z2818 120) 127),Z6546,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z535,Z4306,Z535,Z535⟩,⟨Z1337,(R (R Z5145 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2199,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2199,Z2199⟩,⟨(R Z3206 u125 125),(R (R Z6902 u16 16) u80 80),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4521 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1453,(R (R Z5265 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u45 Z2332 45),Z5841,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3465,Z7379,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3539,(R (R Z7419 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4602 u102 102) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1485 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z5990,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3724,Z7515,(R Z162 u8 8)⟩,⟨Z1004,Z4954,Z1004,Z1004⟩,⟨Z1659,(R (R Z5464 u100 100) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2604 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4088 u102 102),Z7777,(R u65 Z446 65)⟩,⟨Z1169,(R (R Z5070 u60 60) u124 124),Z1169,Z1169⟩,⟨Z2003,(R (R Z5595 u60 60) u124 124),Z2003,Z2003⟩,⟨(R u113 Z2928 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z562,(R Z4352 u112 112),Z562,Z562⟩,⟨Z1382,(R (R Z5190 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2240,(R Z5723 u102 102),Z2240,Z2240⟩,⟨Z3319,(R (R Z7038 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R (R Z7438 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z923,(R (R (R Z4640 u60 60) u103 103) u124 124),Z923,Z923⟩,⟨(R u29 Z1506 29),(R Z5368 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),Z6066,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R Z7569 u88 88),(R u1 Z201 1)⟩,⟨(R Z1036 u88 88),(R Z4982 u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5488,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 Z2667 120),(R Z6354 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z489,(R (R Z4178 u60 60) u124 124),Z489,Z489⟩,⟨(R (R Z1226 u8 8) u56 56),Z5096,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2146,(R Z5626 u103 103),Z2146,Z2146⟩,⟨Z2992,Z6808,Z2992,Z2992⟩⟩,⟨⟨Z593,(R Z4403 u112 112),Z593,Z593⟩,⟨Z1404,(R (R Z5219 u60 60) u124 124),Z1404,Z1404⟩,⟨(R (R Z2290 u100 100) u112 112),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3357,(R (R Z7195 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R (R Z7468 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z959,(R (R (R Z4700 u60 60) u112 112) u124 124),Z959,Z959⟩,⟨Z1553,(R Z5410 u112 112),Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z6146,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3823,Z7622,(R Z270 u8 8)⟩,⟨Z1098,Z5006,Z1098,Z1098⟩,⟨(R Z1815 u100 100),Z5521,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2764 120),(R Z6458 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z508,(R Z4234 u112 112),Z508,Z508⟩,⟨Z1310,(R (R Z5124 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2180,(R Z5658 u112 112),Z2180,Z2180⟩,⟨(R u127 Z3044 127),Z6847,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4462,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1425,(R Z5250 u103 103),Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3434,(R (R Z7304 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3680,(R (R Z7488 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z988,Z4919,Z988,Z988⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5435 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2555 113),(R (R Z6235 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3875,Z7690,(R u72 Z328 72)⟩,⟨Z1140,Z5040,Z1140,Z1140⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5554 u102 102) u112 112),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u127 Z2831 127),Z6567,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z541,Z4319,Z541,Z541⟩,⟨Z1348,(R Z5158 u102 102),Z1348,Z1348⟩,⟨Z2210,(R Z5693 u112 112),Z2210,Z2210⟩,⟨(R u127 Z3242 127),(R (R Z6939 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z722,Z4530,Z722,Z722⟩,⟨(R Z1462 u124 124),(R Z5278 u102 102),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2336 45),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3491,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z20 65)⟩,⟨Z883,(R (R (R Z4611 u60 60) u102 102) u124 124),Z883,Z883⟩,⟨(R u93 Z1490 93),(R Z5319 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6010,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R Z166 u8 8),Z3737,Z7533,(R Z166 u8 8)⟩,⟨Z1008,Z4959,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5471 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z6315 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z460,(R (R Z4109 u60 60) u124 124),Z7823,Z460⟩,⟨Z1193,(R Z5079 u102 102),Z1193,Z1193⟩,⟨(R u45 Z2095 45),(R Z5603 u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2946,(R (R Z6784 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z567,(R (R Z4360 u60 60) u124 124),Z567,Z567⟩,⟨Z1386,(R Z5200 u103 103),Z1386,Z1386⟩,⟨Z2244,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2244,Z2244⟩,⟨Z3325,(R (R Z7071 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3582,(R (R Z7442 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z927,(R Z4655 u112 112),Z927,Z927⟩,⟨(R u29 Z1510 29),(R (R Z5377 u100 100) u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),Z6086,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R Z7577 u88 88),(R u65 Z232 65)⟩,⟨(R Z1041 u88 88),(R (R Z4988 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1763 u102 102),(R Z5494 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2713 113),Z6378,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z496,Z4194,Z496,Z496⟩,⟨(R u29 Z1261 29),Z5103,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2156,(R Z5633 u112 112),Z2156,Z2156⟩,⟨(R Z2996 u124 124),(R Z6819 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z601,(R (R Z4412 u60 60) u124 124),Z601,Z601⟩,⟨Z1409,Z5229,Z1409,Z1409⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z5776 u60 60) u100 100) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3384,(R (R Z7199 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R (R Z7473 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z968,(R (R Z4723 u60 60) u124 124),Z968,Z968⟩,⟨(R u29 Z1564 29),Z5420,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),(R (R Z6173 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3842,(R Z7642 u88 88),(R u72 Z284 72)⟩,⟨Z1107,(R (R (R Z5018 u60 60) u100 100) u124 124),Z1107,Z1107⟩,⟨Z1822,(R Z5527 u112 112),Z1822,Z1822⟩,⟨(R u120 Z2775 120),Z6494,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z513,Z4247,Z513,Z513⟩,⟨Z1321,Z5132,Z1321,Z1321⟩,⟨Z2185,(R (R Z5672 u102 102) u103 103),Z2185,Z2185⟩,⟨Z3158,Z6853,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4484 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1440,(R (R Z5255 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2321 109),(R Z5821 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3454,(R Z7308 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,Z7495,(R u65 Z115 65)⟩,⟨Z992,(R Z4929 u103 103),Z992,Z992⟩,⟨Z1628,Z5443,Z1628,Z1628⟩,⟨Z2574,Z6258,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z334 72),Z3879,Z7714,(R u72 Z334 72)⟩,⟨(R Z1145 u88 88),(R (R (R Z5048 u60 60) u112 112) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1945 u40 40),(R Z5560 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 Z2871 120),Z6599,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z545,Z4327,Z545,Z545⟩,⟨Z1355,(R Z5163 u102 102),Z1355,Z1355⟩,⟨Z2215,(R Z5700 u112 112),Z2215,Z2215⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z6945 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4542 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1468 29),(R Z5283 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2361 109),Z5875,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3498,(R (R Z7405 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z24 65)⟩,⟨Z904,(R Z4615 u102 102),Z904,Z904⟩,⟨(R u93 Z1496 93),(R Z5335 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2461 u16 16) u40 40),Z6038,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z175,Z3756,Z7548,Z175⟩,⟨Z1019,Z4967,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5476 u102 102) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2626,(R (R Z6330 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z471,Z4114,Z471,Z471⟩,⟨(R Z1198 u88 88),Z5086,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2968 u60 60),(R (R Z6791 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z574,Z4370,Z574,Z574⟩,⟨Z1393,Z5208,Z1393,Z1393⟩,⟨Z2251,(R (R Z5735 u60 60) u124 124),Z2251,Z2251⟩,⟨Z3335,(R (R Z7077 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,(R (R Z7447 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z931,(R (R Z4663 u60 60) u124 124),Z931,Z931⟩,⟨(R u93 Z1530 93),(R Z5388 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2514 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z255,Z3800,Z7590,Z255⟩,⟨(R u93 Z1076 93),(R Z4994 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1783,(R (R Z5506 u60 60) u124 124),Z1783,Z1783⟩,⟨(R Z2731 u125 125),(R Z6402 u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z500,Z4203,Z500,Z500⟩,⟨(R u93 Z1286 93),Z5109,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2160,(R (R Z5640 u60 60) u124 124),Z2160,Z2160⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z6826 u88 88),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4432 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1413,(R Z5238 u102 102),Z1413,Z1413⟩,⟨(R u45 Z2300 45),(R (R (R Z5791 u102 102) u103 103) u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3412,Z7277,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R (R Z7478 u16 16) u80 80),Z88⟩,⟨Z979,Z4908,Z979,Z979⟩,⟨(R u93 Z1581 93),Z5424,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),Z6190,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3854,(R Z7653 u88 88),(R Z298 u102 102)⟩,⟨Z1116,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1116,Z1116⟩,⟨Z1832,Z5535,Z1832,Z1832⟩,⟨(R (R Z2809 u56 56) u63 63),Z6534,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z522,(R Z4296 u112 112),Z522,Z522⟩,⟨Z1328,(R Z5140 u103 103),Z1328,Z1328⟩,⟨Z2189,(R Z5678 u102 102),Z2189,Z2189⟩,⟨Z3183,Z6866,Z3183,Z3183⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4503 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1445,(R Z5260 u103 103),Z1445,Z1445⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3460,(R Z7340 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R Z7501 u88 88),(R u65 Z125 65)⟩,⟨Z996,(R (R Z4934 u60 60) u124 124),Z996,Z996⟩,⟨(R Z1632 u16 16),(R Z5449 u112 112),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2579 49),(R (R Z6295 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4055,Z7736,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1149,Z5060,Z1149,Z1149⟩,⟨Z1949,Z5566,Z1949,Z1949⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6658,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z550,(R Z4334 u102 102),Z550,Z550⟩,⟨Z1359,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1359,Z1359⟩,⟨Z2224,(R Z5711 u100 100),Z2224,Z2224⟩,⟨Z3264,Z6953,Z3264,Z3264⟩⟩,⟨⟨(R Z772 u80 80),Z4547,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1472 29),(R Z5290 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,Z5954,Z2382,Z2382⟩,⟨Z3505,(R (R Z7410 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3533,(R (R Z7416 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4580 u60 60) u100 100) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1479 29),Z5301,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2395 45),Z5978,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3719,(R Z7511 u88 88),(R u65 Z130 65)⟩,⟨Z1001,Z4950,Z1001,Z1001⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5459 u112 112),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z429,Z4072,Z7751,Z429⟩,⟨Z1155,Z5066,Z1155,Z1155⟩,⟨(R Z1999 u40 40),(R Z5579 u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2901 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z559,Z4343,Z559,Z559⟩,⟨Z1370,(R (R Z5180 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2237,(R Z5719 u102 102),Z2237,Z2237⟩,⟨(R u120 Z3305 120),Z6987,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,(R (R Z7434 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z920,(R (R Z4630 u103 103) u112 112),Z920,Z920⟩,⟨(R u29 Z1503 29),(R Z5355 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2498 49),(R Z6054 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3762,Z7556,(R Z191 u100 100)⟩,⟨Z1030,(R (R Z4976 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1736,(R (R Z5483 u103 103) u112 112),Z1736,Z1736⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6343 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z483,(R Z4154 u102 102),Z483,Z483⟩,⟨Z1212,(R Z5093 u102 102),Z1212,Z1212⟩,⟨Z2136,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2136,Z2136⟩,⟨Z2989,Z6803,Z2989,Z2989⟩⟩,⟨⟨Z585,(R Z4386 u102 102),Z585,Z585⟩,⟨Z1401,(R Z5214 u103 103),Z1401,Z1401⟩,⟨(R Z2266 u60 60),(R (R (R Z5744 u60 60) u112 112) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3352,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R (R Z7455 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z941,(R (R Z4684 u60 60) u124 124),Z941,Z941⟩,⟨(R u93 Z1535 93),(R Z5403 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2519 113),Z6130,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z266,Z3817,Z7615,Z266⟩,⟨Z1091,(R Z5003 u102 102),Z1091,Z1091⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5516 u112 112),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2756 u56 56),Z6434,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z505,(R Z4224 u103 103),Z505,Z505⟩,⟨Z1304,(R Z5118 u102 102),Z1304,Z1304⟩,⟨Z2176,(R Z5655 u103 103),Z2176,Z2176⟩,⟨Z3041,Z6842,Z3041,Z3041⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4458 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1419,Z5245,Z1419,Z1419⟩,⟨(R u45 Z2312 45),(R Z5800 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3427,(R (R Z7298 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R (R Z7485 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z984,(R Z4913 u103 103),Z984,Z984⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5431,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2552 113),Z6210,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3868,(R Z7670 u88 88),Z320⟩,⟨Z1128,(R Z5034 u103 103),Z1128,Z1128⟩,⟨(R u45 Z1885 45),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u120 Z2820 120),Z6550,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z536,Z4314,Z536,Z536⟩,⟨Z1342,Z5146,Z1342,Z1342⟩,⟨Z2204,Z5687,Z2204,Z2204⟩,⟨(R Z3207 u125 125),(R (R Z6932 u16 16) u80 80),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4522 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1456,Z5266,Z1456,Z1456⟩,⟨(R u45 Z2333 45),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3467,Z7382,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3540,(R (R Z7421 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4603 u102 102) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1486 93),Z5313,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z5994,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z163 u8 8),Z3729,Z7516,(R Z163 u8 8)⟩,⟨Z1005,Z4955,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5465 u100 100) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4091 u103 103),Z7779,(R u65 Z447 65)⟩,⟨Z1172,Z5071,Z1172,Z1172⟩,⟨Z2083,(R Z5599 u102 102),Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z563,(R (R Z4357 u60 60) u124 124),Z563,Z563⟩,⟨Z1383,Z5193,Z1383,Z1383⟩,⟨Z2241,(R Z5725 u103 103),Z2241,Z2241⟩,⟨Z3320,Z7057,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R (R Z7439 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z924,(R Z4643 u103 103),Z924,Z924⟩,⟨(R u29 Z1507 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),Z6074,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R Z7571 u88 88),(R u65 Z221 65)⟩,⟨(R Z1037 u88 88),(R Z4983 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5489 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6358,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z491,(R (R Z4179 u60 60) u124 124),Z491,Z491⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5099 u60 60) u124 124),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2150,(R (R Z5627 u103 103) u112 112),Z2150,Z2150⟩,⟨(R Z2993 u124 124),Z6811,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z594,(R (R Z4409 u60 60) u124 124),Z594,Z594⟩,⟨Z1406,(R Z5226 u102 102),Z1406,Z1406⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3359,(R (R Z7196 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R (R Z7470 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z960,(R Z4703 u112 112),Z960,Z960⟩,⟨(R u29 Z1554 29),(R (R Z5415 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z6150,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3824,(R Z7633 u88 88),(R u72 Z275 72)⟩,⟨Z1099,(R Z5007 u112 112),Z1099,Z1099⟩,⟨(R Z1817 u103 103),(R Z5524 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2769,(R Z6470 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z509,(R Z4235 u112 112),Z509,Z509⟩,⟨Z1311,Z5125,Z1311,Z1311⟩,⟨Z2182,(R (R Z5660 u60 60) u124 124),Z2182,Z2182⟩,⟨(R Z3049 u124 124),Z6849,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4469,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1427,Z5251,Z1427,Z1427⟩,⟨(R u109 Z2317 109),(R (R Z5809 u102 102) u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3439,(R (R Z7305 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3682,(R Z7489 u88 88),(R u1 Z103 1)⟩,⟨Z989,Z4922,Z989,Z989⟩,⟨Z1606,(R Z5438 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z6238,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3876,Z7692,(R u72 Z329 72)⟩,⟨(R Z1142 u88 88),(R Z5042 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1931,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1931,Z1931⟩,⟨(R u120 Z2867 120),Z6578,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z542,Z4320,Z542,Z542⟩,⟨Z1349,(R Z5159 u102 102),Z1349,Z1349⟩,⟨Z2211,(R (R Z5695 u60 60) u124 124),Z2211,Z2211⟩,⟨(R u127 Z3243 127),(R (R Z6940 u16 16) u80 80),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z724,(R Z4533 u112 112),Z724,Z724⟩,⟨(R Z1463 u124 124),(R Z5279 u102 102),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2337 45),(R Z5855 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3493,(R (R Z7400 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z21 65)⟩,⟨Z894,(R (R (R Z4612 u60 60) u102 102) u124 124),Z894,Z894⟩,⟨(R u93 Z1491 93),(R Z5322 u112 112),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2458 u16 16),Z6014,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R Z167 u8 8),Z3738,Z7534,(R Z167 u8 8)⟩,⟨Z1009,Z4960,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5473 u102 102) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z465,(R (R Z4110 u60 60) u124 124),Z7826,Z465⟩,⟨(R Z1195 u88 88),(R Z5080 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2107,(R (R Z5605 u60 60) u124 124),Z2107,Z2107⟩,⟨Z2952,(R (R Z6786 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z568,Z4361,Z568,Z568⟩,⟨Z1388,Z5201,Z1388,Z1388⟩,⟨Z2246,(R Z5730 u103 103),Z2246,Z2246⟩,⟨Z3327,(R (R Z7072 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R (R Z7443 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z928,(R Z4656 u112 112),Z928,Z928⟩,⟨(R u93 Z1527 93),(R (R (R Z5379 u60 60) u100 100) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),Z6090,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,Z7581,(R u65 Z233 65)⟩,⟨Z1042,Z4989,Z1042,Z1042⟩,⟨Z1765,(R (R Z5496 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2714 113),Z6382,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z497,Z4195,Z497,Z497⟩,⟨(R u29 Z1266 29),Z5104,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2157,(R (R Z5635 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2997,(R Z6820 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z605,Z4414,Z605,Z605⟩,⟨Z1410,(R Z5230 u112 112),Z1410,Z1410⟩,⟨(R u45 Z2297 45),(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3385,(R (R Z7200 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R (R Z7474 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z969,(R (R Z4724 u60 60) u124 124),Z969,Z969⟩,⟨(R u29 Z1565 29),(R Z5421 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z6178,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3843,(R Z7643 u88 88),(R u72 Z285 72)⟩,⟨Z1108,(R (R Z5021 u102 102) u103 103),Z1108,Z1108⟩,⟨Z1826,(R (R Z5529 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2778,Z6498,Z2778,Z2778⟩⟩,⟨⟨Z517,Z4254,Z517,Z517⟩,⟨Z1322,(R Z5133 u112 112),Z1322,Z1322⟩,⟨Z2186,(R Z5674 u102 102),Z2186,Z2186⟩,⟨Z3169,Z6855,Z3169,Z3169⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4487,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1441,Z5256,Z1441,Z1441⟩,⟨(R u109 Z2322 109),(R (R Z5823 u103 103) u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3455,Z7309,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3706,Z7497,(R u65 Z116 65)⟩,⟨Z993,Z4930,Z993,Z993⟩,⟨(R Z1629 u16 16),(R Z5446 u103 103),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2575,Z6270,Z2575,Z2575⟩⟩,⟨⟨(R Z352 u103 103),Z3881,Z7715,(R Z352 u103 103)⟩,⟨Z1146,(R (R Z5054 u60 60) u124 124),Z1146,Z1146⟩,⟨(R Z1946 u40 40),(R (R Z5561 u103 103) u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6649,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z546,Z4328,Z546,Z546⟩,⟨Z1356,(R Z5165 u103 103),Z1356,Z1356⟩,⟨Z2217,(R (R Z5705 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u127 (R Z3260 u125 125) 127),Z6948,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4543 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1469 29),(R Z5285 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),Z5919,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3500,(R (R Z7406 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z25 65)⟩,⟨Z905,(R Z4616 u102 102),Z905,Z905⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5337 u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2490 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3758,Z7549,(R u72 Z178 72)⟩,⟨Z1023,(R Z4970 u102 102),Z1023,Z1023⟩,⟨Z1712,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1712,Z1712⟩,⟨Z2628,(R (R Z6331 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z472,Z4130,Z472,Z472⟩,⟨(R Z1199 u88 88),Z5088,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z5617 u102 102) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2970 u60 60),(R (R Z6792 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z575,Z4372,Z575,Z575⟩,⟨Z1394,Z5209,Z1394,Z1394⟩,⟨Z2253,Z5736,Z2253,Z2253⟩,⟨Z3337,(R (R Z7078 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R (R Z7450 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z932,(R (R Z4664 u60 60) u124 124),Z932,Z932⟩,⟨(R u93 Z1531 93),(R (R Z5392 u103 103) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),(R (R Z6111 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z256,Z3810,Z7594,Z256⟩,⟨(R u93 Z1077 93),Z4995,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1785,Z5509,Z1785,Z1785⟩,⟨Z2734,Z6410,Z2734,Z2734⟩⟩,⟨⟨Z501,Z4210,Z501,Z501⟩,⟨(R u93 Z1287 93),(R Z5110 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2161,(R (R (R Z5644 u60 60) u112 112) u124 124),Z2161,Z2161⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z6828 u88 88),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4434 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1414,(R Z5239 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2301 45),(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3413,(R (R Z7294 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R (R Z7480 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z980,Z4909,Z980,Z980⟩,⟨(R u93 Z1582 93),Z5425,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),Z6194,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3856,(R Z7654 u88 88),Z300⟩,⟨Z1117,(R Z5027 u102 102),Z1117,Z1117⟩,⟨Z1833,Z5536,Z1833,Z1833⟩,⟨(R Z2810 u56 56),Z6541,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z525,(R (R Z4302 u60 60) u124 124),Z525,Z525⟩,⟨Z1329,Z5141,Z1329,Z1329⟩,⟨Z2191,(R Z5680 u103 103),Z2191,Z2191⟩,⟨Z3195,Z6868,Z3195,Z3195⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4504 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1447,Z5261,Z1447,Z1447⟩,⟨Z2329,(R (R Z5830 u103 103) u112 112),Z2329,Z2329⟩,⟨Z3462,Z7344,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R Z7503 u88 88),(R u65 Z126 65)⟩,⟨Z997,Z4935,Z997,Z997⟩,⟨Z1645,(R (R Z5451 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2586 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4062,Z7738,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1151,Z5061,Z1151,Z1151⟩,⟨(R Z1950 u40 40),(R (R Z5569 u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6666,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z551,(R Z4336 u102 102),Z551,Z551⟩,⟨Z1360,(R Z5170 u103 103),Z1360,Z1360⟩,⟨Z2225,(R (R (R Z5714 u60 60) u100 100) u124 124),Z2225,Z2225⟩,⟨Z3280,Z6956,Z3280,Z3280⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4556 u100 100) u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z5962,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3506,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,(R (R Z7417 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4589 u102 102) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1483 29),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2397 45),(R Z5982 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z141,Z3721,Z7512,Z141⟩,⟨Z1002,Z4952,Z1002,Z1002⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5461 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),(R (R Z6307 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4077,Z7753,(R u65 Z434 65)⟩,⟨Z1158,Z5067,Z1158,Z1158⟩,⟨(R Z2001 u40 40),(R (R Z5584 u60 60) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2921 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z560,(R Z4350 u112 112),Z560,Z560⟩,⟨Z1380,Z5181,Z1380,Z1380⟩,⟨Z2238,(R (R Z5720 u102 102) u112 112),Z2238,Z2238⟩,⟨Z3317,Z7004,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R (R Z7435 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z921,(R (R Z4631 u103 103) u112 112),Z921,Z921⟩,⟨(R u29 Z1504 29),(R Z5358 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2502 49),Z6058,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z194,Z3763,(R Z7567 u88 88),Z194⟩,⟨Z1031,Z4977,Z1031,Z1031⟩,⟨Z1737,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1737,Z1737⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6347 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z486,(R Z4156 u102 102),Z486,Z486⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5094 u103 103),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2144,(R Z5623 u102 102),Z2144,Z2144⟩,⟨Z2990,Z6805,Z2990,Z2990⟩⟩,⟨⟨(R Z588 u16 16),(R Z4388 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1402,Z5215,Z1402,Z1402⟩,⟨Z2272,(R Z5745 u112 112),Z2272,Z2272⟩,⟨Z3353,(R (R Z7191 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R (R Z7459 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z955,(R (R (R Z4698 u60 60) u112 112) u124 124),Z955,Z955⟩,⟨(R u93 Z1536 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2520 113),Z6134,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z267,Z3818,Z7617,Z267⟩,⟨Z1095,(R Z5004 u103 103),Z1095,Z1095⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5518 u60 60) u124 124),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2757 u56 56),(R Z6450 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z506,Z4227,Z506,Z506⟩,⟨Z1307,(R Z5119 u103 103),Z1307,Z1307⟩,⟨Z2177,Z5656,Z2177,Z2177⟩,⟨(R u127 Z3042 127),Z6843,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z618,(R (R Z4459 u60 60) u124 124),Z618,Z618⟩,⟨Z1421,Z5247,Z1421,Z1421⟩,⟨(R u109 Z2313 109),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3428,(R (R Z7300 u16 16) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R (R Z7486 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z985,(R Z4916 u112 112),Z985,Z985⟩,⟨(R u93 Z1593 93),Z5432,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),Z6214,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3873,(R Z7675 u88 88),(R Z323 u8 8)⟩,⟨Z1131,(R Z5037 u112 112),Z1131,Z1131⟩,⟨(R u45 Z1886 45),(R Z5552 u102 102),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u127 (R u120 Z2822 120) 127),Z6554,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z537,Z4316,Z537,Z537⟩,⟨Z1344,(R (R (R Z5154 u60 60) u100 100) u124 124),Z1344,Z1344⟩,⟨Z2205,(R (R Z5690 u60 60) u124 124),Z2205,Z2205⟩,⟨(R Z3208 u125 125),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R Z720 u80 80),Z4527,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1460,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1460,Z1460⟩,⟨(R u45 Z2334 45),(R Z5845 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3488,Z7394,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R (R Z7422 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4604 u102 102) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1487 93),Z5314,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2441,Z5995,Z2441,Z2441⟩⟩,⟨⟨(R Z164 u8 8),Z3733,Z7517,(R Z164 u8 8)⟩,⟨Z1006,(R Z4957 u102 102),Z1006,Z1006⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5467 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z455,(R Z4092 u103 103),Z7781,Z455⟩,⟨Z1186,Z5074,Z1186,Z1186⟩,⟨(R u45 Z2084 45),(R Z5600 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,(R (R Z4358 u60 60) u124 124),Z564,Z564⟩,⟨Z1384,Z5196,Z1384,Z1384⟩,⟨Z2242,(R Z5726 u103 103),Z2242,Z2242⟩,⟨Z3321,(R (R Z7069 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R (R Z7440 u16 16) u80 80),Z35⟩,⟨Z925,Z4652,Z925,Z925⟩,⟨(R u29 Z1508 29),Z5371,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),Z6078,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R Z7572 u88 88),(R u65 Z226 65)⟩,⟨(R Z1038 u88 88),Z4984,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5491 u60 60) u124 124),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2682 49),Z6362,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z492,(R (R Z4180 u60 60) u124 124),Z492,Z492⟩,⟨Z1254,Z5100,Z1254,Z1254⟩,⟨Z2151,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2151,Z2151⟩,⟨(R Z2994 u124 124),Z6815,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z599,(R (R Z4410 u60 60) u124 124),Z599,Z599⟩,⟨Z1407,(R Z5227 u103 103),Z1407,Z1407⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5768 u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3375,(R (R Z7197 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R (R Z7471 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z962,(R (R Z4721 u60 60) u124 124),Z962,Z962⟩,⟨(R u29 Z1555 29),Z5418,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z6154,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3825,(R Z7637 u88 88),(R u72 Z276 72)⟩,⟨Z1101,(R (R Z5009 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1820,Z5525,Z1820,Z1820⟩,⟨(R u120 Z2771 120),(R Z6474 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z511,(R (R Z4243 u60 60) u124 124),Z511,Z511⟩,⟨Z1315,Z5127,Z1315,Z1315⟩,⟨Z2183,Z5661,Z2183,Z2183⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6850,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4470,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1430,Z5252,Z1430,Z1430⟩,⟨(R u109 Z2318 109),(R (R (R Z5814 u60 60) u102 102) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3451,(R (R Z7306 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3683,Z7490,(R u1 Z104 1)⟩,⟨Z990,Z4924,Z990,Z990⟩,⟨Z1624,(R (R Z5440 u60 60) u124 124),Z1624,Z1624⟩,⟨(R u113 Z2557 113),(R Z6246 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3877,Z7696,(R u72 Z331 72)⟩,⟨(R Z1143 u88 88),(R (R Z5044 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1934,(R Z5557 u102 102),Z1934,Z1934⟩,⟨(R u120 Z2868 120),Z6582,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z543,Z4323,Z543,Z543⟩,⟨Z1353,(R (R Z5160 u102 102) u112 112),Z1353,Z1353⟩,⟨Z2212,Z5696,Z2212,Z2212⟩,⟨(R u127 Z3245 127),(R (R Z6941 u16 16) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4534 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1464 u124 124),(R (R Z5280 u102 102) u112 112),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2338 45),(R (R Z5860 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3495,(R (R Z7401 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z22 65)⟩,⟨Z900,(R Z4613 u102 102),Z900,Z900⟩,⟨(R u93 Z1493 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u40 40),Z6030,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨(R u72 Z172 72),Z3739,Z7546,(R u72 Z172 72)⟩,⟨Z1017,(R (R Z4963 u60 60) u124 124),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5474 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z6323 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z466,(R (R Z4111 u60 60) u124 124),Z7829,Z466⟩,⟨(R Z1196 u88 88),(R Z5083 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),Z5606,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2953,(R (R Z6787 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z569,Z4362,Z569,Z569⟩,⟨Z1389,(R Z5203 u112 112),Z1389,Z1389⟩,⟨Z2247,Z5732,Z2247,Z2247⟩,⟨Z3328,(R (R Z7073 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R (R Z7444 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z929,(R (R Z4661 u60 60) u124 124),Z929,Z929⟩,⟨(R u93 Z1528 93),(R (R Z5385 u102 102) u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z6094,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,Z3797,Z7582,Z244⟩,⟨(R u29 Z1044 29),Z4991,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1770,(R (R (R Z5500 u60 60) u112 112) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2719 113),Z6386,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z498,Z4196,Z498,Z498⟩,⟨Z1278,(R Z5106 u102 102),Z1278,Z1278⟩,⟨Z2158,Z5636,Z2158,Z2158⟩,⟨(R Z2998 u124 124),(R Z6822 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z606,Z4416,Z606,Z606⟩,⟨Z1411,(R (R Z5232 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u45 Z2298 45),(R (R (R Z5786 u60 60) u100 100) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3390,(R (R Z7201 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R (R Z7475 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z970,Z4906,Z970,Z970⟩,⟨(R u29 Z1567 29),(R Z5422 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),Z6182,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3847,(R Z7645 u88 88),(R u72 Z287 72)⟩,⟨Z1111,(R Z5022 u102 102),Z1111,Z1111⟩,⟨Z1827,Z5530,Z1827,Z1827⟩,⟨(R Z2785 u102 102),Z6510,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z518,Z4256,Z518,Z518⟩,⟨Z1323,(R (R Z5135 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2187,(R (R Z5675 u102 102) u112 112),Z2187,Z2187⟩,⟨Z3181,Z6863,Z3181,Z3181⟩⟩,⟨⟨Z671,(R Z4495 u112 112),Z671,Z671⟩,⟨Z1442,(R Z5258 u100 100),Z1442,Z1442⟩,⟨(R u109 Z2324 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3456,Z7314,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,Z7498,(R u65 Z117 65)⟩,⟨Z994,Z4931,Z994,Z994⟩,⟨(R Z1630 u16 16),Z5447,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2576 49),Z6278,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z380 72),(R Z3954 u112 112),Z7734,(R u72 Z380 72)⟩,⟨(R Z1147 u88 88),Z5058,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1947 u40 40),(R (R (R Z5563 u60 60) u103 103) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u120 (R u104 Z2874 104) 120),Z6651,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z547,(R Z4332 u100 100),Z547,Z547⟩,⟨Z1357,(R Z5166 u103 103),Z1357,Z1357⟩,⟨Z2220,(R (R Z5708 u100 100) u102 102),Z2220,Z2220⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6950,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z750,(R (R Z4544 u60 60) u124 124),Z750,Z750⟩,⟨(R u29 Z1470 29),(R Z5286 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2365 109),Z5935,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3501,(R (R Z7408 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3555,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z26 65)⟩,⟨Z906,(R Z4621 u103 103),Z906,Z906⟩,⟨Z1500,(R Z5347 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2493 49),(R (R Z6043 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3759,Z7551,(R u72 Z179 72)⟩,⟨Z1024,(R Z4971 u103 103),Z1024,Z1024⟩,⟨Z1723,(R Z5479 u102 102),Z1723,Z1723⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6334 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z475,Z4136,Z475,Z475⟩,⟨Z1202,Z5089,Z1202,Z1202⟩,⟨(R u109 Z2122 109),(R Z5618 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,(R Z6794 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z579,Z4374,Z579,Z579⟩,⟨Z1395,Z5210,Z1395,Z1395⟩,⟨Z2255,(R Z5738 u112 112),Z2255,Z2255⟩,⟨Z3339,(R (R Z7080 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R (R Z7451 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z933,Z4667,Z933,Z933⟩,⟨(R u93 Z1532 93),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2516 113),Z6114,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z257,Z3811,Z7599,Z257⟩,⟨(R u93 Z1082 93),(R Z4997 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1788,Z5510,Z1788,Z1788⟩,⟨Z2742,Z6414,Z2742,Z2742⟩⟩,⟨⟨Z502,Z4211,Z502,Z502⟩,⟨(R u93 Z1292 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2162,(R Z5645 u112 112),Z2162,Z2162⟩,⟨(R Z3025 u63 63),Z6838,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4435 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1415,Z5241,Z1415,Z1415⟩,⟨(R u45 Z2302 45),(R (R Z5794 u102 102) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3417,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,(R (R Z7481 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z981,Z4910,Z981,Z981⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5426 u112 112),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2549 113),Z6198,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z3857,(R Z7655 u88 88),Z314⟩,⟨Z1119,(R Z5030 u103 103),Z1119,Z1119⟩,⟨Z1834,(R Z5537 u112 112),Z1834,Z1834⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6542,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z528,(R (R Z4303 u60 60) u124 124),Z528,Z528⟩,⟨Z1330,Z5142,Z1330,Z1330⟩,⟨Z2197,(R Z5681 u103 103),Z2197,Z2197⟩,⟨Z3203,Z6873,Z3203,Z3203⟩⟩,⟨⟨(R Z695 u16 16),(R Z4514 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1450,Z5262,Z1450,Z1450⟩,⟨(R u45 Z2330 45),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3463,Z7346,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R Z7505 u88 88),(R u65 Z127 65)⟩,⟨Z998,(R Z4943 u102 102),Z998,Z998⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5456 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R (R Z6299 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4064,Z7740,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1152,Z5062,Z1152,Z1152⟩,⟨Z1990,(R (R Z5574 u60 60) u124 124),Z1990,Z1990⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6674,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z555,(R Z4338 u103 103),Z555,Z555⟩,⟨Z1362,(R Z5173 u112 112),Z1362,Z1362⟩,⟨Z2231,(R Z5715 u100 100),Z2231,Z2231⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z6973 u88 88),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4564 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1475 29),Z5296,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2384 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3527,(R (R Z7412 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3538,(R (R Z7418 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4595 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1484 93),(R Z5305 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z5986,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z161,Z3722,Z7513,Z161⟩,⟨Z1003,Z4953,Z1003,Z1003⟩,⟨(R (R Z1658 u80 80) u88 88),Z5462,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4086 u102 102),Z7776,(R u65 Z440 65)⟩,⟨Z1167,(R Z5068 u112 112),Z1167,Z1167⟩,⟨(R Z2002 u40 40),(R Z5589 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2927 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z561,(R Z4351 u112 112),Z561,Z561⟩,⟨Z1381,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1381,Z1381⟩,⟨Z2239,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2239,Z2239⟩,⟨Z3318,Z7017,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R (R Z7437 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z922,(R (R (R Z4639 u60 60) u103 103) u124 124),Z922,Z922⟩,⟨(R u29 Z1505 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),Z6062,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R Z7568 u88 88),(R u1 Z195 1)⟩,⟨Z1035,Z4979,Z1035,Z1035⟩,⟨Z1758,(R Z5486 u103 103),Z1758,Z1758⟩,⟨(R u120 Z2661 120),Z6350,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z488,(R Z4170 u112 112),Z488,Z488⟩,⟨(R (R Z1225 u8 8) u56 56),Z5095,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2145,(R Z5625 u103 103),Z2145,Z2145⟩,⟨Z2991,(R Z6806 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z590 u16 16),(R Z4402 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1403,Z5216,Z1403,Z1403⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z5750 u60 60) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3355,(R (R Z7192 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R (R Z7460 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z957,(R (R (R Z4699 u60 60) u112 112) u124 124),Z957,Z957⟩,⟨Z1552,(R (R (R Z5409 u60 60) u112 112) u124 124),Z1552,Z1552⟩,⟨(R u113 Z2521 113),Z6142,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3821,Z7620,(R Z268 u8 8)⟩,⟨Z1096,Z5005,Z1096,Z1096⟩,⟨(R (R Z1814 u100 100) u103 103),Z5519,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2762 120),(R Z6454 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z507,Z4231,Z507,Z507⟩,⟨Z1309,(R Z5122 u112 112),Z1309,Z1309⟩,⟨Z2178,Z5657,Z2178,Z2178⟩,⟨(R u127 Z3043 127),Z6845,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4460 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1424,(R Z5249 u102 102),Z1424,Z1424⟩,⟨(R u109 Z2314 109),(R Z5805 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3430,(R (R Z7302 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3679,(R (R Z7487 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z986,(R (R Z4918 u60 60) u124 124),Z986,Z986⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5434 u102 102),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2554 113),Z6218,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3874,(R Z7677 u88 88),(R Z325 u8 8)⟩,⟨Z1139,(R (R Z5039 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u109 Z1917 109),(R Z5553 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u127 Z2828 127),Z6557,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z539,Z4318,Z539,Z539⟩,⟨Z1347,(R (R Z5157 u102 102) u103 103),Z1347,Z1347⟩,⟨Z2209,Z5691,Z2209,Z2209⟩,⟨(R Z3209 u125 125),(R (R Z6936 u16 16) u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z721 u80 80),Z4529,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1461 u124 124),(R (R Z5277 u102 102) u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2335 45),(R (R Z5850 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3489,(R (R Z7398 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1489 93),(R Z5318 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2456 u40 40),Z6006,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z165,Z3735,Z7528,Z165⟩,⟨Z1007,(R Z4958 u103 103),Z1007,Z1007⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,(R Z4104 u112 112),Z7822,Z459⟩,⟨Z1190,Z5077,Z1190,Z1190⟩,⟨(R u45 Z2090 45),Z5602,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2942 u125 125),(R (R Z6783 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z565,(R (R Z4359 u60 60) u124 124),Z565,Z565⟩,⟨Z1385,Z5197,Z1385,Z1385⟩,⟨Z2243,(R (R Z5727 u103 103) u112 112),Z2243,Z2243⟩,⟨Z3323,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3581,(R (R Z7441 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z926,(R Z4654 u112 112),Z926,Z926⟩,⟨(R u29 Z1509 29),(R Z5376 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),Z6082,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R Z7575 u88 88),(R u65 Z227 65)⟩,⟨(R Z1040 u88 88),(R Z4986 u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1762 u100 100),Z5492,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2708 113),Z6366,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z495,Z4182,Z495,Z495⟩,⟨(R u29 Z1255 29),Z5102,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,(R Z5630 u103 103),Z2152,Z2152⟩,⟨(R Z2995 u124 124),Z6817,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z600,(R (R Z4411 u60 60) u124 124),Z600,Z600⟩,⟨Z1408,Z5228,Z1408,Z1408⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z5771 u60 60) u100 100) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3378,(R (R Z7198 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R (R Z7472 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z967,(R (R Z4722 u60 60) u124 124),Z967,Z967⟩,⟨(R u29 Z1556 29),Z5419,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z6170,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z281,Z3830,(R Z7638 u88 88),Z281⟩,⟨Z1105,Z5010,Z1105,Z1105⟩,⟨Z1821,Z5526,Z1821,Z1821⟩,⟨(R u120 Z2773 120),(R Z6478 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z512,(R (R Z4244 u60 60) u124 124),Z512,Z512⟩,⟨Z1316,(R Z5129 u102 102),Z1316,Z1316⟩,⟨Z2184,(R (R (R Z5669 u60 60) u100 100) u124 124),Z2184,Z2184⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6851,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4479 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1437 u60 60),(R Z5253 u112 112),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2319 109),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3452,Z7307,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z113,Z3684,Z7494,Z113⟩,⟨Z991,(R Z4928 u102 102),Z991,Z991⟩,⟨(R Z1627 u16 16),Z5441,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2558 113),Z6254,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3878,Z7713,(R u72 Z332 72)⟩,⟨(R Z1144 u88 88),Z5045,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,(R Z5559 u103 103),Z1943,Z1943⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6586,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z544,Z4326,Z544,Z544⟩,⟨Z1354,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1354,Z1354⟩,⟨Z2214,(R (R (R Z5699 u60 60) u112 112) u124 124),Z2214,Z2214⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z6944 u16 16) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4535 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1465 u124 124),(R (R (R Z5282 u60 60) u102 102) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2339 45),(R (R (R Z5866 u60 60) u112 112) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3496,(R (R Z7404 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z23 65)⟩,⟨Z901,(R Z4614 u102 102),Z901,Z901⟩,⟨(R u93 Z1494 93),(R Z5330 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2460 u16 16) u40 40),Z6034,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨(R u72 Z173 72),Z3741,Z7547,(R u72 Z173 72)⟩,⟨Z1018,Z4964,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5475 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z470,(R (R Z4112 u60 60) u124 124),Z470,Z470⟩,⟨(R Z1197 u88 88),(R (R Z5085 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5611 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,(R (R Z6790 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z573,Z4363,Z573,Z573⟩,⟨Z1390,(R (R Z5205 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2249,(R Z5733 u112 112),Z2249,Z2249⟩,⟨Z3333,(R (R Z7076 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R (R Z7446 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z930,(R (R Z4662 u60 60) u124 124),Z930,Z930⟩,⟨(R u93 Z1529 93),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2513 113),Z6106,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,Z3799,Z7587,Z247⟩,⟨(R u93 Z1070 93),(R Z4993 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1782,(R Z5501 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2720 113),Z6394,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,Z4198,Z499,Z499⟩,⟨(R u93 Z1281 93),(R Z5107 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,(R Z5638 u112 112),Z2159,Z2159⟩,⟨Z2999,(R Z6823 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z611,Z4427,Z611,Z611⟩,⟨Z1412,Z5236,Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R (R Z5789 u102 102) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3410,Z7275,Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z87,Z3645,(R (R Z7477 u16 16) u80 80),Z87⟩,⟨Z971,Z4907,Z971,Z971⟩,⟨(R u93 Z1580 93),(R Z5423 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),(R Z6186 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z290,Z3852,(R Z7649 u88 88),Z290⟩,⟨Z1114,(R Z5023 u102 102),Z1114,Z1114⟩,⟨Z1828,(R Z5533 u102 102),Z1828,Z1828⟩,⟨Z2787,Z6518,Z2787,Z2787⟩⟩,⟨⟨Z519,(R Z4278 u102 102),Z519,Z519⟩,⟨Z1327,Z5136,Z1327,Z1327⟩,⟨Z2188,(R (R (R Z5677 u60 60) u102 102) u124 124),Z2188,Z2188⟩,⟨Z3182,Z6864,Z3182,Z3182⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4502 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1444,(R Z5259 u102 102),Z1444,Z1444⟩,⟨(R u109 Z2326 109),(R Z5826 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3458,(R Z7334 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,Z7500,(R u65 Z118 65)⟩,⟨Z995,(R Z4932 u112 112),Z995,Z995⟩,⟨(R Z1631 u16 16),Z5448,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2578 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4050,Z7735,(R u104 (R u72 Z383 72) 104)⟩,⟨Z1148,Z5059,Z1148,Z1148⟩,⟨(R Z1948 u40 40),(R Z5564 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2877 120),Z6654,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z548,(R Z4333 u102 102),Z548,Z548⟩,⟨Z1358,(R (R Z5167 u103 103) u112 112),Z1358,Z1358⟩,⟨Z2223,(R Z5710 u100 100),Z2223,Z2223⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6952,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4546,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1471 29),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2381 u102 102) u112 112),Z5939,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3503,(R (R Z7409 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z27 65)⟩,⟨Z907,(R Z4623 u103 103),Z907,Z907⟩,⟨(R u29 Z1501 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2496 49),Z6046,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z181,Z3760,Z7552,Z181⟩,⟨Z1025,Z4972,Z1025,Z1025⟩,⟨Z1729,(R Z5481 u103 103),Z1729,Z1729⟩,⟨(R Z2651 u56 56),(R (R Z6341 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z477,Z4137,Z477,Z477⟩,⟨Z1203,Z5090,Z1203,Z1203⟩,⟨(R u109 Z2128 109),(R Z5619 u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2979,Z6795,Z2979,Z2979⟩⟩,⟨⟨Z580,Z4378,Z580,Z580⟩,⟨Z1396,Z5211,Z1396,Z1396⟩,⟨Z2257,(R (R Z5740 u60 60) u124 124),Z2257,Z2257⟩,⟨Z3340,(R (R Z7188 u16 16) u80 80),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R (R Z7452 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z934,(R Z4676 u112 112),Z934,Z934⟩,⟨(R u93 Z1533 93),(R Z5398 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2517 113),Z6118,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z264,Z3813,Z7612,Z264⟩,⟨(R u93 Z1083 93),(R (R Z4999 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,(R Z5512 u102 102),Z1789,Z1789⟩,⟨Z2751,Z6426,Z2751,Z2751⟩⟩,⟨⟨Z503,(R Z4219 u102 102),Z503,Z503⟩,⟨(R u93 Z1293 93),Z5113,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,(R (R Z5650 u60 60) u124 124),Z2171,Z2171⟩,⟨(R u127 Z3037 127),Z6839,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z615,(R Z4451 u112 112),Z615,Z615⟩,⟨Z1416,(R Z5242 u112 112),Z1416,Z1416⟩,⟨(R u45 Z2303 45),(R (R Z5797 u102 102) u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3422,(R (R Z7296 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R (R Z7482 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z982,(R Z4911 u100 100),Z982,Z982⟩,⟨(R u93 Z1590 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z6206,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z316,Z3861,(R Z7667 u88 88),Z316⟩,⟨Z1120,(R (R Z5031 u103 103) u112 112),Z1120,Z1120⟩,⟨Z1838,(R (R Z5539 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u120 Z2817 120),Z6543,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z531,(R (R Z4304 u60 60) u124 124),Z531,Z531⟩,⟨Z1335,(R Z5143 u112 112),Z1335,Z1335⟩,⟨Z2198,(R (R Z5682 u103 103) u112 112),Z2198,Z2198⟩,⟨(R Z3205 u125 125),(R (R Z6886 u16 16) u80 80),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z696,(R Z4519 u102 102),Z696,Z696⟩,⟨Z1451,(R Z5263 u112 112),Z1451,Z1451⟩,⟨(R u45 Z2331 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3464,Z7359,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R Z7506 u88 88),(R u65 Z128 65)⟩,⟨Z999,(R Z4947 u112 112),Z999,Z999⟩,⟨(R Z1654 u88 88),Z5457,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2588 49),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4066,Z7748,(R u1 Z408 1)⟩,⟨Z1153,(R Z5064 u102 102),Z1153,Z1153⟩,⟨Z1996,Z5575,Z1996,Z1996⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6678,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z556,(R Z4340 u103 103),Z556,Z556⟩,⟨Z1363,(R (R Z5175 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2235,(R (R Z5717 u102 102) u103 103),Z2235,Z2235⟩,⟨(R u127 Z3294 127),(R Z6975 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z776,(R (R (R Z4578 u60 60) u100 100) u124 124),Z776,Z776⟩,⟨(R u29 Z1476 29),(R Z5298 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),(R (R Z5971 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3528,(R (R Z7413 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34880 ok34880)
