import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s34572 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293453) (lf 7674584206371291693076) (lf 90117)) (node (lf 29140078338053) (lf 116558702215196) (lf 29140078338053) (lf 29140078338053)) (node (lf 96718788228421268288241712) (lf 7896026214343152943150) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16175145189) (lf 1153059503383511062) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476787339) (lf 3350935) (lf 9002893895968383074326) (lf 11476787339)) (node (lf 1433647) (lf 8855446047466539712540) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 7896125297933001785398) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946225) (lf 1130533261190987832) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 3219847) (lf 6789194543922755797030) (lf 1220629)) (node (lf 99517816152213) (lf 123155906297886) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101239449) (lf 9298239993616737894484) (lf 15101239449) (lf 15101239449)) (node (lf 16443547861) (lf 1153059509289091182) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759301653) (lf 7527055291976643887128) (lf 7674737355146901635140) (lf 31337759301653)) (node (lf 1564861) (lf 2064508) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 1153059502712422412) (lf 1843297) (lf 1843297)) (node (lf 70927023792239) (lf 9445669789237164769288) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 7674728321559367811092) (lf 4630585349)) (node (lf 1324114368627269638) (lf 95667980976156) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125358017388676) (lf 9371864819434403758126) (lf 125358017388676) (lf 125358017388676)) (node (lf 110016382146554406048989228) (lf 1071946881670430756) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112710479093899) (lf 3375445) (lf 9445795897723312766998) (lf 112710479093899)) (node (lf 131404458746023) (lf 6641602572536254922782) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948557) (lf 9371864829330008408128) (lf 16174948557) (lf 16174948557)) (node (lf 70926083956785) (lf 1130534361507938372) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 117110136283283) (lf 5829873772398985314328) (lf 9076626843361478115376) (lf 117110136283283)) (node (lf 31339772796951) (lf 112161729380396) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810635) (lf 698140414741495816) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 8707529810309797806088) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393365) (lf 105563317338136) (lf 9076843027138708570180) (lf 12416393365)) (node (lf 1548349) (lf 9371729710346070769708) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1044920335231418382) (lf 1990891) (lf 1990891)) (node (lf 70927023743041) (lf 9445525676248111906828) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 9445669795834234535956) (lf 13221666949)) (node (lf 11745452171) (lf 7527091322972686172188) (lf 11745452171) (lf 11745452171)) (node (lf 7047012361) (lf 7822239241346715402292) (lf 7047012361) (lf 7047012361)) (node (lf 139104127393965) (lf 1130531060959739942) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1215997190170861574) (lf 3490145) (lf 9076590807967389319204) (lf 1215997190170861574)) (node (lf 1369155863667154988) (lf 9371729702649489375262) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14295916741) (lf 9298239982621621616704) (lf 14295916741) (lf 14295916741)) (node (lf 141303419347121) (lf 1130537660177088582) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 30238650343447) (lf 6346391613663047041048) (lf 8707908134668730171440) (lf 30238650343447)) (node (lf 135801968418967) (lf 105565196386356) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321693) (lf 1044920334828765192) (lf 6510321693) (lf 6510321693)) (node (lf 2023657) (lf 7305703361494888349704) (lf 2023657) (lf 2023657))) (node (node (lf 103914386137229) (lf 131951596797976) (lf 9445777909713082318918) (lf 103914386137229)) (node (lf 16980091061) (lf 7896071249239915102252) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 1130512368053829652) (lf 15638241445) (lf 15638241445)) (node (lf 141304358772929) (lf 7305649321597894688782) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 6789194535126662774806) (lf 13355786375)) (node (lf 130303739125925) (lf 8855355975473992138780) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 8855392017465150701620) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 1130531061630828592) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14027202697) (lf 3244399) (lf 8560181053094384680996) (lf 14027202697)) (node (lf 16308936883) (lf 7527136360068471586846) (lf 16308936883) (lf 16308936883)) (node (lf 14430134471) (lf 9372026965513663807564) (lf 14430134471) (lf 14430134471)) (node (lf 16577880243) (lf 1130534363923857512) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171548823) (lf 100065759117336) (lf 8560181064089500958776) (lf 118208171548823)) (node (lf 1405158271937331224) (lf 138550679928886) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16980353181) (lf 1130493675819008012) (lf 16980353181) (lf 16980353181)) (node (lf 2056435) (lf 8781532959386884407304) (lf 2056435) (lf 2056435))) (node (node (lf 2080612377) (lf 7084261378811794538524) (lf 9445795942803289505896) (lf 2080612377)) (node (lf 12953575599) (lf 8855392013067104190508) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 792718756635082774) (lf 7986798663) (lf 7986798663)) (node (lf 3227907) (lf 8707908115977032499214) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1161938600137375748) (lf 3260687) (lf 6789194534027151147028) (lf 1161938600137375748)) (node (lf 10773348927599370608644) (lf 139648446742556) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1153027620231151792) (lf 7527136368864564609070) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040960235) (lf 828752501791981604) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 3522881) (lf 8560181045397803286550) (lf 1155085)) (node (lf 25841409253391) (lf 94568603549726) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 117659958689846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 70926084202577) (lf 1130538758749208632) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 29139004497941) (lf 3441021) (lf 8707745999584586399782) (lf 29139004497941)) (node (lf 103916265447573) (lf 7896161313535881281566) (lf 103916265447573) (lf 103916265447573)) (node (lf 778333) (lf 9372026971011221946454) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 5460866824533992112136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677893641) (lf 9297942723055982067736) (lf 9002902928456405270596) (lf 1677893641)) (node (lf 2056381) (lf 138552827412566) (lf 2056381) (lf 2056381)) (node (lf 17248821471) (lf 738675560569667598) (lf 17248821471) (lf 17248821471)) (node (lf 115457138711704186097745982) (lf 9445777875628221857800) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483200005) (lf 3277089) (lf 9002893894868871446548) (lf 2483200005)) (node (lf 127005338427527) (lf 9297942725255005323292) (lf 127005338427527) (lf 127005338427527)) (node (lf 5839052807) (lf 138550143057966) (lf 5839052807) (lf 5839052807)) (node (lf 132507057873069) (lf 1153011674963247140) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11611119757) (lf 3490133) (lf 7231871364596804927524) (lf 11611119757)) (node (lf 8781442908838841073806) (lf 94568603549726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430150867) (lf 138551351017536) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107217) (lf 1130538759554515012) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99516071190661) (lf 6641530511643681980440) (lf 8707746005082144538672) (lf 99516071190661)) (node (lf 30239992635415) (lf 138550008840236) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827019) (lf 747682759421771784) (lf 1827019) (lf 1827019)) (node (lf 16577781943) (lf 6789077433839769534472) (lf 16577781943) (lf 16577781943))) (node (node (lf 237595) (lf 8855301930079440338968) (lf 9445795923012080205892) (lf 237595)) (node (lf 4094074925) (lf 7822230229749414133804) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 1130534357884059662) (lf 7852597349) (lf 7852597349)) (node (lf 70926889394241) (lf 8707754992490189996044) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 9076861015148939018260) (lf 1543577607)) (node (lf 26941055082509) (lf 9297978754052024352796) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094281) (lf 7896071253637961613364) (lf 7047094281) (lf 7047094281)) (node (lf 9298240007368015970476) (lf 1130534359494672422) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11745222791) (lf 3195235) (lf 7674674287159932289060) (lf 11745222791)) (node (lf 12953460911) (lf 98966650126366) (lf 12953460911) (lf 12953460911)) (node (lf 14832804037) (lf 117661435084876) (lf 14832804037) (lf 14832804037)) (node (lf 141303419117745) (lf 1044949473161969744) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 47832446984211) (lf 7084261376612771282968) (lf 8781713125362212110384) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 117659824472116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 1071941932593037320) (lf 8389369933) (lf 8389369933)) (node (lf 2105589) (lf 8781442887394336833544) (lf 2105589) (lf 2105589))) (node (node (lf 990895282651873428) (lf 8855392002071987912728) (lf 9445804931310846591046) (lf 990895282651873428)) (node (lf 9298023808193998979228) (lf 112161729380396) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443547845) (lf 1044920335634071572) (lf 16443547845) (lf 16443547845)) (node (lf 141304224686305) (lf 9445480641351349747726) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 9076590800270807924758) (lf 11208417415)) (node (lf 130304007577765) (lf 117658213859356) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 9371909858729212428340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 1130534360165761072) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114361021612172) (lf 3408241) (lf 9445624768634053771300) (lf 114361021612172)) (node (lf 1089971177462849682) (lf 8265006123018195828766) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16577650887) (lf 138552693194836) (lf 16577650887) (lf 16577650887)) (node (lf 68727329169461) (lf 1153049058358591592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488007) (lf 131951596797976) (lf 8560226100085774745656) (lf 100615985488007)) (node (lf 12416639157) (lf 116561118134336) (lf 12416639157) (lf 12416639157)) (node (lf 8523620447) (lf 882790748511567884) (lf 8523620447) (lf 8523620447)) (node (lf 114852675792889672658419772) (lf 7674737322161552801800) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6509813785) (lf 7895918118056491204636) (lf 9445804952201567518828) (lf 6509813785)) (node (lf 12819292319) (lf 9371909854331165917228) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 1130511268676403222) (lf 16577798375) (lf 16577798375)) (node (lf 3457285) (lf 9445804900524521013262) (lf 3457285) (lf 3457285))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 8707655917696434176020) (lf 1138823)) (node (lf 125906229436549) (lf 7527046286976412385308) (lf 125906229436549) (lf 125906229436549)) (node (lf 5704884293) (lf 8855301942174068244526) (lf 5704884293) (lf 5704884293)) (node (lf 16040943787) (lf 891802896575283236) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997285959254020) (lf 3293511) (lf 8560226081394077073430) (lf 9887652997285959254020)) (node (lf 91277957943850287122169894) (lf 105563719991326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 7896161326730020814902) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 1130512371275055172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801122309) (lf 3359103) (lf 9076861025044543668262) (lf 46732801122309)) (node (lf 103915996881045) (lf 9298122870339612098590) (lf 103915996881045) (lf 103915996881045)) (node (lf 778323) (lf 9372081019704308629600) (lf 778323) (lf 778323)) (node (lf 69826975260759) (lf 5534689829625983565832) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 84122774184073) (lf 98966247473176) (lf 8707800059272789360708) (lf 84122774184073)) (node (lf 2056383) (lf 139654889193596) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942032) (lf 1130500273023090702) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099733975230) (lf 9445804897225986129928) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 8781541973183208931348) (lf 9463472261)) (node (lf 126455515504774) (lf 7527082315773431414812) (lf 126455515504774) (lf 126455515504774)) (node (lf 15436669062) (lf 9371900848231422787630) (lf 15436669062) (lf 15436669062)) (node (lf 132507057823949) (lf 1130504672680280102) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112710479093893) (lf 3424599) (lf 9002758795676143108132) (lf 112710479093893)) (node (lf 1450033) (lf 9297933719155262193694) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 9298113881832055013440) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 1130517868967493702) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117110136348821) (lf 85772107743256) (lf 8560181059691454447664) (lf 117110136348821)) (node (lf 93696104730988573316399126) (lf 105564793733166) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728667) (lf 828747552714588168) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 8559964864919107715080) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302683) (lf 7822338305145354944536) (lf 8781587036667273412678) (lf 1302683)) (node (lf 8389107757) (lf 9297969755648862617644) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 738675560972320788) (lf 7315693637) (lf 7315693637)) (node (lf 141304359002353) (lf 9076861010750892507148) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 6493992586751244533782) (lf 2617368583)) (node (lf 90673421238059478307651620) (lf 7822284264148849655836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 7896125296833490157620) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574823) (lf 828759098861748272) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879440525) (lf 3178857) (lf 9445561718239270469668) (lf 11879440525)) (node (lf 132504104607917) (lf 9297969747952281223198) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295802005) (lf 7896161338824648720460) (lf 14295802005) (lf 14295802005)) (node (lf 9445818464107209818288) (lf 1071971070926241872) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84023517438318590189256710) (lf 7895918115857467949080) (lf 7305793459875714990136) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 139650057355316) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1130538755527983112) (lf 15101305037) (lf 15101305037)) (node (lf 2105577) (lf 7674674271766769500168) (lf 2105577) (lf 2105577))) (node (node (lf 2080563215) (lf 9298239960631389061144) (lf 9076843033735778336848) (lf 2080563215)) (node (lf 4362592287) (lf 9371864818334892130348) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 1071941933398343700) (lf 1892455) (lf 1892455)) (node (lf 17248952513) (lf 8560081961807954444302) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1188963496369373188) (lf 3522871) (lf 8707691947592964833302) (lf 1188963496369373188)) (node (lf 130304812884133) (lf 139648446742556) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 7527136373262611120182) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317913796782) (lf 1153059505128341552) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675923) (lf 3277173) (lf 9002947946860493013028) (lf 1543675923)) (node (lf 31339638464533) (lf 112160789856286) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 139652339056726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549875) (lf 1130537662727225452) (lf 16980549875) (lf 16980549875))) (node (node (lf 7895918115861830975622) (lf 7084324427007554584600) (lf 8707908139066776682552) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 1671244) (lf 106115288703129) (lf 106115288703129)) (node (lf 8523603999) (lf 936833944040112140) (lf 8523603999) (lf 8523603999)) (node (lf 141304224719085) (lf 9002902895471056437256) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6510092317) (lf 9371657643955939688476) (lf 6510092317) (lf 6510092317)) (node (lf 17114325151) (lf 7527082325669036064814) (lf 17114325151) (lf 17114325151)) (node (lf 16040911047) (lf 1130517865746268182) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 7674521155976508391444) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1089541) (lf 3391773) (lf 7674674278363839266836) (lf 1089541)) (node (lf 125356406513796) (lf 8855211860285916020764) (lf 125356406513796) (lf 125356406513796)) (node (lf 117111747289221) (lf 7822338317239982850094) (lf 117111747289221) (lf 117111747289221)) (node (lf 68727060930637) (lf 1044925283906158628) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10537246859) (lf 3457357) (lf 8707908120375079010326) (lf 10537246859)) (node (lf 105015240155303) (lf 131951999451166) (lf 105015240155303) (lf 105015240155303)) (node (lf 7584096337) (lf 7822338327135587500096) (lf 7584096337) (lf 7584096337)) (node (lf 62129722499121) (lf 1130531062973005892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86321931657363) (lf 3473791) (lf 7674674293757002055728) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 9372080983420424912926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 679963) (lf 698136016694919176) (lf 679963) (lf 679963)) (node (lf 13798700558169410289718) (lf 7231790284410349322248) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10268893321) (lf 100065759117336) (lf 9445669822222513602628) (lf 10268893321)) (node (lf 1400987) (lf 95669054717996) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 891797947900542990) (lf 1925349) (lf 1925349)) (node (lf 70927023841393) (lf 7674584201973245181964) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 8707800032884510294036) (lf 10000375941)) (node (lf 3154485291) (lf 8855247889082935050268) (lf 3154485291) (lf 3154485291)) (node (lf 7047012421) (lf 9372026949020989390894) (lf 7047012421) (lf 7047012421)) (node (lf 132507057627309) (lf 1130512369261789222) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25840603750411) (lf 3318163) (lf 7674638258362913259556) (lf 25840603750411)) (node (lf 62126769446957) (lf 95668115193886) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 9371909865326282195008) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 1130533262130511942) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7822230218758660702340) (lf 8855139800492854706200) (lf 8560226095687728234544) (lf 7822230218758660702340)) (node (lf 135802505339063) (lf 131953073193006) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810525) (lf 891797947497889800) (lf 1810525) (lf 1810525)) (node (lf 16577896633) (lf 7305649318299359805448) (lf 16577896633) (lf 16577896633))) (node (node (lf 1946329101) (lf 9371864807339775852568) (lf 8707908146763358076998) (lf 1946329101)) (node (lf 12953559197) (lf 9297978762848117375020) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 1130504671472320532) (lf 6778560549) (lf 6778560549)) (node (lf 17249067233) (lf 6125057700878335901710) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4765048839) (lf 3244337) (lf 7674584207470803320854) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 9298023790048298139676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162635) (lf 117659824472116) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503521126143666995246) (lf 1130512369932877872) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14027202703) (lf 3342697) (lf 8707745998485074772004) (lf 14027202703)) (node (lf 1466419) (lf 100066161770526) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 8855401037858544992332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 1153059507275825232) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301523) (lf 9371657641756916432920) (lf 8781532985775163473976) (lf 87421443301523)) (node (lf 35737953542169) (lf 116560447045686) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353237) (lf 698139315498287116) (lf 16980353237) (lf 16980353237)) (node (lf 1024123) (lf 7305793433487435923464) (lf 1024123) (lf 1024123))) (node (node (lf 999886538786652302) (lf 6346391615862070296604) (lf 9445795929609149972560) (lf 999886538786652302)) (node (lf 4228243487) (lf 131952938975276) (lf 4228243487) (lf 4228243487)) (node (lf 7047274535) (lf 1153006726691160084) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 8707745986390446866446) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006739467) (lf 3359035) (lf 7674728322658879438870) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 9371900838335818137628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 8855301946572114755638) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974385) (lf 1130512370469748792) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 3277175) (lf 9003056033251550101540) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 9298077834343338311710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843415) (lf 139654889193596) (lf 1843415) (lf 1843415)) (node (lf 139104664576181) (lf 1099009161364930670) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551422750854) (lf 7895981166252251250712) (lf 9076861034940148318264) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 1736788) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17114587351) (lf 1130533258238197772) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513900345000124) (lf 8707800026287440527368) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1297089473536049180) (lf 100066027552796) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4362543153) (lf 9371756733043346669614) (lf 4362543153) (lf 4362543153)) (node (lf 15503777959) (lf 1130533258909286422) (lf 15503777959) (lf 15503777959)) (node (lf 3178765) (lf 6493992585651732906004) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 8560027921910960783380) (lf 155653)) (node (lf 1315079681447600132) (lf 117658213859356) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 869299194305118384) (lf 8855256906177794457646) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131957033582820) (lf 1130494776941264932) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624270987) (lf 3375425) (lf 9076680872263355498518) (lf 13624270987)) (node (lf 26941189316623) (lf 9298239962830412316700) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 8855355989767643299894) (lf 130305886822541) (lf 130305886822541)) (node (lf 70926084202601) (lf 1130534360702631992) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 15944596496403) (lf 3375485) (lf 9076590809066900946982) (lf 15944596496403)) (node (lf 134702322573477) (lf 131951999451166) (lf 134702322573477) (lf 134702322573477)) (node (lf 1745049) (lf 9372026969911710318676) (lf 1745049) (lf 1745049)) (node (lf 16443547829) (lf 1130538762775740532) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677910025) (lf 95667712540696) (lf 8560181070686570725444) (lf 1677910025)) (node (lf 1548467) (lf 2080894) (lf 1548467) (lf 1548467)) (node (lf 8657838161) (lf 698139315632504846) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186634747998) (lf 8707908112678497615880) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1409392645) (lf 3178785) (lf 8560172037099036901396) (lf 1409392645)) (node (lf 1324114369164140550) (lf 7822203199355556839452) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 125358554259588) (lf 116559910174766) (lf 125358554259588) (lf 125358554259588)) (node (lf 110016824881924623227781164) (lf 1098968479434702884) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10537246853) (lf 3391829) (lf 9445804904922567524374) (lf 10537246853)) (node (lf 131403384938639) (lf 6715389548831227346974) (lf 131403384938639) (lf 131403384938639)) (node (lf 16175079633) (lf 116561118134336) (lf 16175079633) (lf 16175079633)) (node (lf 111225898279995991998988336) (lf 1098986071620747332) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 86321931657349) (lf 85772107743256) (lf 7305793455477668479024) (lf 86321931657349)) (node (lf 31339772698647) (lf 1409068) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056413) (lf 1130485978969063432) (lf 2056413) (lf 2056413)) (node (lf 17114783959) (lf 8781316786604770230280) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393353) (lf 7822284261949826400280) (lf 9445777908613570691140) (lf 12416393353)) (node (lf 4362575925) (lf 7084360466799689891884) (lf 4362575925) (lf 4362575925)) (node (lf 133056612319460) (lf 1130531059349127182) (lf 133056612319460) (lf 133056612319460)) (node (lf 70927023611969) (lf 8707691942095406694412) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 8707908119275567382548) (lf 13221798021)) (node (lf 15772016811) (lf 100066027552796) (lf 15772016811) (lf 15772016811)) (node (lf 7047094341) (lf 7527136372163099492404) (lf 7047094341) (lf 7047094341)) (node (lf 9298240007368016167116) (lf 1062940781927301158) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671480971) (lf 3514795) (lf 9445525689442251440164) (lf 10671480971)) (node (lf 106114751783085) (lf 6715425577628246376478) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416787) (lf 9372026958916594040896) (lf 16443416787) (lf 16443416787)) (node (lf 132507057660081) (lf 1130538759688732742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 47830836387863) (lf 6420178589958019465240) (lf 8781695110963702595632) (lf 47830836387863)) (node (lf 105015642742935) (lf 112162266251316) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820749) (lf 1130531058946473992) (lf 6241820749) (lf 6241820749)) (node (lf 16577798329) (lf 7674638242969750470664) (lf 16577798329) (lf 16577798329))) (node (node (lf 121506572181645) (lf 138548666662936) (lf 8781713137456840015942) (lf 121506572181645)) (node (lf 12684992669) (lf 8265006130714777223212) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 936833944576983060) (lf 16443613413) (lf 16443613413)) (node (lf 17249050865) (lf 7674584203072756809742) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10134610055) (lf 3473717) (lf 7674638250666331865110) (lf 10134610055)) (node (lf 130303739125901) (lf 9298077833243826683932) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 9371900851529957670964) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735783) (lf 1062946279485440048) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96766553849992) (lf 3285391) (lf 8707755005684329529380) (lf 96766553849992)) (node (lf 12282388627) (lf 105563719991326) (lf 12282388627) (lf 12282388627)) (node (lf 16577650899) (lf 9372081008709192351820) (lf 16577650899) (lf 16577650899)) (node (lf 16309182643) (lf 1099005862830047336) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834823) (lf 105563317338136) (lf 8707755016679445807160) (lf 100615582834823)) (node (lf 1405158271937314840) (lf 139650191573046) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 9298167940976408625308) (lf 747682759690207244) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056427) (lf 9002893888271801679880) (lf 2056427) (lf 2056427))) (node (node (lf 4362330141) (lf 7526983236581629083676) (lf 9445804950002544263272) (lf 4362330141)) (node (lf 12953575583) (lf 9371900847131911159852) (lf 12953575583) (lf 12953575583)) (node (lf 7986798631) (lf 1130500273559961622) (lf 7986798631) (lf 7986798631)) (node (lf 3260675) (lf 8781695092272004923406) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3326223) (lf 7231916391796985692180) (lf 1106053)) (node (lf 99517413499013) (lf 6641602571436743295004) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231119024) (lf 105564793733166) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906726091) (lf 1130504672546062372) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143932939) (lf 3547567) (lf 8707754997987748134934) (lf 42333143932939)) (node (lf 34637770711055) (lf 95668115193886) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 131953610063926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 70926084202545) (lf 1153022670079524920) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 46731190542357) (lf 3473789) (lf 8707755006783841157158) (lf 46731190542357)) (node (lf 101716973625493) (lf 8855392005370522796062) (lf 101716973625493) (lf 101716973625493)) (node (lf 761939) (lf 9372081014206750490710) (lf 761939) (lf 761939)) (node (lf 139104664330421) (lf 6493893499862860808200) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825410069) (lf 9371729699350954491928) (lf 9076689904751377694788) (lf 3825410069)) (node (lf 1564851) (lf 139653010145376) (lf 1564851) (lf 1564851)) (node (lf 15101305041) (lf 747682759824424974) (lf 15101305041) (lf 15101305041)) (node (lf 115457101795695841518534718) (lf 8781713103371979554824) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3326241) (lf 9076680871163843870740) (lf 4630683653)) (node (lf 127005875298439) (lf 9371729701549977747484) (lf 127005875298439) (lf 127005875298439)) (node (lf 1468229559387742214) (lf 139649654702126) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 139104127639757) (lf 1153059504323035172) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758603405) (lf 3539285) (lf 7305658340891777351716) (lf 13758603405)) (node (lf 8781505959783715651726) (lf 7822194193255813709854) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309199059) (lf 139650862661696) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107185) (lf 1153029267149291588) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136316053) (lf 6715317487938654404632) (lf 8781532981377116962864) (lf 117110136316053)) (node (lf 65424633258023) (lf 139649520484396) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056415) (lf 1130494775062216712) (lf 2056415) (lf 2056415)) (node (lf 16577650871) (lf 7231799291609604079624) (lf 16577650871) (lf 16577650871))) (node (node (lf 253979) (lf 9298023787849274884120) (lf 9445804930211334963268) (lf 253979)) (node (lf 4094074909) (lf 7896017206044386557996) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 1130538755930636302) (lf 7047258181) (lf 7047258181)) (node (lf 70926084087873) (lf 8707908114877520871436) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 9445804903823055896596) (lf 2617319431)) (node (lf 59926672416805) (lf 9371765730346996776988) (lf 59926672416805) (lf 59926672416805)) (node (lf 1477237857080344584) (lf 8855301945472603127860) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 9298226494919463764140) (lf 1130537658029604902) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745353871) (lf 3228003) (lf 8560118002699601379364) (lf 11745353871)) (node (lf 132504104607919) (lf 7822230222052832739358) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443482325) (lf 131955086458956) (lf 16443482325) (lf 16443482325)) (node (lf 9445818464107210014928) (lf 1130531063778312272) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 47832447049751) (lf 7526983234382605828120) (lf 9076861030542101807152) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 123157382692916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 1130534357481406472) (lf 6241755165) (lf 6241755165)) (node (lf 2007273) (lf 9445525674049088651272) (lf 2007273) (lf 2007273))) (node (node (lf 990895282651873420) (lf 8855401009271242670104) (lf 8707908152260916215888) (lf 990895282651873420)) (node (lf 1564735) (lf 7896125292435443646508) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 1130531059751780372) (lf 16443547813) (lf 16443547813)) (node (lf 141304224686273) (lf 6789194530728616263694) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 7231952421693516349462) (lf 13355901063)) (node (lf 103915728511117) (lf 123155772080156) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114897932) (lf 9298239976024551850036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452463) (lf 1098975076504469552) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114361021612168) (lf 3482023) (lf 8560226089090658467876) (lf 114361021612168)) (node (lf 1482805) (lf 8855301933377975222302) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 139652204838996) (lf 14430036119) (lf 14430036119)) (node (lf 13724936101522781798484) (lf 1153059508886437992) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 118208171532423) (lf 138548666662936) (lf 8707800052675719594040) (lf 118208171532423)) (node (lf 106115288719513) (lf 131954281152576) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338079) (lf 1130511268005314572) (lf 6510338079) (lf 6510338079)) (node (lf 114852675792889672658288700) (lf 8560181037701221892104) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6510092319) (lf 8264852999531353325596) (lf 9076897092324469669996) (lf 6510092319)) (node (lf 17114325175) (lf 9298239971626505338924) (lf 17114325175) (lf 17114325175)) (node (lf 15638257863) (lf 891797948437413910) (lf 15638257863) (lf 15638257863)) (node (lf 3514795) (lf 6051207677487115059220) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 8781442893991406600212) (lf 1204359)) (node (lf 98967590576260) (lf 94568469331996) (lf 98967590576260) (lf 98967590576260)) (node (lf 55531042086981) (lf 9298023799943902789678) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772246187) (lf 1130512369127571492) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797112474035109892) (lf 3457353) (lf 8707800033984021921814) (lf 9887797112474035109892)) (node (lf 91277957943850287122169870) (lf 112160789856286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223437) (lf 8855401025763917086774) (lf 6510223437) (lf 6510223437)) (node (lf 62129722695729) (lf 936856485035114564) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 83418980840616371656237074) (lf 3383707) (lf 9445804913718660546598) (lf 83418980840616371656237074)) (node (lf 6936804533563976614036) (lf 9371909846634584522782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778315) (lf 9372081028500401651824) (lf 778315) (lf 778315)) (node (lf 69826975162455) (lf 6051198663690790535176) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 101715094462613) (lf 7896017195049270280216) (lf 8781587035567761784900) (lf 101715094462613)) (node (lf 1466539) (lf 6641611587432091074604) (lf 1466539) (lf 1466539)) (node (lf 876647) (lf 1130504671069667342) (lf 876647) (lf 876647)) (node (lf 9445881521099197104318) (lf 6789140486433576091660) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 9076689878363098628116) (lf 10000343173)) (node (lf 126456052375686) (lf 98966515908636) (lf 126456052375686) (lf 126456052375686)) (node (lf 126458200121478) (lf 8855401021365870575662) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507057823917) (lf 882796796832153638) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552966797) (lf 3490135) (lf 6789194542823244169252) (lf 112711552966797)) (node (lf 35737416622125) (lf 9371720695450234617886) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 9371900858127027437632) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363537) (lf 1044943975603830854) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6641530511650192507012) (lf 7822122132363240767512) (lf 8707755012281399296048) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 1425454) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056395) (lf 1130504670667014152) (lf 2056395) (lf 2056395)) (node (lf 17249001717) (lf 8707538817509052563464) (lf 17249001717) (lf 17249001717))) (node (node (lf 1269907) (lf 7896125281440327368728) (lf 9002947965552190685254) (lf 1269907)) (node (lf 8389107741) (lf 9371756731943835041836) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 1130493676355878932) (lf 7315693605) (lf 7315693605)) (node (lf 141304359002337) (lf 9445795892225754628108) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 6789140491931134230550) (lf 4764852231)) (node (lf 90673421184014633310388236) (lf 7896071240443822080028) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128656552321162) (lf 8855355988668131672116) (lf 128656552321162) (lf 128656552321162)) (node (lf 69826572574767) (lf 882802294390292528) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14026924173) (lf 3211625) (lf 7305793448880598712356) (lf 14026924173)) (node (lf 16174686381) (lf 9371756724247253647390) (lf 16174686381) (lf 16174686381)) (node (lf 16443416725) (lf 8855392030659290234956) (lf 16443416725) (lf 16443416725)) (node (lf 9445818464106941382832) (lf 1130534362313244752) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84023517546408279848181778) (lf 8264852997332330070040) (lf 7674728341350577111096) (lf 84023517546408279848181778)) (node (lf 35737953558581) (lf 105565330604086) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 1153006725885853704) (lf 16980386013) (lf 16980386013)) (node (lf 2105529) (lf 8560117987306438590472) (lf 2105529) (lf 2105529))) (node (node (lf 105014031999119) (lf 9372026936926361485336) (lf 9445777915210640457808) (lf 105014031999119)) (node (lf 8523358271) (lf 116559775957036) (lf 8523358271) (lf 8523358271)) (node (lf 7449944167) (lf 1130534358286712852) (lf 7449944167) (lf 7449944167)) (node (lf 17248821441) (lf 9445525677347623534606) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10268778631) (lf 3178809) (lf 8781478923887937257494) (lf 10268778631)) (node (lf 130303739076749) (lf 7896161312436369653788) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 105565330604086) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788374702) (lf 882806692436803640) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3422740499) (lf 3162487) (lf 9076734923155465437220) (lf 3422740499)) (node (lf 64325255864357) (lf 7822338308443889827870) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101255893) (lf 131956428636256) (lf 15101255893) (lf 15101255893)) (node (lf 16443662549) (lf 1108015261108060268) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026205551489900690) (lf 7527046284777389129752) (lf 8781695115361749106744) (lf 7896026205551489900690)) (node (lf 12953526453) (lf 117661435084876) (lf 12953526453) (lf 12953526453)) (node (lf 15101321431) (lf 1044920335097200652) (lf 15101321431) (lf 15101321431)) (node (lf 139104664527037) (lf 9076689871766028861448) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6510092313) (lf 94568469331996) (lf 6510092313) (lf 6510092313)) (node (lf 9371810785588483047582) (lf 98967723868206) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040911015) (lf 1044920335768289302) (lf 16040911015) (lf 16040911015)) (node (lf 3227913) (lf 8559964871516177481748) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 872488965) (lf 3440925) (lf 8560117993903508357140) (lf 872488965)) (node (lf 1026919682631049348) (lf 9371720694350722990108) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840311429) (lf 7896125293534955274286) (lf 125907840311429) (lf 125907840311429)) (node (lf 68727060930605) (lf 1130531060825522212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11610988683) (lf 3490125) (lf 8781695096670051434518) (lf 11610988683)) (node (lf 97318524477583) (lf 138549069316126) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271053890756684) (lf 7896125303430559924288) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 70926084153425) (lf 1062957274601717828) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 99516071190675) (lf 3506559) (lf 8560118009296671146032) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 95669054717996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608356753915930) (lf 1130481580922486792) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 7305577260705321746440) (lf 17114783987) (lf 17114783987))) (node (node (lf 12416393367) (lf 8855256894083166552088) (lf 8707908145663846449220) (lf 12416393367)) (node (lf 2056363) (lf 7895990184446622285868) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 1130512367651176462) (lf 1990885) (lf 1990885)) (node (lf 70927023841377) (lf 8560027917512914272268) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 8781587009179482718228) (lf 11074117765)) (node (lf 11745468587) (lf 9297969746852769595420) (lf 11745468587) (lf 11745468587)) (node (lf 4765294601) (lf 9372080992216517935150) (lf 4765294601) (lf 4765294601)) (node (lf 139104127590605) (lf 936839992360697894) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961448981879698046982) (lf 3375457) (lf 8560081973902582349860) (lf 9961448981879698046982)) (node (lf 1369129474381430828) (lf 7822203200455068467230) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12544308438262509879364) (lf 8855446067257749012544) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507057856721) (lf 1071965573368102982) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7822230220957683957892) (lf 9297861658262689251352) (lf 8707800048277673082928) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 138550143057966) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 1130512367248523272) (lf 6510321749) (lf 6510321749)) (node (lf 17249001705) (lf 7674584199774221926408) (lf 17249001705) (lf 17249001705))) (node (node (lf 4093878285) (lf 116558433779736) (lf 8781695123058330501190) (lf 4093878285)) (node (lf 16980123837) (lf 7527136367765052981292) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 882790749048438804) (lf 15906709733) (lf 15906709733)) (node (lf 17249067201) (lf 6493992582353198022670) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 8560027923010472411158) (lf 9597689991)) (node (lf 97318390292645) (lf 9371810766343270563868) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 131953475846196) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584177088541573166) (lf 936845489918836784) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 11879424137) (lf 3195245) (lf 9002893903664964468772) (lf 11879424137)) (node (lf 3691421747) (lf 8855256897381701435422) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 9298122895628379537484) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 1062977065811017832) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 94568200896536) (lf 9076680890955053170744) (lf 100615582834835)) (node (lf 1405158271937331252) (lf 117659958689846) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14832803997) (lf 1130484879725854732) (lf 14832803997) (lf 14832803997)) (node (lf 1040507) (lf 7674728314962298044424) (lf 1040507) (lf 1040507))) (node (node (lf 999903581552459926) (lf 6420178592157042720796) (lf 9445804936808404729936) (lf 999903581552459926)) (node (lf 8523341871) (lf 138550008840236) (lf 8523341871) (lf 8523341871)) (node (lf 7986864231) (lf 1153059503249293332) (lf 7986864231) (lf 7986864231)) (node (lf 3187075) (lf 8560181040999756775438) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597722763) (lf 3391803) (lf 8560172038198548529174) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 8855401011470265925660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 9298023804341949300790) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946281) (lf 1130517868027969592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 3342711) (lf 9076843009546522525732) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 9371864810638310735902) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101255833) (lf 8855401042256591503444) (lf 15101255833) (lf 15101255833)) (node (lf 16980549861) (lf 1130537662861443182) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 8855211858086892765208) (lf 9445795916415010439224) (lf 1253401)) (node (lf 499755) (lf 1753174) (lf 499755) (lf 499755)) (node (lf 14967038111) (lf 1071941932861472780) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513899808129212) (lf 8781587002582412951560) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1297089473536049176) (lf 105563585773596) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 70922862534705) (lf 7084369475098456277038) (lf 70922862534705) (lf 70922862534705)) (node (lf 1908841) (lf 1130534358420930582) (lf 1908841) (lf 1908841)) (node (lf 3195149) (lf 6789140490831622602772) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155655) (lf 3211535) (lf 7231871355800711905300) (lf 155655)) (node (lf 1315106069726666756) (lf 131951865233436) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 9445602264933595545776) (lf 9297978763947629002798) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925227) (lf 792723704772952100) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3408193) (lf 9445615753738217619478) (lf 13624500363)) (node (lf 61026184060967) (lf 9372026939125384740892) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 9371864823832450269238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913489) (lf 1098979474550980664) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29138736029715) (lf 3391869) (lf 9445525690541763067942) (lf 29138736029715)) (node (lf 134702322573461) (lf 138549069316126) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843353) (lf 9372081013107238862932) (lf 1843353) (lf 1843353)) (node (lf 16443416757) (lf 1153059509691744372) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825410071) (lf 7895990173451506008088) (lf 8707755023276515573828) (lf 3825410071)) (node (lf 1548459) (lf 131955623329876) (lf 1548459) (lf 1548459)) (node (lf 12987084341976450695248) (lf 698140415144149006) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 115457138711704186634747966) (lf 8781695088973470040072) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2483134469) (lf 3211553) (lf 8707745989688981749780) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 7895990175650529263644) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276964839556) (lf 117659421818926) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 139104396091627) (lf 1130537657895387172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11610988677) (lf 3424597) (lf 6494001601647080685604) (lf 11610988677)) (node (lf 7010555477762724118670) (lf 7084324430306089467934) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131956429430988) (lf 117660629778496) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107241) (lf 1130537660042870852) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339658901) (lf 6346382606463792283672) (lf 7674728336952530599984) (lf 99516339658901)) (node (lf 65424767508519) (lf 116559775957036) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810587) (lf 738675560167014408) (lf 1810587) (lf 1810587)) (node (lf 17114783927) (lf 9445399573259522048008) (lf 17114783927) (lf 17114783927))) (node (node (lf 828746454143238280) (lf 7896071238244798824472) (lf 8781713136357328388164) (lf 828746454143238280)) (node (lf 4362575917) (lf 7527082324569524437036) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 1062934733740933134) (lf 1876069) (lf 1876069)) (node (lf 70926889525345) (lf 9445561705045130936332) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1105927) (lf 3375405) (lf 8781695095570539806740) (lf 1105927)) (node (lf 1053937981860438154) (lf 7822239228152575868956) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436383241) (lf 105565196386356) (lf 5436383241) (lf 5436383241)) (node (lf 9298240007368016167084) (lf 1130533259983028262) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222795) (lf 3539297) (lf 7231952429390097743908) (lf 11745222795)) (node (lf 11879702701) (lf 7084360459103108497438) (lf 11879702701) (lf 11879702701)) (node (lf 14295916693) (lf 9372081002112122585152) (lf 14295916693) (lf 14295916693)) (node (lf 141303419314353) (lf 1153030366660919366) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 47832447000599) (lf 6641539518842936737816) (lf 9076843016143592292400) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 1474612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 1062934733338279944) (lf 8389369941) (lf 8389369941)) (node (lf 2023609) (lf 8560081958509419560968) (lf 2023609) (lf 2023609))) (node (node (lf 846763051944411276) (lf 139648178307096) (lf 9076861042636729712710) (lf 846763051944411276)) (node (lf 16980091053) (lf 8855301941074556616748) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 936830094608564244) (lf 15906676933) (lf 15906676933)) (node (lf 17249050849) (lf 8560027918612425900046) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3506485) (lf 8560081966206000955414) (lf 11208351879)) (node (lf 103915728511141) (lf 9371864809538799108124) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551661581) (lf 8855401024664405458996) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192058031) (lf 1130533260654116912) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114358739894408) (lf 3342703) (lf 9002902910864219226148) (lf 114358739894408)) (node (lf 16308953267) (lf 7822284265248361283614) (lf 16308953267) (lf 16308953267)) (node (lf 14430134423) (lf 117661971955796) (lf 14430134423) (lf 14430134423)) (node (lf 9224480056519836713138) (lf 1130537662458789992) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488019) (lf 1245208) (lf 8781541992974418231352) (lf 100615985488019)) (node (lf 106115288719541) (lf 112163071557696) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 792718755963994124) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 9076680864566774104072) (lf 2072701) (lf 2072701))) (node (node (lf 6509813789) (lf 86871887822876) (lf 9445840978799563292776) (lf 6509813789)) (node (lf 17114341567) (lf 8855401020266358947884) (lf 17114341567) (lf 17114341567)) (node (lf 6912794663) (lf 1130504671606538262) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 9445777878926756741134) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 7305703368091958116372) (lf 1138821)) (node (lf 125906229502117) (lf 6715389547731715719196) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620096901296) (lf 7822284274044454305838) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906726059) (lf 882795697320525860) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217674757) (lf 3227975) (lf 8781541974282720559126) (lf 42334217674757)) (node (lf 61026049777679) (lf 98966650126366) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 138550679928886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 1153059505665212472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801155093) (lf 3506557) (lf 8707800042780114944038) (lf 46732801155093)) (node (lf 134702591025317) (lf 9298113863140357341214) (lf 134702591025317) (lf 134702591025317)) (node (lf 761931) (lf 9298240000213807661152) (lf 761931) (lf 761931)) (node (lf 9298262528114529304756) (lf 7231763262812585050120) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 31337759285257) (lf 6715425574329711493144) (lf 9445624786226239815748) (lf 31337759285257)) (node (lf 1564843) (lf 138554572243056) (lf 1564843) (lf 1564843)) (node (lf 17248821469) (lf 1130494775464869902) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099734106334) (lf 9076861008551869251592) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 7674737328758622568468) (lf 4630814725)) (node (lf 100067236438150) (lf 6715425576528734748700) (lf 100067236438150) (lf 100067236438150)) (node (lf 15436792007) (lf 7896161322331974303790) (lf 15436792007) (lf 15436792007)) (node (lf 139104127639725) (lf 792724804284579878) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13758734477) (lf 3359063) (lf 7674593222366639472676) (lf 13758734477)) (node (lf 8781505959783715618958) (lf 7895981169550786134046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 7896161332227578953792) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363561) (lf 1153059506470518852) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99516339626117) (lf 7084252369413516525592) (lf 9445615768031868780592) (lf 99516339626117)) (node (lf 65424633159703) (lf 98967723868206) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 792718755695558664) (lf 1826971) (lf 1826971)) (node (lf 140204310421687) (lf 7305586267904576503816) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 221195) (lf 9371810764144247308312) (lf 8560226107782356140102) (lf 221195)) (node (lf 8389107765) (lf 8264952087519248678956) (lf 8389107765) (lf 8389107765)) (node (lf 7047258149) (lf 1153059502846640142) (lf 7047258149) (lf 7047258149)) (node (lf 14167680482238421401664) (lf 9445777877827245113356) (lf 14167680482238421401664) (lf 14167680482238421401664)))) (node (node (node (lf 4764803079) (lf 3522861) (lf 9076897043945958047764) (lf 4764803079)) (node (lf 59926672416781) (lf 7527136358968959959068) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 9371810779537410097204) (lf 1663051) (lf 1663051)) (node (lf 9298240007367613317292) (lf 1130538757541249062) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 783713206178758790) (lf 3260771) (lf 8707691955289546227748) (lf 783713206178758790)) (node (lf 16174686383) (lf 7896017198347805163550) (lf 16174686383) (lf 16174686383)) (node (lf 14832803989) (lf 138552156323916) (lf 14832803989) (lf 14832803989)) (node (lf 9445818464107210014896) (lf 1062963871671484496) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 47832446984199) (lf 86871619387416) (lf 9445795912016963928112) (lf 47832446984199)) (node (lf 9076653869361651826838) (lf 131953475846196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 1130537656016338952) (lf 8389369885) (lf 8389369885)) (node (lf 16443580601) (lf 7231952413996934955016) (lf 16443580601) (lf 16443580601))) (node (node (lf 8117414155484147122316) (lf 9298122867041077215256) (lf 8781695128555888640080) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 8265060173910305767468) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 1062934734143586324) (lf 15369543845) (lf 15369543845)) (node (lf 141304224555201) (lf 7231916388498450808846) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13356032135) (lf 3473719) (lf 7305739397988488773654) (lf 13356032135)) (node (lf 130304812916909) (lf 131951865233436) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082885) (lf 9372026952319524274228) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788374758) (lf 1107982275759226928) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 114361021595784) (lf 3178869) (lf 8707800041680603316260) (lf 114361021595784)) (node (lf 29140480991253) (lf 9298023791147809767454) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650839) (lf 131955757547606) (lf 16577650839) (lf 16577650839)) (node (lf 13724936101522781798452) (lf 1071986464089030764) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 118209782210711) (lf 139648178307096) (lf 8781587028970692018232) (lf 118209782210711)) (node (lf 12953526455) (lf 138551351017536) (lf 12953526455) (lf 12953526455)) (node (lf 8523604055) (lf 891797947766325260) (lf 8523604055) (lf 8523604055)) (node (lf 114852675792889672121417788) (lf 8707754990291166740488) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4362313753) (lf 8855148809891132719132) (lf 9445840980998586548332) (lf 4362313753)) (node (lf 12819226783) (lf 9372026947921477763116) (lf 12819226783) (lf 12819226783)) (node (lf 15638257831) (lf 1130512368188047382) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 6789077440436839301140) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3326231) (lf 7231952420594004721684) (lf 1204363)) (node (lf 125356406571173) (lf 7822194192156302082076) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734412128261) (lf 9371810776238875213870) (lf 46734412128261) (lf 46734412128261)) (node (lf 9224444023324234301610) (lf 936838892849070116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797121270128132100) (lf 3375437) (lf 8781587010278994346006) (lf 9887797121270128132100)) (node (lf 97318524510375) (lf 1294366) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965261) (lf 9372026953419035902006) (lf 7583965261) (lf 7583965261)) (node (lf 70926084186193) (lf 1130517868833275972) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 83418980840614172431630340) (lf 3408255) (lf 7231952435987167510576) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 9298239963929923944478) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778267) (lf 129752774959212) (lf 778267) (lf 778267)) (node (lf 69826975031351) (lf 6493920521460625080328) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10268893333) (lf 8855247886883911794712) (lf 9002947964452679057476) (lf 10268893333)) (node (lf 1466523) (lf 6715398563727063498796) (lf 1466523) (lf 1466523)) (node (lf 1594336947366314084) (lf 882790748645785614) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 9408965512754617893054) (lf 7231862344203410636812) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 9445624759837960749076) (lf 11074084997)) (node (lf 1035927981531652230) (lf 7822230220953321111580) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 126458200121478) (lf 9298122879135705120814) (lf 126458200121478) (lf 126458200121478)) (node (lf 139104396091597) (lf 1130511269750145062) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 7231916400593078714404) (lf 7527046286980775231620)) (node (lf 62125695688749) (lf 6715398556030482104350) (lf 62125695688749) (lf 62125695688749)) (node (lf 1089988771796639890) (lf 8855401031261475225664) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419363505) (lf 1130531063107223622) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7822122132367603810436) (lf 7895909108658213191704) (lf 8781541988576371720240) (lf 7822122132367603810436)) (node (lf 135802102669491) (lf 116559910174766) (lf 135802102669491) (lf 135802102669491)) (node (lf 1663131) (lf 882790748243132424) (lf 1663131) (lf 1663131)) (node (lf 16577896681) (lf 8781325793804024987656) (lf 16577896681) (lf 16577896681))) (node (node (lf 1269899) (lf 8855355973274968883224) (lf 9076734941847163109446) (lf 1269899)) (node (lf 12953559221) (lf 7084369473998944649260) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 1130494775867523092) (lf 7852564549) (lf 7852564549)) (node (lf 141304359002305) (lf 6051198666989325418510) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2617434119) (lf 3178801) (lf 7231862349700968775702) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 8265006121918684200988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 9298077846437966217268) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 1130511270421233712) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879440521) (lf 3228009) (lf 7674728330355460833316) (lf 11879440521)) (node (lf 16174817457) (lf 7084369466302363254814) (lf 16174817457) (lf 16174817457)) (node (lf 121510330671253) (lf 9298113888429124780108) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818463007429755056) (lf 1098992668690514000) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84023517546404981246148614) (lf 8855148807692109463576) (lf 8560172056890246201400) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 112162400469046) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101304989) (lf 1153059502443986952) (lf 15101304989) (lf 15101304989)) (node (lf 1908921) (lf 8707691939896383438856) (lf 1908921) (lf 1908921))) (node (node (lf 122606218043535) (lf 9372080980121890029592) (lf 8781713142954398154832) (lf 122606218043535)) (node (lf 4228309039) (lf 117659287601196) (lf 4228309039) (lf 4228309039)) (node (lf 7986815079) (lf 1098963531162615828) (lf 7986815079) (lf 7986815079)) (node (lf 141303419248833) (lf 7305793436785970806798) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10268778629) (lf 3211577) (lf 9445561710542689075222) (lf 10268778629)) (node (lf 6936768500368374268044) (lf 8855392004271011168284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 7822284278442500816950) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144046262788341934) (lf 1130511270958104632) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10134659219) (lf 3211639) (lf 9445669804630327558180) (lf 10134659219)) (node (lf 64325255864341) (lf 7896125284738862252062) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761493) (lf 138554572243056) (lf 1761493) (lf 1761493)) (node (lf 16443662517) (lf 1130538762238869612) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026202252887867526) (lf 94568200896536) (lf 9445777902016500924472) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 138552156323916) (lf 12416622745) (lf 12416622745)) (node (lf 17114603743) (lf 1130531059214909452) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131228) (lf 9445624753240890982408) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1297071879068287000) (lf 95667980976156) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1581121) (lf 7896017207143898185774) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 1130531059885998102) (lf 16577781959) (lf 16577781959)) (node (lf 3260681) (lf 8707538824106122330132) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1409359877) (lf 3473693) (lf 8707691946493453205524) (lf 1409359877)) (node (lf 1368103) (lf 7084333436405832597532) (lf 1368103) (lf 1368103)) (node (lf 125358554316997) (lf 8855355985369596788782) (lf 125358554316997) (lf 125358554316997)) (node (lf 62129722466349) (lf 1062939682415673380) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758472331) (lf 3539277) (lf 9445777883324803252246) (lf 13758472331)) (node (lf 131403519221927) (lf 139648580960286) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353741) (lf 8855355995265201438784) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084153393) (lf 1130533261996294212) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 99516339626131) (lf 3539327) (lf 8707691961886615994416) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 98967589650476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827037) (lf 698139315229851656) (lf 1827037) (lf 1827037)) (node (lf 16577880279) (lf 7674512142180183867400) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094446217) (lf 9297978751853001097240) (lf 8781695121958818873412) (lf 101715094446217)) (node (lf 2056347) (lf 8855220876281263800364) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 936833944174329870) (lf 1925351) (lf 1925351)) (node (lf 70927023841345) (lf 6789194529629104635916) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221601413) (lf 3227943) (lf 9002947938064399990804) (lf 13221601413)) (node (lf 11611234443) (lf 9371756723147742019612) (lf 11611234443) (lf 11611234443)) (node (lf 7047094343) (lf 7527091336166825705524) (lf 7047094343) (lf 7047094343)) (node (lf 139104127590573) (lf 1130517866820010022) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1215988393071165446) (lf 3408225) (lf 8707655926492527198244) (lf 1215988393071165446)) (node (lf 1369155862660497452) (lf 8855220868584682405918) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12544200348022960848916) (lf 9298167925027583557696) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507057856689) (lf 1130534361642156102) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7822230220957885309060) (lf 9371648634557661675544) (lf 8781587024572645507120) (lf 7822230220957885309060)) (node (lf 135802102669463) (lf 139649654702126) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 936833943771676680) (lf 6510321741) (lf 6510321741)) (node (lf 2105591) (lf 6789194527430081380360) (lf 2105591) (lf 2105591))) (node (node (lf 6241361933) (lf 117657945423896) (lf 9003056051943247773766) (lf 6241361933)) (node (lf 12685058221) (lf 105564659515436) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 1130511268542185492) (lf 16443580645) (lf 16443580645)) (node (lf 141304358904033) (lf 6789140487533087719438) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 10134560903) (lf 3375413) (lf 9002749780780306956310) (lf 10134560903)) (node (lf 97318390292621) (lf 112160655638556) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 139650057355316) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584177088541540398) (lf 1130517867491098672) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 14026907785) (lf 3244397) (lf 9076680879959936892964) (lf 14026907785)) (node (lf 12282405043) (lf 9297978755151535980574) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 9371909871923351961676) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 1130533264412213352) (lf 16443662515) (lf 16443662515))) (node (node (lf 87421443301511) (lf 95667712540696) (lf 9445615772429915291704) (lf 87421443301511)) (node (lf 11511056563710617616408) (lf 123157516910646) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16980353229) (lf 698140415009931276) (lf 16980353229) (lf 16980353229)) (node (lf 2072827) (lf 8560172030501967134728) (lf 2072827) (lf 2072827))) (node (node (lf 999903581552459918) (lf 6641539521041959993372) (lf 8781713156148537688168) (lf 999903581552459918)) (node (lf 8523341855) (lf 139649520484396) (lf 8523341855) (lf 8523341855)) (node (lf 7449927751) (lf 738675561106538518) (lf 7449927751) (lf 7449927751)) (node (lf 3195139) (lf 8707754993589701623822) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11476770955) (lf 3506491) (lf 8707745990788493377558) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 9298122869240100470812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 112162400469046) (lf 130306155323533) (lf 130306155323533)) (node (lf 70926084202605) (lf 1130531062167699512) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14161207443) (lf 3449251) (lf 9076861023945032040484) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 116558836432926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761433) (lf 9298122900026426048596) (lf 1761433) (lf 1761433)) (node (lf 16980549845) (lf 1130538762373087342) (lf 16980549845) (lf 16980549845))) (node (node (lf 1677910037) (lf 9371720692151699734552) (lf 9445804923614265196600) (lf 1677910037)) (node (lf 417835) (lf 1835104) (lf 417835) (lf 417835)) (node (lf 17114587295) (lf 1098963530625744908) (lf 17114587295) (lf 17114587295)) (node (lf 9335178535360133824700) (lf 9002947931467330224136) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1297089473536032792) (lf 112160655638556) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8657575993) (lf 7527091332868290822190) (lf 8657575993) (lf 8657575993)) (node (lf 1621357445551800420) (lf 1107970730551590934) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3244301) (lf 7231862348601457147924) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155659) (lf 3244303) (lf 9002758786880050085908) (lf 155659)) (node (lf 1315106070263537668) (lf 138548935098396) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1153027620231151800) (lf 9371765740242601426990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 1130500274499485732) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 7674737329858134196246) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 9372080982320913285148) (lf 61026184060943) (lf 61026184060943)) (node (lf 8117504253868195217548) (lf 116560447045686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913457) (lf 1130537659237564472) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004465171) (lf 3416479) (lf 9445561719338782097446) (lf 29139004465171)) (node (lf 103916265447589) (lf 139648580960286) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159665344664) (lf 9298239994716249522262) (lf 123159665344664) (lf 123159665344664)) (node (lf 139104664461525) (lf 1153059509825962102) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759301641) (lf 8855220865286147522584) (lf 8781541999571487998020) (lf 31337759301641)) (node (lf 1548443) (lf 131955757547606) (lf 1548443) (lf 1548443)) (node (lf 15101321425) (lf 1130485979371716622) (lf 15101321425) (lf 15101321425)) (node (lf 115457138711704186634616894) (lf 9076842994153359736840) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630618117) (lf 3244321) (lf 8781532965983954173972) (lf 4630618117)) (node (lf 100617059360903) (lf 8855220867485170778140) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 131953073193006) (lf 1630279) (lf 1630279)) (node (lf 132507057873101) (lf 1130538757407031332) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758472325) (lf 3473749) (lf 6789149506826970382372) (lf 13758472325)) (node (lf 8781505959783715651750) (lf 7527046288075924013086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 131954281152576) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363565) (lf 1107993270875504708) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117108525703317) (lf 6420169582758764707864) (lf 8560172052492199690288) (lf 117108525703317)) (node (lf 65424767508503) (lf 131952938975276) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 1130493675550572552) (lf 1827027) (lf 1827027)) (node (lf 16577781975) (lf 6493929528659879837704) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 8265006119719660945432) (lf 9076861041537218084932) (lf 1269787)) (node (lf 8389140541) (lf 98967589650476) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 1071941932995690510) (lf 7315726437) (lf 7315726437)) (node (lf 70926889525313) (lf 8707745985290935238668) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 9445777882225291624468) (lf 1006706695)) (node (lf 1417261) (lf 7896026204447548293148) (lf 1417261) (lf 1417261)) (node (lf 7046995977) (lf 7822284277342989189172) (lf 7046995977) (lf 7046995977)) (node (lf 8855504637150434525356) (lf 1071947981182058534) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671480967) (lf 3162467) (lf 7305739405685070168100) (lf 10671480967)) (node (lf 132503030849709) (lf 7527082316872943042590) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112149942421) (lf 116561923440716) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506789224625) (lf 1153059506604736582) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 30238650327059) (lf 6715326495137909162008) (lf 9445777897618454413360) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 116560312827956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 1130533257969762312) (lf 6241820701) (lf 6241820701)) (node (lf 17248985321) (lf 8707655911099364409352) (lf 17248985321) (lf 17248985321))) (node (node (lf 990878240020267148) (lf 7896161310237346398232) (lf 9445795924111591833670) (lf 990878240020267148)) (node (lf 16980091037) (lf 9371810775139363586092) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 1130517865612050452) (lf 15906676901) (lf 15906676901)) (node (lf 17249050817) (lf 9002749776382260445198) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355835527) (lf 3522869) (lf 8781442895090918227990) (lf 13355835527)) (node (lf 97318390243469) (lf 116558702215196) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 9298122882434240004148) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203907735727) (lf 1071953478740197424) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 936845489046913160) (lf 3375473) (lf 9076689887159191650340) (lf 936845489046913160)) (node (lf 16308920467) (lf 7896071241543333707806) (lf 16308920467) (lf 16308920467)) (node (lf 14967038151) (lf 131955623329876) (lf 14967038151) (lf 14967038151)) (node (lf 2007157) (lf 1130538761970434152) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 123155503644696) (lf 9445624779629170049080) (lf 118208171532435)) (node (lf 101717107974297) (lf 1572928) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338135) (lf 1130500272888872972) (lf 6510338135) (lf 6510338135)) (node (lf 70926889558125) (lf 9445615746041636225032) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 4362330137) (lf 7822131141761518780444) (lf 9076870070726705397868) (lf 4362330137)) (node (lf 12819292335) (lf 9298122878036193493036) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 882790749182656534) (lf 16040927463) (lf 16040927463)) (node (lf 3449251) (lf 9076861011850404134926) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 7674638249566820237332) (lf 1204357)) (node (lf 125905692565637) (lf 7084324429206577840156) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 1130511269615927332) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217805837) (lf 3260743) (lf 9445624760937472376854) (lf 42334217805837)) (node (lf 91276186993368266130636814) (lf 100066161770526) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898083468) (lf 139650191573046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 70926084186217) (lf 891820488761327684) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46732801187861) (lf 3539325) (lf 8707908129171172032550) (lf 46732801187861)) (node (lf 134702591025301) (lf 8855401012569777553438) (lf 134702591025301) (lf 134702591025301)) (node (lf 761883) (lf 9372026976508780085344) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 8559928836122088685576) (lf 2023543) (lf 2023543))) (node (node (lf 3825410057) (lf 7084360455804573614104) (lf 8560226106682844512324) (lf 3825410057)) (node (lf 1564827) (lf 139654083887216) (lf 1564827) (lf 1564827)) (node (lf 17248821457) (lf 792718756098211854) (lf 17248821457) (lf 17248821457)) (node (lf 9445881521099734106302) (lf 9445795890026731372552) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 78582687194285503361908741) (lf 3195173) (lf 8560181044298291658772) (lf 78582687194285503361908741)) (node (lf 126456052433063) (lf 7084360458003596869660) (lf 126456052433063) (lf 126456052433063)) (node (lf 14362927238) (lf 8855392014166615818286) (lf 14362927238) (lf 14362927238)) (node (lf 139104396091621) (lf 1130500274633703462) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95118293049477) (lf 3408215) (lf 8560036937906308562980) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 8855211861385427648542) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 8855392024062220468288) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074449) (lf 936857584546742342) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117108525670533) (lf 7526974227183351070744) (lf 7674737344151785357360) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 100067235512366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 1130500272620437512) (lf 2056403) (lf 2056403)) (node (lf 140204310323383) (lf 7674521149379438624776) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286299) (lf 112160387203096) (lf 8707800060372300988486) (lf 1286299)) (node (lf 4094009373) (lf 8855247897879028072492) (lf 4094009373) (lf 4094009373)) (node (lf 7852630117) (lf 698140415546802196) (lf 7852630117) (lf 7852630117)) (node (lf 17249067261) (lf 8781713105571002810380) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 9445831925420820168724) (lf 1543626759)) (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 7822338320538517733428) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 1153059504457252902) (lf 1957999) (lf 1957999))) (node (node (lf 9597722761) (lf 3342691) (lf 8781478931584518651940) (lf 9597722761)) (node (lf 12953460909) (lf 8855247890182446678046) (lf 12953460909) (lf 12953460909)) (node (lf 16443416773) (lf 139651667968076) (lf 16443416773) (lf 16443416773)) (node (lf 8892402629997261095088) (lf 1130533262801600592) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 84022336846697872777953286) (lf 7822131139562495524888) (lf 9445804919216218685488) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 138550545711156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1107970729612066824) (lf 15101305045) (lf 15101305045)) (node (lf 2007225) (lf 7305739390291907379208) (lf 2007225) (lf 2007225))) (node (node (lf 1302559) (lf 9371909843336049639448) (lf 9003056057440805912656) (lf 1302559)) (node (lf 4362592303) (lf 9298077842039919706156) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041038983332) (lf 1130533258775068692) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17248952545) (lf 7305703364793423233038) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1122313) (lf 3506487) (lf 7674674279463350894614) (lf 1122313)) (node (lf 130304007577741) (lf 138548935098396) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 9372080995515052818484) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372026984762366017710) (lf 1153018272033013808) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 3195253) (lf 8781587017975575740452) (lf 1204243)) (node (lf 64324987412517) (lf 9371810767442782191646) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 138552827412566) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724904574675183108148) (lf 1099008061853302892) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6715326495144419672198) (lf 6715389545532692463640) (lf 9445669815625443835960) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 139650862661696) (lf 12416639129) (lf 12416639129)) (node (lf 6376054815) (lf 1130512367516958732) (lf 6376054815) (lf 6376054815)) (node (lf 114852565098911132447113276) (lf 8781541966586139164680) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6509797401) (lf 9297870667660967264284) (lf 6509797401) (lf 6509797401)) (node (lf 17114325167) (lf 9372080991117006307372) (lf 17114325167) (lf 17114325167)) (node (lf 16577847527) (lf 936833944711200790) (lf 16577847527) (lf 16577847527)) (node (lf 3178761) (lf 7305586274501646270484) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 80273610948740) (lf 3375389) (lf 7305739396888977145876) (lf 80273610948740)) (node (lf 125355869642884) (lf 7895981168451274506268) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377247941) (lf 112161863598126) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941613) (lf 1130517866685792292) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121271134789636) (lf 3391821) (lf 9445669796933746163734) (lf 9887797121271134789636)) (node (lf 97318524510351) (lf 117658348077086) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 112163071557696) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084186161) (lf 1044942876092203076) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 83418980840616371656237060) (lf 3441023) (lf 7305739412282139934768) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 9372026940224896368670) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 680011) (lf 698134917183275016) (lf 680011) (lf 680011)) (node (lf 13798732086116386390070) (lf 6789068426640514777096) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 101715094462601) (lf 7084369463003828371480) (lf 9076734940747651481668) (lf 101715094462601)) (node (lf 2056371) (lf 7527055302971760164908) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 1130511268139532302) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 7305649320498383061004) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 8560226080294565445652) (lf 13221568645)) (node (lf 1400875) (lf 7896017197248293535772) (lf 1400875) (lf 1400875)) (node (lf 5436399685) (lf 9298239972726016966702) (lf 5436399685) (lf 5436399685)) (node (lf 139104396091565) (lf 891803996086911014) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 3391835) (lf 7305703376888051138596) (lf 1171471)) (node (lf 62126769446959) (lf 7527055295275178770462) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 9298122889031309770816) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 1062958374113345606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822230220957885309074) (lf 8264843990133075312664) (lf 9445624775231123537968) (lf 7822230220957885309074)) (node (lf 105015777091735) (lf 117659421818926) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956932425629850) (lf 1130511267736879112) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023669) (lf 6493992579054663139336) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 9298077831044803428376) (lf 9445669823322025230406) (lf 1286173)) (node (lf 12953559213) (lf 100067101294636) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 792718756500865044) (lf 7852564517) (lf 7852564517)) (node (lf 17249067249) (lf 6051207674188580175886) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4764917767) (lf 3211569) (lf 7305649325995941199894) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 8855301932278463594524) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921925) (lf 9371864822732938641460) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332567834670) (lf 891809493645049904) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14026924169) (lf 3260777) (lf 8560172045895129923620) (lf 14026924169)) (node (lf 1080969475564880044) (lf 7527091324072197799966) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134704470204565) (lf 9371900864724097204300) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 1130537660848177232) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546408279848181766) (lf 9297870665461944008728) (lf 8707746009480191049784) (lf 84023517546408279848181766)) (node (lf 35737953558553) (lf 1490998) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832804045) (lf 698136016963354636) (lf 14832804045) (lf 14832804045)) (node (lf 1153056760913526968) (lf 8781478916191355863048) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 855771350710796430) (lf 86871887822876) (lf 9076861048134287851600) (lf 855771350710796430)) (node (lf 8523341879) (lf 123156845821996) (lf 8523341879) (lf 8523341879)) (node (lf 7047274567) (lf 1130537656821645332) (lf 7047274567) (lf 7047274567)) (node (lf 9482770506746634698944) (lf 8560172033800502018062) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 83572078723204) (lf 3277113) (lf 7305793441184017317910) (lf 83572078723204)) (node (lf 8707709976289488486564) (lf 9298113862040845713436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 7896071254737473241142) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 891813891691561016) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013707411) (lf 3252619) (lf 8707908128071660404772) (lf 12013707411)) (node (lf 64324987297813) (lf 8855355976573503766558) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150809) (lf 139654083887216) (lf 14430150809) (lf 14430150809)) (node (lf 139104664576213) (lf 1153059509154873452) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551489900678) (lf 7822194189957278826520) (lf 8781713129760258621496) (lf 7896026205551489900678)) (node (lf 12953526425) (lf 139651667968076) (lf 12953526425) (lf 12953526425)) (node (lf 15101321375) (lf 1062934733606715404) (lf 15101321375) (lf 15101321375)) (node (lf 9445872513900345131196) (lf 8560226073697495678984) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1297089471254331416) (lf 98966515908636) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8657575999) (lf 8855247898978539700270) (lf 8657575999) (lf 8657575999)) (node (lf 16577781927) (lf 1062934734277804054) (lf 16577781927) (lf 16577781927)) (node (lf 3293449) (lf 6125057704176870785044) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 2483101701) (lf 3490077) (lf 7305793440084505690132) (lf 2483101701)) (node (lf 1324087980348203014) (lf 7527055294175667142684) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 116561924366468) (lf 9298077843139431333934) (lf 116561924366468) (lf 116561924366468)) (node (lf 68726792233005) (lf 1130533259848810532) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049483) (lf 3342673) (lf 9076861016248450646038) (lf 95118293049483)) (node (lf 131403384971407) (lf 6420241643651337650206) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101206733) (lf 9298077853035035983936) (lf 15101206733) (lf 15101206733)) (node (lf 62129454063665) (lf 1071964473856475204) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108525670547) (lf 3342721) (lf 8781478938181588418608) (lf 117108525670547)) (node (lf 1499191) (lf 105564659515436) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 1130484879457419272) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 8559955857719852957704) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876937) (lf 7527136356769936703512) (lf 9003056050843736145988) (lf 10268876937)) (node (lf 9224227824150015983770) (lf 9297942734051098345516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 1130517865209397262) (lf 1990887) (lf 1990887)) (node (lf 70927023743073) (lf 8560081960708442816524) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074183301) (lf 3260711) (lf 9076734914359372414996) (lf 11074183301)) (node (lf 15772000427) (lf 7084369465202851627036) (lf 15772000427) (lf 15772000427)) (node (lf 5436399625) (lf 100067638165556) (lf 5436399625) (lf 5436399625)) (node (lf 130307497500845) (lf 1044926383417786406) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1215997189164187654) (lf 3473761) (lf 9002803831672416895012) (lf 1215997189164187654)) (node (lf 1369155863667154990) (lf 9297942726354516951070) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12544308438262509879316) (lf 9371954901322555981888) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419347153) (lf 1098987171132375110) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1237015) (lf 86871619387416) (lf 9445669811227397324848) (lf 1237015)) (node (lf 100617327796375) (lf 100067638165556) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 1130517864806744072) (lf 8389402717) (lf 8389402717)) (node (lf 17249001657) (lf 7231916385199915925512) (lf 17249001657) (lf 17249001657))) (node (node (lf 85837127663780156267462668) (lf 123155503644696) (lf 9076843028238220197958) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 7822284272944942678060) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 891797948303196180) (lf 15638241477) (lf 15638241477)) (node (lf 141304358904001) (lf 7231862345302922264590) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 6494001593950499291158) (lf 11208302727)) (node (lf 130304007577771) (lf 7822338307344378200092) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 7896161325630509187124) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735787) (lf 1044931880975925296) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14027202701) (lf 3162479) (lf 7674737337554715590692) (lf 14027202701)) (node (lf 12148170899) (lf 9371765731446508404766) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 9298239989218691383372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880275) (lf 1071984265065775208) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985504407) (lf 98966247473176) (lf 7674737348549831868472) (lf 100615985504407)) (node (lf 1405154423445291032) (lf 131953610063926) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14832738461) (lf 738675560435449868) (lf 14832738461) (lf 14832738461)) (node (lf 2089211) (lf 8707745983091911983112) (lf 2089211) (lf 2089211))) (node (node (lf 8191210140077751713934) (lf 6715326497336932417564) (lf 9076861061328427384936) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 7896161321232462676012) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 1130494776001740822) (lf 7449927719) (lf 7449927719)) (node (lf 3219847) (lf 8781587005880947834894) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624254603) (lf 3522875) (lf 8781532967083465801750) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 9371909845535072895004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 7822338321638029361206) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946257) (lf 1062950677531951160) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 9445795905419894161444) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 117658348077086) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843413) (lf 9371909876321398472788) (lf 1843413) (lf 1843413)) (node (lf 16980549813) (lf 1153052356893474926) (lf 16980549813) (lf 16980549813))) (node (node (lf 13745439023113) (lf 7084333434206809341976) (lf 9445840952411284226104) (lf 13745439023113)) (node (lf 94905178124558540946620442) (lf 1966192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1144037465621446814) (lf 1153006726154289164) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2089087) (lf 9076734907762302648328) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 1277980) (lf 1351717) (lf 1351717)) (node (lf 8657575985) (lf 100067235512366) (lf 8657575985) (lf 8657575985)) (node (lf 16175145191) (lf 1130538756467507222) (lf 16175145191) (lf 16175145191)) (node (lf 3260685) (lf 7305649324896429572116) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p34572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c0e3534f8b3219c29a6c221057e4a869508838a6970f7c1a283830805204647f8810a6930c8c111533789a2134c99b90d4a68f1d443a0874b21ea43cc87887810dae1c5a9a2c28516794d0e3038620a68303c40aa533f8bd620da99ec29b24d94cee199839ea67316ec240c03d09061082239c48108e614da937c5e924dd0a5e14b825f0102091299bc5b521e14cd638d85a2a6671a9492f5331910223ea464c9011192165232bc7810cad4cbe47786eca65b0ff487a532b80964ade2f192b6a6531824323525f8c1219c20c9c19324bd4c9e35285e70ce14c963aa90c8a6470fe41b053218bc60cb4111531f8082108a98ec5e504454c6e2f69272a63317b411953178032008400e900121aa134498ac5bf08454c4e1418220a6230a74936530f853a08c2986c3f1261715f40ed53098dae1c6297bd2f710854c1e19182f5250e4b9a135c00b0b92133c211425d84d609741cf530589a60c3c09c53038a521212980c28504414bfe036924aa5fb061486452fb8b92133c94b52f9865a4b9a97bc88111b217f23fbc8b90fed4bd60cc92f380ba01da1a6c5f500c210ca1a5c34b07160d320a8c04f03a20542978c283044202ec977c83d100f23dc40352ed801e002c0b752eb801605c2974c06504614b9e2ec805504454b9607881810646088c971c155107e4b864718812a5bf019c218431d8e461c940b94319863a0e0c18c523580da48d296ec4e908594b6e1d383a3074a2ec296cc7a90f462e420bbc5230a3a0fac3c8417382ee004c0b952d78e4a49c296ac03b04254b4e07a81328c9b005405092088c9319342cc8648a5a31f242c852cf87120e043d98792a59b242c424c8eb10912136445884ca59708e414944c78b9a086a19cc4c70a6d07761c383810aee077219ac339066a0e7a964c3e907da08d2963c949128a0d4c4a352c581ea05c295ec5970b3219ba8fec2930eb647f2423d2bd108d4b0e012824f04094b0607a8138a57f1b84174513da27644f433d9138a57b241c48a52178362485c29b491d823e4af243fc91d06fe222c43f48fd865e21ae48b88fd10d54af62ad91f0839706bc0e544ab89561b9295dc90111dd4ae611e8016a56f0c9411152b58842003422952b3870e0e6413a52b18be6168a957c6750fdd4ab607e84e509694aae2f9805f04614aa603b92a780b603a2952c4c1252d20be41789010fe14a8e47b8858a54323fc42a529f889210f469d529d9d0e0bc46eb529b89764a6648488a591fa229294bc03708454a562d187610dbe14da949c3cf08011da61d38768a52306e449847698eb21da27f6c1890306063c7f6528f9b9206240be8d4100ba37ca6d7cdaf1a4205f468e4daf8312060c6d746db8ec21b6a946c7fd10611b6e36d8536a5170bc42d692898052081a943c35f107223fc439470b8e161de2942c0f50269480e2be83f10f2534461f492029a1f0f943af871b0f761e42383c7070dee168a65ec3b10c3e1db20edc1b103b511ae2ba8cbc88cf119c286846a9a1b14ec2c24cbf8eba156437e877c91d3152430c88e8997b1d7c3e0877b87ca1e4a36cc6d9197e32ec3cc8cbc8db31b64687879d1a191b663d087a71a2110362ae877a827b1d743bc877b0db2170c2d14137826e003c09e440b881a0e0420552838082107a3efc7f10fbb00243ef87dca503183c22944ef80d613ba93fc75f0e361e4429386e4a4fb47dc45d52238586488a277c4ef0bea10d293dc5bf083949e62e08602a4ef16b410252758bf208c2939c33b046549c61f59228a4df13a4219526d8bda08c2935c2e5073d49a62ab848aa4cf0b741a35265808204e2931d25710e9498600a8170a4bf03d40ba47958ebe1e5292ec8e310ed496e0218016901b240440648df91fe237a6d3cda91b4e14da92cc5cd0086108292bc901105d4956275842ea4a717ac218483789d610ca3f2c7e5106d021e0da8086a4a317e4153524f8b8e191a926c6090cd9492e2fc8430a49303d40b7524787860722922c12f023e005a0e4c55b0391490e2af81caa45b06bc91652418bf208d291fc3b908111ff647b87fca47b0eec204522b835e48aa407c8e3101d237647b88dc90cf154424347ed8fda219a91dc55324730f0491bc75d0ef548d62fc8232915b244c4565233903222f2918c907108d48be48288bc916722b448989029163230c45947e78fce22c2437c8b3118621ba913c1af244d48b62af922b8772072a8f9c55f23e5489e2b09226a4531d7c3c75227878e072a473c9110c121912351c8e70d45218643088fd121124462cb85990cd9239e488891311cd48461d79210a44b47dc4815223876e100a910c37123e9487e1c982aea43b08ec13d521b8eba0f14320877ca40b0f349024819920e206290cd20d0801485e07e81da90bf241c42f5215894e137a909c61b04a948462a6861b0ed9483e16e823b077a0e7a906c9051109482e1df812523e148260e581c7077e04e2903c29306fa0cba902c2db065d480e0d8815f03b548062e48422a3ff20b433ac8ff107119ce339859d0ce9231e48e840111131fb444447db8fb6231c2ca51fd8f122464428c8eb10a1213e489884ea3f703d400b51f983620772474c6a30eda23a4482c907120947de4898910a3eb0ed420151f3835e02cc1e181ca8fd71fac40f41c9835e049c0e451f1835e07228f7c44f0909) (ReplayFast.packedGroup 6 0x23c40cf81f9087243542689283252e17149c0905921da4bec87893370bae4e1c85688d921921d4c3a290f521e61d9c26e832d0dae205438c80ef11ea499448082eb265d23660fc85d708724354268928311e24bec87892970b8a4e1c856819f27024164876933700660c8c47988431072220447f88d910e617f41af868f05d643d409c873d01de4cc48795381806601749c0538791e24e160cf8033268d4e0607a9285002e02ac2af845109154cde47881f90b4a16ac99b532d8372024a987c8f103f2437c21c90d525f643c49879381215a40042eb938320b203c499688158dae13741968814a70700dc97a538191e24c3c02f90df03f2068c9aec43900ee00dc86a530fa19240040fc90df0bae23c421c90d525f643c418c82f526ba066482c80f1266243cc987930721594c3e478819920b2385402f85f7261e03547e18f3b26ff0744564530fa19242e41fc930f16814cc636b832709ba20560aa8719266220529aed001219223c40fc90df0872435497d90f105ea0c644af534780be01da987c73d08153cee96481d6845f17dc117464d8abe1932478cf3b03f2110486f88f1008a012c02490ad20b243be2fc883691e33cec0fc844721aa110486f88f121724d1c2688041084616942cb85c50b9243b4878842d09b613a427590f320b217549ae86d70e3223e4471883f11ae4b9c2fe90ad0cf601b498790eea68f3cec0fc844121be4d1c9b4c4eb267d4d1e79d9001003a07e422090df20b203c40bf934709b613a4879935d02aa204c471883f25ce4bfc856534783f23cec22090df25ba43cc9a3806d215a23bc97c534783f23cec220842f21bd4b762fa92dc9147241c45144d58db614dc07e84b48673135419c532d8e8a43ca98bc74921e14b962fc843291e717649a442978c1a0a5a478cf3b03f223c498b87530e8a1d3c97290f521e643c434e85d50b521b5c2fe88d111fe20e4479932d268e10cc26d84eb0e3241649aec31f065a48d485653478bf217c4856930121dd4c5e4788f3b21924c5c27484eb09fa43cc82c8187064e258497f935ca62f432479d818f11e23cec9a3931720014c960358432a62f43240fc9325219207e415885fb20b2111c86a9317086617d42fc85f121e60d2c85690ef064e4c1c34390f116be1d2436953578be210ca9a3c8f11e7607e422390d509a20104211859708594cfe035842ea65b07e40368067215a4b4c7e1532580d610cc2e885f90be20fe485690ef00960a14343934ca62f07e4036826b215a4c1c87852e5809601248569059067648d2969c5d926254abe03f8536a1d7019c21a48f19e7607e422090de83f307e43aa90ea833b06749ab48efa55e01c2472c06b267d2386262853691b70154972488f8bd623320fcc1f921d617ac44788cd80c210c2447c88f215a43240fc90eb1e76233403590590646061c46d90f300964adc41c88ff10e60d843a8932c91b71d0487548cd83f2494c875488fa1d607e443bc5eb0f1f01b4218471787f60d820fcd0eb03f24c92337c6b10c0507e60fc866f1e76017c856805d20b20c8c86f85e5008a43ac3a0874b21e643c426e86d70e3223e4471888f085519be0fc80450016437c875843b21aa1d543a0874b0b7e4dd421190c921e643c480083190a0613d40c682f50852264c85684dd00d2416232cc2830bca196447088e511ee2204446883d101610ac112814b0181196630386810cb110a60c682f5250d0d7648088da83f343ac3aa90c921be43ac3a087510e9643cc87885e10dae1e3c79d81f921724de4800831905ea21d486a842911da23fc479835d0bda179c85690ef064a4d1a1aec74b21e20bd486f874121e617843a8835d215a0164192874121e61d2c87886d70b6a10a447888ed11c623fc466883f11e6165411293470e2e181414090ef0efe1ac4337435da1ea43cc988823321de49c43c08c5c83f343ac3a590f10ea243d43a090f307f607e485685ed06b907e61fd86d70bc2016419292b71076210c41c8901110223fc47788fb104621cc38b871906b60d8426d84dd05d60bd40bd9059200203d40199369258a4b4c09c81cf036e12dc375879b03f10d76875874121e61d2c87886d7046208cc9bc831f20020bd41ae842921aa21d601b85bf252e140c03b44298b6a12e4377435da1d61d2c878937920020bd4140874121e61b5c2f088f111da23bc47188ff120220244798875268e1c641ae90ef09b61374214817b0546416403b8fc3001e03040e781708f1f43c487a90f3219243ac026843b262e43549ba90010632063417a887721724a1c3c790aca50f0c9494392b68f1f43d487990eb1c2e4c4493690ef05321e043c78b5090ef06341fd836310ee238c3fa8070a6fb02fc401c8ff10054dee12685b108ca4d0a971c04d02fe03c497141d5a6f6075429b52a1a5420af29bdc5e5263a088418f828102de005406652e3865a1374971931ca64720e447f887326454de60cf9356a6ef1964421888111c94dd62df931ea6e71ef49b8c5750b21001e003814ea63f134498f4879922621e41bf536f9026238c3fa536da55e087a9b5c3e50f7e10229b4c5a50b6a4cde99b929721a94d9e4408814a6cb16ec30486a50c8d4d8e2d08670a6c312e45a3535f86464c729aec72b06954d6e0c88076a6b3031400b5357806601da9aac17d20014d4e0c59000a6a3)) (q (ReplayFast.packedGroup 6 0x202c44f4829877247c240ac3e303ad17861f481d680470b7c07f400980123f0402b802325ce435c7df905503a2178405e8a948bc3068c0cf92e721ae05ec06d874b21ae1d0482a8fbf009e1782404d0c7086e43122f0d0d70ea2102c87484371ffa437485490db01e2178440a4023801200c47e0805700463edc40490f9248520260bd806111fe4b947e28fb9033e068c97d8fb51f7a4c1c7e341f7984a052c5ff4023833e008a05ec05f0bda238a011c009006243e403992fb1f82015c97381a30632432c82d81d12006076400481d70a4e0e2c07f80310a06107c04e8016801305ec7e080570012067c011922325a63efa011d2e720aa013c7ff84371f2a3ff403c80230372074405e880510121fec4148093092607da7ffc04f21a63e5c7ff802708c201e40e88093260a1fe282ad057086e4152982c803017941767f5905305ea417297ec57703b13ffe7cb81b91ffd4bc6078802300f21f72977c4d724014b9e030842ea5a7018447f4009806e002487cc5bf0a06108a872c57d03bd00267e0805721ca018402f8009248543960bd8fc100ae03a48728fc524863edc0cf81a325f64b947da8fbd1f8e4c1c7dc50e59f82015c217819f03464bec86583190012416c0e892d32007400c21e8fff25ce4392801d0f920064b9e17a8ac8a5a7075c14c83e904590a5601b9297083e165c118823305320a541a482e3002e4b3e2288086a58738447098536a0b7416c21e90568013068c865819f02f64b0c21e805320b63e6c8579003064603c40e880790046053c9708008a58705ec82b90e1219642ac0cf92fb1ffe4c1c87252ab83a2414a952c5bb250f1a943014fc180ba4a1c97a8033006e003c0cc817102ea0fa47e091f8a1d30c647ff90c7216e43a487283fb05ea2d027e0c5270a3a15dc283874b09b13efe7e084371f7d4a1e97a8057006e017421790d7a1ae438422190d2a4f3014405e8807107a088c86a85d921c149ce02892d2a4ab176411050cba19610f486352439f8a10f47e05241a16e10f485d52239f8a110c7df521b80a20a0c11092ef0181435e21e843721ad484e2e28420a423179c35686030f722442904c7d10815481604c80168fab1f54205520385ea264287ac3e921e715dc8fc50f18fa6102a79dc5830ea243a20fec0790372008c04981fd10521ffa65ec555077e072a4d3c555038d254e2ba87b90aa2164249bc0bf25de0882489c5f30461241e4d3895303c624da480c93903e226a247fc5eb086502e605c87dc91f3016c218465980a2196247bc05125e123a63ac88e891d706bc90448e383623cea467c04b250d232e1d892128cdf179c3374429809610a2461c68126f523060259312917301649af48b78eb232f2385c75d0e151dbe3ac876e837f06a40df48b586a648123c2c75b0f091e2e3ad878a8f0f1d6c3c347838eb61e0a445c75924211dae3ac876a8edb1d643b647898eb61e22438c88b10e1208644588209153230c460489b918622a2440c8c3113520ae440882a90172204405489191722242400c8b9100100be475802e913323ac44c489391d6224a3f1c9070fc50dfe483837e912f241c44b451b9226146a434c91310d121ee47188f89053238c414482791ee209a3fdc9010ff51f6647f87d88b2b233c2ca47e99196165228dc8b50a351f8e45b851a86ff21ec1bf402f8fd200ba004c7e300111f863f080088fb31f6400450ed835e4d4286fc5f10859435602c931c89571d8425550c98b664b0a85cc575259d10363ae840ca15b0f84911477b8ebe1dea82cc06924e520de0358836a00317b493c40ff836603fa372c7610dc91e363af878c8f231d7c3c847938ebe1e4a0e2c1af0389071e0d781c6839b06bc0e646158ec618523bcc75d0ef11dde3ae87768eeb1d743ba41d9836207620efc1b103bd075e0d881d68efb1d743be4fc380d24c6a7ccc065267923c63af920290e701b492048438aba486a1b0c47b084107e607a82792589015e421836121be23c402b805d26ba07e2421c057033223c2409c159002d0d86478805704ff017492a42798186005a0eac279070a09fa02bc1d511e20d8402f905900ae492c86f41d591e20d8402f924b03a90d8682c90ad06c223c402a81d500c2204c478819d26a9204e478805503aa2164879832d034607e42ec92e7108620fc44088e311f6204c439815501de03c48008033260a4c24878487391e2018441cc4db085d0d8682c90ad21920c8c0fc92e7107223fc439805503aa23c442c834b25fa0d847cc819f20020ff4983931721e93e6685690c90646258270bc7dd11a5385603088d98be210c242cc4e906990c26304864283ab23640bd90df11e207e470a92ab0872435401b81d521724e0c03b80db20b2004c0be900109a2499420f81350612490a0ead2ab0e8a43cc3a990f511e207e486f843921aa00dc997933111b205ec2eb8e171c2a1a742fe88d111aa23fc47b883910b24be41109059050601747e180cf1f320ffc160824d21da171495284230842132423881d489031714240520f87ce483a955c8d921be07e4864843921aa4d4c4788037219205ec2688423083e17149c092aaa66323640bd81f921be23c4856805f26b921f601b8076903f207c1bf88c310f94aae0c29058853b0a74955532f91e207e42d485ab21e24bec86a530f9102210a46cd30f21be) (ReplayFast.packedGroup 6 0x7f682e81fd238a018486941fda0ba00c44199179034607f42f29347222107f682e8031106645e40d181fd2296033c03b92f51fce017c84f81d124364442869c031106645e4853c1a300ed417682e909f1f6207f48a590a723ae035c7f3807903a2434c030805f238a444486ec5e511ed434e85391d7106645e40d180d71fce417484f8fb103fa452c0ce8077209200d414a90fca14f07f4248883322f2068c85380372551429e7d8905d213e469c0138461214e3f9c03c804f21a6018421b91c4a1a7417484f8fb1106645e40d181fd2296067403b9049006a03c487e82490fb21fe404a50a7906645e40d1905d213e07f402d819d00ee412401a817d21a643f282ecfb12706469c013805d106645e40fe914b033a4bd4824803521fa075412485b9240620c43fe905d23ae035c7f380790372024282ec49108c2122459048339066444485391df21ba179482e50dda1f24372901c0250492081287cc5a5240643f42db85b921f1480e85391df03fa452c4199111006a43ec10c909f05d60c8c863883f0ea2483a86ed0a723be07f48a588332222437484f8323218e20ec41f925724ba490c87e80350b8208643a882eb240647b2921d0a723be490c8d392fb26ea47ac82482f52511490e85391df005a081c17992418e9647aa86ed0a723be07f48a588332222066447291c500b243747f393131076495c9c191a721f643f4015802d2092081c01980f505d60bcc09c84d323d500ae01582f1040d43ee01a92f4a1bb429c8ef88e5238a4e0c8d380d7086e475a863c0552691429e0fe914b106644442ec90dd238a018486390fb0bfa234433a90a700aa09fc84f50fb8b5616a487cd1a725f647aa853c5d904420a1485350dd9066444421e91d700b217640fe914b01ae03747f38fb100f2202a419c83323be43e402f93792092490486e90fb00ee165c2fc8503252e471421c91a6a4830bd417891eb21fa00d4911c5cb043143ee02f823304620f9c0fe914b1066477c87c835121ba4bd41a4838307f2100c5a050dd806e43ea419c05f03fa452c77a8ef321ba17b49bc887521fa1d2c1199049234e16e401691eb063e0bdc10387511066483e8f6925d24070fec1ad50f9a1f2480c3a591dea40743e497d90fba34e017c21c90faa1f3017c1a890f926f20c6287dd24b238943e602f83511dea3bcc01a90dd23be43e48e280770a0610e48d385cd252d43e601a805f0bf248d497a823105ba0f9c1a450e98b2e10c2873c3bd2439438602e819700ed437601a805f20b5436e2e08216852b01e41248025009e03c40dc82950121001e02788031022001c05d50d38922469c0ff914b1f620754244824908c225ca868c2f12516433e9318362a197014414185d92699431e34390a6a18b11ec8eb50b1a3ae469c2df8360a0b717b42e082330462086490782169f6b173410c47e1876e100c27bc38d04f50a563fe87e083fb03848eb81fd222203547f3805f20b6412406d8fb1052a469c22184371f6a477c8e287f924da239440182810183030484f429583fa444402f80d5006e21d49c1807723be068c21e8295238a13dc97250af8d8e180a855c5cd042d42a601a821283fb07f407091d6a14f23648f3505d911e47120fed05b209241748ef875123da416c82480d51fce036c7d885830eaa45e40c583fd03fa115423085e1234d417621e8443238a469c030803725f64e0c03b91eb213e05ec0d1930722f1416e019819f20b647140308076a0b703848eb843d086e477c9ba91a6a0af203c419505586a20d2c1918b5a891f04941df855f23e112262448521091d414e15185f30469400e151891291c30fa41a444cd899a23820a7c0f10302053a7ffc6f10b45098e1b5840280fb098c306807c9ff703d49324ff785ba0c4a46bc5f7046121ee38c887b11ad12ae17284aa9fd7090c2d14fc781fe005a7e2c1d109ba2bfa7e0c1992589135e26b84249f7f16743214fbd8c2201f603e82448183013c0604fb988ae146a7dbc3e3081103060e880c09f6b00ac03c846126593e6e2a987749f2b17143214f3b870a072a4b3c33302e923ce02a88f2913f0fc42be91f890fb15442424121824203fa404c4d1084502f63a290c0801302f4004805710121d5405e805700123f047db880925a63efc9ba8fb525f63f1c7de83191e75202692192230937018443e40bd80123f0424d805f25ca227c02b805f00ee00dc82a80bd03a225343aa81851011227e24d805f25ca002402b887d21ad19661c0834e8937227c3aa849a8bc300dc2df84208937002444f92e71f82015c2f09053214e202486392ab009e00dc2df9375252e10847fd845502fa259c07490b309020a0c86686590d32433c24d85e70b06180c35690d092cf3fec06d8f9321da4a422f0c89f25ce00247e080571f36259c21b85e121524bec9ba81851f2917867cd83230bc23e6a79dc1812405259e79d818503a224fc97e89669f37015c82a92fb26ea3fac82e8319031626427cad0b10632480c7fb489fa5ce015c7ca8fc100123e6c44f90ca9f2f14a42c8489f80ae3f0482d8f9701b6227c03c905b03a249e41968fb9087a1d1487d4fb98e8a439a7cdcf9520b60c8c82d85e1830a07444b085e1127d3e5e02b92411f2e074490d4f978bb217948704f95a15610f4857489f9f3610f47cb480b850624da24dc0c10936))) (q (q (ReplayFast.packedGroup 6 0x475a3fac03b042d131e0fe8f8d031a007406f8fb10372490425c82f5022d0d8e150911103fa3e3438b9179209200747f38047031a01c43f786752626452c0a791df0b7e19bc060414f83fa3e347f390490e2e45e41509111008e00740c680710fde19d4111931322961fc492b928b21fa053c8d383630892475a1b1c5cd008607f47c6801d008e063403887f524ba1fc440687fb01be3ec40dc80790122024c123845506c610941a98ef4829f07f42238f8c81731fbc40886750fe20c8c078821f0172053a1b1c04306c6131a77ac4b7022d0d8e175836284070bc4101482f8bce180a38bd0490eaa477c38b8fe688ef173423b471783fa3e3400e8047018211048e285f1106e10b484f84db01e205fc03887ef102205422dac6af23ad139e2db82f700e220bc10342a189ce477c82e85b509ce477c0fe8f8d1fce3bd48a5804720b643f400f92910fe21fcc92b88270cb647ac150909f030e483c17582f12092134c9218136854307f47c6818f20b643f47f380c10be63bd48a584e723be483c178904901ea01a40fe8f8d003e011c94887f124ae196c8f587f524ba16d43a391ed0e2e0c7c11a924902ea0a8490dc57b23f1416e27391df20b640022dac4e723be416c2da91a70b7e03042f986028b6b05ec27391df20b607f47c68fe7008e0304010921b23d616d492a917924f243f403887f124ae081c17b81a1209149e62f985c106de0dd4119800b043149560fe8f8d00424a443f892570cb6400487e521b89ce477c82d921aa48706dc0e883f903e9486e06085f30b7a180a36ec6dd05d1483e0fe8f8d003e011c03887f124ae196c8f587f524ba1d1c8f683fb06c5001e0e88006a3f700f420f51e78b5a480a87cc5cd00861092869c07f2501416e0fe8ef50182139c8ef86af23ae49e40735057848a0e7a308c61104893bd606085f309ce477c98886b100da47143c7c1fd1f1a10ec921860289cf03042f981fd1f1a11043c791c4899314dc07c84b488ef010c21140c18182477c869909f08ee43f42d684c888ef07f47c690d3213e012482d8fb10182477c22491d70882471422391a700363bd477985cd24b2010c23684770846139c268904902fe01c421787ef0cea415a869c0c123be07f47c6844126d24712264d05b1f6207f47c6801b00921324858c18300e113260fe8f8d0182477c22391a70882471422491d720b63ec400d8ef51de61fc43f792570cea081c82b90b10992139c23684310b2e167495a44c988ee132420e92830b92412417b91eaa0af03048ef91e700da019c82b50b183fa3e3406091df088210bc8e25057a222415c7f344e789ce138429b505b8182477c0fe8f8d0892110422391d7238a469c01e847b0cba496420f85a50b2e172487e84b709a220dc8f5801f2092427c17b817f01e2045608a8206a0af0a3492a487789a24a0a419c06323f519462e6865c853316fc32e40c181820a648a591e703fa3e3477a8ef30ca24714026883308763ec48d3801b26ea412482b87f10fde495c33a85932222019443b90fd0492480c10185b705e2434a82bd375209207f47c68fb100363f0e0c4807090ef010c82d480b80824bba32ec03d06c1194698280c08b27177c98040c18532452c8f381fd1f1a3f9c143859322f2194433a88030cba44447e180c08ca3164c8bc887703fa3e3414c914b008e479c3f787f900e2415c7d880790ca2412490d817f238a427c2ee8fc310164442328d0571f6207f47c68651234e10ec85891c48ca321dc2df80410ca2108487e84550492025282bc83321f2471243bc1fd1f1a006400f801d21fa4124328c5c1061608622c9c1fd1f1a164c010801d2511164e9078fb103fa3e3414c914b23ce0a1c02392910fe21fbc92b867511be19748888833238a19442c986790d1640048f690fd0e8e196c8f5465d8bbe230232dc2f320ad194614c914b23ce0a1c0fe8f8d008e4a443f787f32546196c33a8651262621dc888465b87f20afa2c9c65b0b261972907c1fd1f1a0a648a591e7050e011c00d8079241e4a460fe8f8d00e2061c0c6909f209223949ba91c50876469a82bc5b7040d0a6614c90fd03fa3e349488fb10036415c3aa874b22f247ac17985b7040e20d43fb818f2611434e8f5874d22f10a6614c825b04ca17040fe8f8d0eaa45e43a891ed21a6469c021937524b208642119049081a133c0c6831707160b84914931b0b4617ac8e2843f23ae1b1c28192aaa637113c30a50d383fa3e34222843b21a54c5e2f586028533170410b82150016010c8d3931b222217b411882330eaa4c5c14c931d85ba0d2298dc5c1042e00fc021905d23ce177c82491a725223ec482b81fd1f1a063498487ef0cea431c84f931783fa3e3421d88e523894c260fe8f8d003601c2982c5eb25bd4a4606f929086bf498c1af505783fa3e34025804722223e647f34115a0ae0452955c96912d61e644b6483383fa3e34419843b007a469a948d1d70eaa4a44888927983fa3e34222843f234e471401e85bf084601b493c5291a2f2479c0fe8f8d0096177c0688fe7051a088441e8841100e1fdc05f800100e211140c69289a34e4dd4824527989ea23fa921c5bf234d486e0fe8f8d02fe239484f520fa6fa1fba87cc1fd1f1a42c647290b0a1a747148eb85eb215d42c60c1909ea0bb1d548bc483383fa3e3421f843b2161) (ReplayFast.packedGroup 6 0x496c2469435006a0e1c1cc827b0c0e1a04a198d171c8e358c11885ed0e1635caa19c24d286651062328bc8a867093469a94331c6608c42fc85ed1d1e110474b5433850a2c6a9bbc4e90691391e14285df00964ddc1104da79b4e50cc6bb4da78492093470e4d8b9b160a1c1418e469b1714d429685250a62362c1428da6a87f06d40d880cca87b38cc1418d94a87750ec231845f1ad150ee6b884651d2550e692b943791a617f2a1ac1b3036a005aa19c24b1abd1c2e0da81b324b635a401a84471a2d0c362ac83c10e15049e098812706f108561868214a863199421846278c4e18c42d1542f8f860f1c2b09419246e1bc4a14542d8ec6183c29b542ba44e00e49fc416b82ce05ac00b47e38ad21d6c0d485410fc550a631786250b45509e37c87090b4505b61f4857b02da076aa12c5670ad232e2a11c3e902be075a8d6c57b02c207621bdc57b02c2076a12cc3e902d2075a129c25906f6094a7bbd18f1eee10ec8d653298d524ca2a10c437088a3d3aa0fc55b0f8a1bf4a0c541d8b2e167432586cea8371514374876f25325052a0cc3c70ef1505e2718536a82b129c25f53bf8ac24efa9fcc56127f150261d282b32811504e2b083c70f861de2a08c561078e1f0c91b53ff8ac24ffa22bc51708ae12f2a07c6e7097d50361f782ad8e4615e43c842a9855a0e34154540b824e43b29f1c3bf27c522de29e932f116d502611c8254a80f199ca0154058aea1ee4a01c3ef0f2550062aa920aa7ff04949fc53fd8156489a9fdc5530aea1ecc2c853f9878e47c29fbc3c7244e11f420653f58156071a3eac2d50fa94f6e2a993daa7e70ddc9f8c7c7080d1ce63e083bb0aa61ce43bc53cb86ee4f2a9f7c3b506e2101a9f6c06504594fae15a82390c3a023c12a53e9a13207447f053ada75a24221eec3dd0ae21e229f3c3e50f6a101a9f2c3e10592100a9f1c12503894f8624b86a2a7bf171c10b53c587c24f129eec3af23d61ba4410890f27814f6e3e69236a7b315243b6534981f21b7e36f84b48dc30ad49a442e98dc20ba29b8c7c126e14f5e1b98406a7ab01a411653d38b8e08529e8c7250f214f3e3e892ee85db0bb40df451388d2144c2c253cd820207129e5c3b9080d4f2642493c2a45b172c2e3877c90cb02ac916485d87c20b2c204451985f2217443288791136146425f53c7892e16129e2c2c924414f0e11c82b504a94f0630f85490edd4efe1e39236a77b152445b53bb878e07229dcc6e927194ede3db866725ad4ed608084bca76715cc2c853b18f8a49529d7c5c326514eb645284bea7570f4c3c3426387be098a92ec7d124b94ea61d686e90ed54e9e88884dea6d70b449b553a5878602a40e28119024643142908073002e4ae49b193a381aa021a9c3c3c5270d4e7e052939ea743194c3c4539f8136005a9cec2dd062d4e6e294848aa733121c9cbc5c508454e5617c87ed11554e4e200920d0ed94e461e287c5271f154c3bc486b90d61e1a9c6c3ad10c21daa9c3c553270d4e2e2aa91f0a7030f0c9c05389895a03fa9c3c7c926614e062aa90c4a6fb0ddc2015363815207149b1827a8e730f942ba84070e721e429bdc3e50f760edc1bb840684df489c2b0826f246d4d8e13a812326bf171c10c535d8c2e1db29aac0a9244d4d4e05481c4a6a31f4499e534d89462dfa9a4c6530d45427e2cd909ea67b0ddc205533780b60332436c85110d94cc631b9236a65f24344548584a65b18e4056827aa6230f943dd84088d471a8c3c4530987be0db42015301a59a09423c5c75b0e2a0b6c3c552ef87be0db420352b58776490a8ebc3ed23ad4aae2fa842c90c3218417c52918fa64972944c13123e149e630f8a82a4bb0dcc20552558dfe1de28bcc08f22f1492637e87788f1721fc3c5524385920f842045241898614da907c555105147d638a8786a3db0b6c43c5179882247ac8bc8466a3d70ea42a1808f23bf043c0df51d7819643ca8e2c0cb0555469e488882ea2f3226440e514b806a01da888c8b1123543f6440890ca1e3114c29b50c58152072a858c0412425427e2d08642a0bb0f7c1b291f4a0b700fc109505386da43c2824c5c10429400e2aa922a9fcf15540e54fb18b72480a7c6c5c1006a085a1afc65b05e60d7a77ac04700e1070e01c813b035e070c29b478f8bca0882174c0f705d1131e308839e83fb0194829414f8aea1e42060c14f018207f47c685b5238a110426391de8b6b019c46c44c78182179c0fe8f8d087e16d43c742a180ca400a0a7c0c103fa3e340a791a7088e477c2f3843b238a10b426d88e5213e0a848888fe7008e131c3f78811030607440ab832320b9131e0a791a703fa3e3421d91c5088e477c472909f00423f9c02390b0829f053c0fe8f8d098e3ec49ba84d123be11248629282901b010426885cd0845131e26391df029e010497791eb0b520a8488885d903fa3e347f38079008e03042688423083e165c2cc85cd08aa43f4406883b0442230422482812296475c35b8670901b07f47c6801b0ff6495c049865b040e06dc8bc82eb034204da38bc59f26c5131e9ba814e86c71abc301414f854244440fe8f8d1fce011c824801d0e2e45e40c680710172427c0a785e50bb2471447291de829f3f9c0fe8f8d008e0a848889049003a1c5c8bc818d00e21fbc33a87f1101a4c4c8a5814f23be0d8c8d384c7088a)) (q (ReplayFast.packedGroup 6 0x17442f685eb0bd238b472b8e6d00964b8c6f0817909b6080c0cd92ed063e435442088910855080e7368e2d1b6e38141c3838f072a3944189834705e20c9459f417983660e3c1ca81b102e205e40cd8346820b50d40828e631aca080c7298043008236dc01b80190e16397c70290c9106a1fdc69685b30412216e2208e56841320dc10445b39cbe3814864925711a616cc69685d10882395c46c8e67100319ec2fe470b808635940208387073209ec7028e63049e36dc1c38525072a1d2c3a8877d1cd60c6c73782f70ece2ec2104c6231bc1080e0828d651cc650d4104824f1c0a00d469684470876080c72f42158e960c5a104c5250a6a103c24681051aca398c1c3839904f65102101d2531cad0416a1a8387073209ec10a8d7704063a6c3858d45006a369c42d8eb7020a369406b84371d99041675b80351c3a16e40198dcd003206bc03c80530372024403a87f9100224943ec8835020a082242dc8d9042a50d43858d45006a38746d382031d3635dc7768fb110624a8c9298edb08861a1c766944701ae3692385c215286a080c74d870b088e3b6a3a6c06f01c51c2e74d925308763ada101c019008600dc0208da71c3a35146e682030c4637dc3858edb24ee20b433a874d00e211040258eb721de390a3a6c1b3036205ec0c692ed02e239fc18f84eb06763adc86a8e428e1700643118df711ca3adc0268fc28c4701240bf8070840735dc3f89257040a479c10185b71db639fc3a68eee8b6301e404a4215870e0e6413d94350b62085438580ed042a0e1c1cc827b286a16c4311824d0a6a149442d840f08ca12340d88aa7035e28441c3838f03ca078c5e68bbb0b1e102242dc387073209eca1a85b1042a1c2c3118d350082347412681af0e8d1c2e311824d035e00dc019870b1b761d1e0dc89f28e17149429a8037091a5112356c1af1c8d188e68b8037006a00cc6b48da70c4635cc3a58d591abe35a41c38525072a14c46be831b09b21c2a311c8d9054710e46b642158b62085415188d91ad90a8e10a85b1286a0e1c1cc827b0a4a11046b9843b087e35a46b880430d5e369c3a587510efa35f44618d7e842b16c4a1a82150c46013435684411b4250fc14082a31c7e1794110883b0876495c74b90c900863862356c04d049a006403c844108763a5c02180411c323724864882d106220d43ec87fd0fee024408180708c47006446c824d1d661a4c35687f11076215c15e82810c4601046df943f1b3249cc77a8e3702fe06342f982351bd60cec73b46ad8a6a06cc29685250a6206d492b90c92586496c311c4471d1d085612685b1286a00641c3839904f614d40d78525072a08540ff85b3240620b441a87f70e961d1c2458623009a01c421d843f1d263b54020831b1b860bdc5058ba50116040c3ec46238e9616cc901883111ba093403780e70b6a3abc42d8ebf0d32118c35686230ece3b123a3c2150b6250d492986af070e1d2c2d99203106a1fdc1268019073209ec42d804d087601c43a38ea3008237543aa818d1d091d1e3578525070e1df446187550e8d2ea62c784a48e8f14941c3877d03fe14d41ca8315175206341798747174a123402087511bb12ea63a88e8a91871a5c3b38bea90b70e1c126839904f60e3c3a887551d8a101473b869707f62f123a3cbaf0c322ec210ac24d0b620e1c1cc827b0a6a149410a885b0e8e38a434b8b270d5e122c02b84631641216e2f38535070e14943be8e2316521d9c71486ad164e1864590848d0b7e180a10ac24d0b6250d41c3839904f614d40d98525036a496c01f85c12092123442d88c3042a1df45908b29287618643578b2691870934a208e7290b709341c3838f072a0d4418b8b210e8e11942028eab07f62c7a385c4b905ee2ea22d8c3990e160a04a1a838704f6216c00c8e090d02230c68b8037006a35a46d38d5f0b620af41028e11a4ae215a461c681049a0af442b835d24ae230c8648e11008600dc6924e119a6a00d47064e098a6a14946bd8d49049a510a42dc399071e1c2c15382ab050250d400c885b1b4e38242d9820510624a8c15e86930d021a5c76f87511dfd216e1cc838f0e160a9c1559435070e09ec29a81b30a4a06d492d848d007e06d40d9925b050200640d88e1128961a04a24824d057a215c42d835d0fee230c0388dbb02f605fc0c68de71ce60cec97654499ad210eca24544b9af63a7ca22c24d288138460da81b324b60134a2494451c223aeaa24ce111ad95116340824d057a215c1ae88c31d1e38462fc92de9c13006429a852d0a4a14c46d38d5f1c421a0470882bd10ae216c1ae87f7118638340208db11c1201c402694449c1306cc0d8817b031a05fc7048ddd067605baa22d2df258538462fc85ed1c22110470c470b8e1650fc0715433809205fc9a0470b870e0e6413d94350e1650cc6d394451abe16cc01b86810c0e0064102883111ba4a8c310943b01ae511c6ab54458a4a14d4a1a8037091a0e1c1cc827b0e1650cc34086071b4e51142d990c91062237495188c30c4250eca2380d71b29511e14382bca88b00dca208e0ca867369ca195443806e510aa19cd7b0a6a06bc29289f3286637440209443891a510474f5433837235ea385d435070e0e6413d8535036606bc29281b524b600fc246870b1d3e35ec6e88465049a391e0dc8a108e17149429a81b50366) (q (ReplayFast.packedGroup 6 0x1d5487d8275141d230e7398e6f1ce605e40268e85070e0e6413a88c31d4616d476ac5350a5a14942988d6d04924b0a751c1af286a00cc2da8dbf0e8e35b2739c3991ce601340bc8105071e0a947518d8b1daa3b8c755844328793b8e6d082831c7d3b5630493269d470e3c1cc82a51665358e3d78778918705e41cc838f11860a947518d631aae3b161418b329d470e3c1cc88c3054a0e1c74282751ce601340bc81b3036a10dc7518e0d1b2a38cc12482831731230e739804d1cde230c755843d1d7f10dc74b4eab836606d475148c3820a16ec46192869cdf0e641c78e6e9d4700dc00b4e8b84923832742ce05009939ce02681b3036a39cc73bc035002d39ce6b8804d02f20e641c3827500ae0924a1a81af00661d1c6e14e218cf20af412480571c0b00d4a1a4c11836606d4702925b178516ce2dd86090d4a16cc32248ef8eaa39da026c04d01d91f7e37887788c971bc437244e79c7611147194103809623bc2c9408b9da2111474f404d8c9605e43ef8c111ae63b7c6a0804d0116492c71f804b0b2620ec92b9435008200fc74b8fb11c31022e0bc864b1822350402687df1cda35cc6d08edf1b92022c9258e3e811701e4023801b0b2620ec3ee936901e237ca026c64b182235040bc8d73020a0e640d98387036a3acc0268eb31a8210ec74b404d8b8a496c23c801704ea01047148dc91c320924026801b070e06bc1ca8ee3063616dc17b84e724062e945058103105a022c3ec4c118fbe05e408285bb0d7638843018d4907320e3c2f68d29054e0a143aa8751182138863ef81791d0a0e1c1cc8e2104ea041435d90011b160e3c15581b50366496c2dd83950eaa180c2f585e9286a1d441a3820b080a39cc5988b2d06a62cba739ce77087639ca742c3870732388413a81050d761f7c1c790011cdf0a9ca1f4e518b760e1c29286030b3a1d2c3a887790c852f0e00d80211ad1283e7238bc3141e07945524e4787f20ffc7454e21820a16ec35d85b31ba319142ce86029b0b4a3404a4c119a620e1c1c78d53080a1a2c1fd8c108fbf041430486a90fbe37446c245b3870e14942d94e05803e006c6af4dd98cda1ebc9e84dd18b7619142f383870a5a0e3c292866d0f5e1de439a87909b0b04143ef8bcd0c96350474b8d838876236475947df820a1aa43258399070e09d42e381b50366496c46c87df105e35023efc7df087620bc75947df905e3a5a325c105073206cc1c381b50fbe192c6be925b04ea2f326bec8d90dee111c2208e468def34e421c8d348c9704143ef860902f20e640d98387072a14c40da8b930b8a496c13a8d7d1a2e349469e8249004a479c21e88311a721ff42f885b526ae346427485b108aa168c20e864b0dee1b926bec7df089211047028eae97272e4c22384491d252e4e69e84431a691f7e3ef80ec90af188c6e147df82f204141cc83870fbe09d473784470882215c6af8d691ada007c2e28479216210747368d59099e355c6be804709ce05ec0bf8dd890af0e1c1ca8e1710ae388474f82490b8a11e4858841d1ba2133c77c831b05ee2c7242bce6d10ae1a1c7068b931b29215e3438e6d070e0e542e28d7f08f2010420e84cf0636215c6d88d83172709248f38e11288d215e1cc838f1cda0aac00d81af10ae09246c48079008e0a1c4fa808f17e236140848e5090af1a1c00d88570ff6495c8f38d8900f2011c14380911726361608387dc90af006c3f888570c46511c15e8d8521de362a70bc5350a5a149429892c31c2e3aea737c7df02f2345c6a48d251c2f1a1c2e985ad2872479a3efc179036606d492d87df1a2e352469a86870ba610e469c8e6d1a3206d40d98017007e347403c925b1a6a009c2d593691a42013c0788e170bf91f7e0da81b324b6111c2208d691d1e006c00b803f1b7639b46ca8079008e4da46f3862301e21f7a736c399071e06d40d880cd24a24b7a735c287167139463f880709c8f23647474bcd8b8a2f32714c4cf0839388e7048de69c0b16d40734dd99c1235726eac7910cd92f3623c9328906b182495842099ca635fc72d417982f2397ca1a8dd91baa00646b2810507320e1c2928e231a5a111c22484411ca6396c72b8043008211e413a8e051b6e10742678bcd040e20d43fb82090b3a192c32386bf0ef1388e01b80331ca636dc21c84431cae06e47118d8f00ea06bc0d88e091bc205f40e889209c47035c72d4e09836606c427581709bb316ac2d68e53008638126ead43502f2397c08285c50b8e170c7298dd5088e34b26eace6b1c0a394c1c38525072a14c40198db709b20c6c25c82f7168d35fe2e28beb88f210825e6c4d1099e36dc17b8e6a82f306cc0da8179002d16ce3a585b291870e641c781b50362179c2f682a701991c2e2ce864a840717b4301417982f2394c38585e70bd6395c21d8d2d0066080a385c1791ca604142dd870b006634b42228e5b11231aec301470b820a4a940bc82039cce36dc72983870a5a0e3c29283950a621d2c3a887410eaa39ac26c8e6f0f2639b4728831709721e0417a8c6282f300640828399070e010c01b804104ea38146968db702f21c2c72d82031c5a1d2c3aa8e6b0466394418f818d06bd080e101843f1cad1c2e1c385250d7611e43a586490b671d443bc42038096239447f926f1bc2136c736817f01e2188c196936f02a905e66db8d2d0362) (ReplayFast.packedGroup 6 0x2c0828d45088e10ec0108edb1d6e37640358e431bee051c70e87550e9639fc777818706460d7a0a3c09300d637dc0058dd91c86019c6d285eb008a02e4766831b1cc6051c141818706464db477a431b8b8242ba082c093001602e47668399070e016c030805d1b4a3adc21c8edb020a436c18d80e104f50c6e05c80dd1d9904166fb80b91d9a041406e8d76820b38740d98387035e0e540828dcd033e04d409984d30eaa0c52082c0b91d9a0a540708e62812717840828d7706363b6c05c8ecd036606d407080d91a8a36946088079008e111c74d925b1c3a16b4a1a80411b9a06240dc80710fe21fec92b8093040e115417b8eef0b9238a22f0c31b1db602e4766839903660e1c0d781b501ba037c6a284471d36496c01e847b1c4114d670e8dcd1cfe063403887f10fde495c33a865b256e3bbc39b8ef2863702e4766831b1a8a494c75b85e10a6a01322f0c0b91d9a0c6c6a292531d6e0e640d98387071e06d436380d901be10ec74d87550ea2496c2df90af080e09f42f385ed055e0b5a29ac29908763a6a18dc0dd01c2041205ccddd1b4a200c75b80b90a6a178470e8387072a06c421e8edb25f64dd4777831b1b9a0bdc56481d11d5601746fb48038a6a36c46bb803d01720184a1a40b99cde39fc29a8db11aee00f449b8dd91c8635146ee8da5008e178470e801f0892200c76d8df70b7e20240c38dcd017201c2737cd4508921d5476d4dd9836606d403680168a6b178474d84910a4a14d42428db11aee37641cc8387035e06d401880db1c4309dc05a4e1980ce005a6eec1b3036a377403380171b6235dc0678d45007a111474d4ddd9b6235dc0678937926e35122f0cdb11aee00ec6ee85e11a8a11242228edb1d364dd413585c11bfb0e1c1ca8755062e08622f0cddd1b6235dc01d80611d6e10f421b8edb1d36436c05685e09bbb06d40d98db11aee00ec00b4dd9888a35126d8c4910a6a1494044848b1b62124429a85250112122c5b8846124b23a6a6d8c08907320e1c0d7827d16e227fc0478b22926f10fc75b4803887e112475b88e51db5087e14685df126d051e3aa8e7e8177200c33a821f0176051c3ec4d8983da078c4a64d7b801603326b4d0ab1c39357e0f28ae09a6329740f18af09a2f396c76885931c75283e2a683b30ed9256e0a587151bf9216e42d8e5e91f31d1c0308d950872366245cc06d24e91cee8f38e11057905e6026800b11f23464032895b070e0e640bc827b1a8a345c0338d391a52018c69090db1a4a4324416867511724354698832d0e86353a0bcc95b009a23e468c806700ca34a40318d2d07320e3c0bc8d5f1a920a9c142868b141e1cec6a94179809a345c696800b02f2013447c8d1900ca34a469680451aba35246afcd5712b5357614292a10b25355e2dd8beb8bce4a1a4adc0ed009a23e468c80651a5234b468b895b050a35246a0806700160e641c3838f17d609ec6a2824d0d262c9c3598d5308120ffc58f495b9a3234b44ad8d4097d734e421e86f71afe34f2507cd211a5234e4296838f072a14c46a7834f09e213741968c0092b70194694804500ce34e42f28221107a4a8c4ad8d45001605e415d80c9035e06c454581e313e927ce1918b2e92b7093434982bc82f3091c0bc48f9816e038a356c5bb0c0505e612493df1a490136082804d0d5a1d1c0bc42a39ad20a8c6b947478b8a00dc5f5417991f21ab402681790a6a0e641c381af0a5a149429881b1286a00d4019827512b639bc3a38d5f1b6206e44eb80d700ea36240e884391bba38249614747809a50d41c38399006a09d44ad803302f21d1c1248d588e8f0e1c1cc804d286a00d413a8179035e1d1c6b488f90d5a01340bc8399071e035c03a8d57087235b446c8e091af60aac6ae828702fa25724adc1af03622a244f981e100ea256a3a3c2490e8d23e647c8d73009a06cc0da8a0f11f235cc0268179073206cc1c381af036a005c01a82751c3209244f94a0f802e00cc0dc8dc891f31ab40268179020a0e641c785bb0d76180c2f385ed054e035c6c58b3291871f1c20446ad809a041429a852511863aac24388f90be61ab45078ec91bb208ca507c04d036606d473b86ad1ae205e446188f90be608c4140804d1d563a4c08286090a6a14942438399070e14c413a8e8500ae479ca1a8b21106200cc9518e210822191c59285c309b11ab60268eab0d5a283c702c43d08863a3a507c1790d5a230c0268eab11f217cc118839903660e1c0da8017006a09d434f8443286239bc59346ad820a230c29a8525009a3aac24388f90be608cc6ec8179141e0e640d98387036a3a5c2308017006a00cc13a8e191b9209243564dd98be61824296838f1bb1283e46188f90be6041430485350a4a013475584870a5a0e3c1198a0f1ae637662dd86a51bb2190a507c04d1d56110c6b448f9809a06cc0da8e7702f2013447c8a0f07320e1c13a8b22941f38147428eab1cde110c6b982491c3123e602688c31d5605e41cc838f0bda08c415588f9141e091c7c68ed51cde10dc742cd710492015a737ce8b1ad11cae3958348941f0e641c788c30bda013411882ab0a5a04142dd823311f2149475586030d7216445078e6e9ce70434a0d4e6f871e14941ca85310e821d2c9bc875509b20d240cc8506941f0e1c1c78409009a05e41cc81af0a5a14c40d8872b09e2))))) (q (q (q (ReplayFast.packedGroup 6 0x22c073809300be016c0dd82031c6e3abc6cc927305061a7c41e92a31c0a0af42e28481048e085c76a420381ce011c02d8203087a3672101c0e7008e06ec02f805d008a024c21c843d1d2638ec6f785c5252e120493984d11ae220ec9788dc28377395c21e8e5a808f039c02380930e8e037402682030376395c21c8e528377017402f81bb1c6e35b46f581038bb2040a101c05b11f106ee02e805f0bae10e41518e330206379a073c0470042397c6a08eb301ce03740268d7300be016c02e8e3f1b4237cc0d3c5e5020701e40e888f681cf011c0108d411cbe024c1cc838f01ce017c02d82a51dc62cca073c04d0902069a045c00b00620132023c0930b76011c1018047012614b41c7808b0c12179c3a087511ba9022e023809300420e64296838f072a14c415381030376002c022808b00b601746c586ad0bd21d543ca834709e2039a045c021012606bc0da81791a9234a424085931a6a022c41d847d24ae02d412382731a4a082601685b9040906ee0108093009a1204a1a80310ce2022a081c399071e0a9c6968e2d020601be037804c8207399c02d8d8f051a2cca073c1b115162cf459b895b165d011e04986bb0042011c0268481009a022c037c0312869011e04986a50d761ae40108047090201bc02f808a80df01bc72b8e5b086e394a037c399071e0a9c045805b1b1601ba045cd391a7a10dc69a406f870e0e3c20487551c8e2cc2023c0930d76008495381788043024c1ca8531008e0d84010806f0bda022c35d852524264e5c31384cf0e821b92045c093008e01bc2f686ac80df024c02385bb17d6024c1b0802101ce0824045828500dd039e71b843b087e38cc6bf8e3a80df024c1b0802101160824023806f020614942409375009a01140738063043e21043fb81bb003600746ac421f8b26345c21f8e36837706ec21f8dbf0c4637aa0ddc8571bdd040e04983610042022c10480471afe08840dd843b1c6e040c0c788ee837738cc1cc838f054e040c0d781b103762ae2045cebb087610fc74f8d7f1da100860378021009a019c2ef80e68043011c010804524a500861b081b3036a386404983611bb2011c1cc838f054a14d41b08dd901261204023802111ca022a010c001004238cc6ca821f1d3d022e1b08dd90412362c1c78399054a024c24083950bbe139c045810325ba0d3c2f084451bce3a9c3f8c32d17fd17860c18dee8bbf024c02385eb0b76224229ac5eb2665088600f8021035e06d46bf8bc31c1a11f42ef420981260d841108e57087610fc10442218bc2019c0358de106c23764716804b008e17ac04981b3035e355c733822110821fdc29a8d65003601c4311817b1b6e04d427a842c8a6b4ce472984450a6a396a2f0d43506c3024c02383610bc11fbe0f881eb12411d360f2892c8ce3002c29a804c8bc3002c026803d0a4a14d635d847d1ca11496292843b088a3aba292ce8f087e3a4a015c5b900550d860059253008f01bc0498399035e0e3c1b084810a6a14942208449088e2e4c2f08e8f0ce2002c00c8039007635f46dd8e0d1d3e39b415585ad1b2a011c14389f50e9a01c408187f10fde38cc92b88110bf24b944398207106e136c18f810702aa379a3a6c17b02fe388a338c093035e06d46ec80b51c66034c12382730bb2365470688c1003e47fc93b452586c2024c2408535073206bc1c781b11d2e008421d84451d663b243388dd91c7e034c1528ee30a4a27d45458edf03c2040a338c43b1d6600841cc838f001600e46c18dc91dbe39b46d082ab008e19c403881030fde38fc40885f925ca21cc41b84db063e4d046f9467182f605fc7048df28bc311f42418e928bbf09cc05a436181260d84026800b0bc219c42ef8eb28ce311042248eaf088e0a6474745e1a5660134005885b0bc211042efc5df087e3b222f0ceb31ada11242238eaf1d1e2f3470b45df888210ec6bf8e968a6b397c2238e528443177c2c98221051a363a292c6090be21aa43384361809a019c3a6429988f249620fbc03b03ed02e602180b88517033407241058e9e0412144c1e114d5069e0d38ec883ef171c1398216837b0a340fb8ab88377078451041a79d7e3aca0a3c0350171045635e85bb262d04163a98778817717bc33840b984d24f7a049c0b91d9a024c00581051d3602ec6d2806700b6018c75b8d451bee110476d82990b7e4dd41358d770846373477781a7003612dc078817f1c3a16dc17b81148177051c72181051d36024c022800b01723b3405d8df700ba01ac6a28eb708823b6c14c937504d635dc00d81a70eaa14d20d3d3750b7e37f2079c755062d02ee0828e9b0126002c05c8ecd017603cc6a2801f003638746bb85cd06c103ce05d81051d36024c00580b91d9a0e641c380dd01c235dc13d80251ad102ee05b81471c86041474d8093001602e47668399070e0e3c0d880bb1a8a03740708e63054a09ec14190ab03a2369c54f40bb8bc2051c72181051d36024c02280b91d9a34540d38387035e14940d880df1aee060c0e8807900e2275c3f887ef0fe606ec0dc81bd0fba02ec4138dcd01e60a2c144828d101621e4776877d12061adc54d876d15321e943d381fa8bc302dc0a38e4307320e3c0d88e63054a0c6e14181d11515051e0828e9b0126002c05c8ecd00da017c75b8d4508823b6c2df85ed0842128430141058126) (ReplayFast.packedGroup 6 0x34d2137c26f1dbd3ade1ef8eb69d770eec1ef8eba9df30eec7594ef5851a441217cc3a305f102c605881c69de70e9c3b6486190c21dba777c5f525293bb608694149dc708e41d4837e9dbf0ee47db476f875a1dba76dc00d002a04e276ac57f0a6d0bbe9fc942b02710946918837f05de094215fc3c5057d1f7e1e287de9da30f141cf4ecd81fa14da197c355065d3b261ea91ec896718dc73f877682af12cc37241538dd21514086938c800b055c00281529d7f0eb43944deb9bd6188275dc7c71d6f0db42024eb38ab24922757c3e326f93aae0a288fc9d4f18d43ba463b8aba18ec751c6fb0ee910362ae840d0ef218ac31d8ffe9d3f17ac2d14e9b8dfa1dd214fc7b71b29020614f80809d2f0f54329856d0f1536de0af934a91fb0f5c38a88fd0c8111fea11815f1b6e11fa749c2750b8e00d410c4e8f8b820752745c54d021e4ee2742c0431f691c0638085a29cff09ec13b803b244539de1e092549ce70f0418784069cdf0f041b993f0972719a45c94e6d8b5a081a733c00b0269398e1e08e090ef9396e18b803f0629395e71d80350625394e09287f527c5394623390fd2779028612080a1259d37462dd8dd09c8f1fcc2444e4380d20aa271fd11d2166093c7ce4e3b8626383410b4e37a59a095a719c5c70c8938b62ce864482d305a40b280169c53388c03482a49a2b1d8468a4e2385560a942f982329ac71574308c3c10dfe358a187c30f0ded020604086109bc315849df8de10c1223c2710c6ff0f5e1bda70ec55d081a18ac6f04e198ada1c5432084a7028a4e9a3face0d0fea0c4a70bc3eb27a1383618985cb062d2cce16e8b329c130c542e386f49c0b00cc09a4dfd8aba18d43be429187b6213c1484df78f7636526f9c7bb27dd0a4e1ed8653052536de6db83489bdf198c914430f861e4fe26f5c8dd11a9379e02d805f05490c0e1c9830304ed378626b88f10bde04f26d0c3bd041636826eec3e3080d376621c8f689bab0b741a24dcd83b6018c8fc4dc9877a04b405781c49b87240c6dfd1f70c8105be02e816e9b770e4c13a40b38ab602ca6dbc5f725d136c625a853686030c041cf4da7896a50b26d2c05d02e9368601882749b3b0aac15285f31b33017c1194d958e4a135a6c7c56d12b50c2e18582749b1715f447884d703b647e4327870f027e02dc9034d838dfe504a6bec21d069535de1e087c3033535ce31b87c308f935c63d7872502ee1de26b6c61704a935a62f385a29acb18e40ea421f91e2197c10f4d59871a09f20cdc6350819045e0cd81da822710442334003822e000c0894d578cce23c26a9c90526b9353e28e939a8e071d8c11f839e86570ef4106870306290a461958290902705744094d498e060c626a2c7b725ad35060ff8312903b212440e4d3d8afa344269cc11d025a005a69ac16b03b534b62cb934e9a5301a41184d2587260e1418a4d218236005a68ec1db242e05d237ac315062e00fc10b42e185c21bd493f472f85be005a396c72f0e5901961538065055534667f5839e9a2f00ec86d406580ca08ca68ac2e1073d304601e842497d700540ba4bcd80be08b25e1c4d7017623c217fc2ff073d1e562be83f10f292e4e33585a28e5b1cb42d146718ab619c2599c3e9073d27d6424940890070efc40140b3877a04c405981cc8e5318649ec471f8e3e1ca42d148e185ba23824b3c3bf23e1198633086650b451b861ed86e08a1b177c9d244e78f42139a22bc50d08ad1936006864c92b70f6c9d0452d87c614b249bc5672429039e2db80e691f30eb473948f787764fca311c01d0c4509be1e2826e91df0b4c99648c181f6259a448c051262521ce0c093068c830f5c320447d878211f23c7c0590f1d216e0358e0890af15149d4483d87764f9a413c05d1f8120461d893c090130f0c86248038ab64a22182c3e321e505e6182817882a317240a847f3808642aa3c2c3bb27b51bde2b094188d7301b497246a387c60dea338d1f1039601ec92246418ada47d22f0c57507d61e422efc0a927c516ce3df877a8a6b02aca0545158f6e23c2195d1f70f121e1428a832b10f114b616784088a4b1f2c91e44e787a6194c15b86a289af15f41f8879088ff057c1f4834488fb1bfc3bb447187760f8c9f9433980820ce49cb43618abe072a15fc64108190a8e1f78667245108863909334843f0fc42be88f10f22198c99a420387e243920ddc47108fe14da0bcc0f70db9054602084d6820f017407a819102e9039e17b820681170a343f8406f88f2190a023c06301990086010804700c201ba010c02102f2024c04581f71a49022e02380210116350498280210126011c0458d4111ca3484696817907320e3c1ca8d1901ce16cc6a482ab050e494c96e806d1a9e0d3c3f88d2881cf2394690804f0126120469a802d0b72091c05282051bb220b469486750b26355c6a4408b804205e404984811a6a34b402381af036a2e4c23e80d31a32022c6ec80b51a52091c13992731a4a20ec016925724ed022e0108179012612045c980d31a3234d42d58d2d008e0e640d7838f0016006401c803b11b234746928d4905561a1c14389f50116081c084810701ce432c15f8d2910aa17e49728811106e136c0a88d2081cf06c41ff81e31aa61afc55e408b905a19d493988b91a51011e010809301ce011c0bc84810ded011e0459435008e)) (q (ReplayFast.packedGroup 6 0x4e7c04380d725ce38f46f88dc71cf6136c46d40518d0e01446ae45aba6f2068c18b42259072110c2238391072e172c1128d3f1dae00d4030807725ea4de40d18df11b8e4bdc73d88731c7908962e585c70b2e16ac1c8839725be43a4022806b00da01846918d2b1a8e353468d85d90d6e352c303828d044a35443a2834526ed089636b832d0b2a4c3c1124839919e20e46a1806121d2233c41c8d4300c200d403b8763073614cc3b0839d0a560e4429183970a5e304477785a3042e3b9c2f892f526f2068c6fa834901fe39f41938017273e4e8c5fd48cf8b82374a41cc44507360e4476588390e8a3b9c9b48df5119e48d4720832d0d6e3b844b080d91cc20a9c5acc285165d1ade3b1875f0be238cc35b866c92c3368c720839b07223b84157828d17fd233e3a28391072e4bfc1a74839a6d239f41c883971bea061c97b8e41068a0c8c9bb8ee70bc620e43ae8b6112c2233c28182eb16b2488c3748ee4a6ef1d843af85f527a14bde91a93770d7130463b18761182101be3b1875d1cca01bc72e4ef1888e3a522c9ce5d24e6164c7698eb10b6a367a6bfc04307360e246bf4e9f8b4e16a477882991dad38ce3b1839b07221d7c2f885b5054a19da6bfc6511afe09ea139c2472762012c73085f11dc238cc6ba82731dba1a046ae4e33a76217c47708247009639841cd8389011209ec6ae82990d1a3b2a6e9c7630ec23a7a361c6c31c65373e07a819502e9356e3b18533073a14ac2918ea91dde3a42406c01b003a356a214d2f72655103e9d886791c66103c71c8eb90cf63af42f78ec308ee13442678dc108523b02207d3b10b9a1d8c299839d0a56148c77785f1081e3bf433d80c0881f4ec42f8840f1c9211dc40684cf1ba610a477d440f881e19ec3428e4508ee20342678dcf08523bc241cc00b007e372c41c88da9c8b38f471a82991c8938ce3b1875d1c654f663b1875d0cf219ec6a38e3384d238ca9e8c4e90e614f0622084471d2120062d38800920f0cb426e8906a6473ab421d8d549c973544761843b1d513796192832d1bc92ba66958e39087638d252ac3231bfd27ae76184391d51241e1428c0091e737a471a8e751caa23cc1918185264523563a6890711aa079c0f08a5491ab2ba40f689ea90ab215421e84431d21215675884391d290af615e8855254619d446a878f0bfa16a47254bfb9cc239041cd8391054e3b841428e611cfa0e241c8840307f22fea9dcce3d00b23ac29d8c7630ec217342d153af9d6a3a6421d8d42912316ac2d48ea48413179444891ff04114d761dd935ca75b102c5de53ab8b3612d29d4c7a327554e961dc81c4a7430edc1688408a7370f042a993b09be70fc46f9537d8aee0f8c0ed535b80ba00cc9ad44b989723102827c2f105e6413a883c0ab091108be1179106a6df099c3f94d1784ce345a9b6c2f720314d8e8b583fd23b142ae1dc90aa9ccf2f8430f8cd29653004c73346578c3a2ca22edc5db0cad4d7e3e286f6a6bb1f343bc4eab85b63aaa9a7c3bb0f9a1022953c6ff254d100615c84008f970eec3e5819aa6970d4c2004ef98f8e3be29a0c3ef24514ce62f5842ca66b1f0c15f531b8f861562315c62b263521fe3ad823910fe256a999c8570dd24eb2961d2c3265b111c22091229b6f0dac6db464d835e19327ffc3c51ffd14b61dc8ddc81cf00a407342e7876e14b20abc2e702ad4c9e1cc80210c2e0e1c13d5317803e015a3c5c3d70f154c4e1e19362a0ab04fc82a41f980c607e2983c3d717f54bc6978893f03de275a978c1e503d2248a3b5c3b10ed54ba61c08348a5cb13f421952e38022002c05a52cf8ad215ac2b38b12a58b01a49624c118bf2168a241c48318213d3e7a684391e9d4b0e893843b22614afe8aa843b22c13d167a28f3f08723d02959c59708654a9e1e0877ca54b065494252a187160e0418a529581f204d2256c5610ef904862568120966706c4599528d9a7247c2944c53d0a763262943c477091149d69f688d72639490692c841d2506172418c486ba482107a198c3d710d60cc2937c5410a7a14ec52f4303877a0c0a920c3bf025a00f40e242df814e005a090c2df02411c2e2cb870a8997132c920525b8f2a0fc427781daa4ab492c0f5925183e2275a925c7ef1521348601c8d20a493159c5564d5fa492357c526524983d607c44f147ef83ca27ea3a6c7ef0e9a1fbc4a481ef13c11fbe0f987ee8e9b07a43a650fd8b8a1072608c5c518210c1e87e8a9085ff0c1c17f523d8b3e12d2906c493116d481e29f853d193d480e1df81af23eb1cbc1cf51ed80c203aa1b0c0ab06c1477e29f853d0a763352882c51f01fd43f654582b315112fae0088bea9d37156c40447018026002c09d46f38de61c02423d3c3108e256a2acc5591d3543be37b93af277d439613d803f26bd432e3f993d325aa1222383c5590e0e1de212ec25d1dbd43164ad92250e5142c6912876c9dc70b6c77150af8c3623e2855c55b0395412619e839e898f005417184c69bc30f1c6f04fc3815e048c0e2434187e236541568174867b0d047e1425d89ae0ee46ee83f10afa076c19e8dcd113e23c40d7875f1f860e7c040825d038a0ab40c94fff8c7a3fae37d87769f8703ec95f4fc18756151c8ef40b18abe048c05848c7918e19027dbc3a706a6215c7dad20d25253da611c8e969117370c4454eff8af6) (q (ReplayFast.packedGroup 6 0xe440a38441087234dc0598d3e828f012c028929f0a560e4469d8eb1088e3a44059c7f31d0a496423b8299093e02cc06c82cf00df47e446a4051872201bc02d852b00ba077c02f804b07360e5c297821300a2051c10b808b0b821d04337834f09e20abc11184371b3e38f46f881bd1da5088e1cd8391055e14ac0ef8e351b2e37a40de8ea0842f088c92c408b90aa022a0a3c2130096051c2e085cd10aa3ad20a3c04b00a2051c75c806f00be38e402d8d9b04263ac401a85330a46085c1238267091635bc92c846300f221547488eb5004e1d043378751012a3b0c75e8ec70ff20a3433f860711be176a028c06f00b6012c109805d00be0e6c1c88397054a09cc42a80511b3638e46f68e591d6a0a0c3a0822480a301bc025821304e6215402e805f00b61d8c3b0808b1f1a170412385a30bfe0142139c21300de012c3f993b124b2091c1c8839b00b6017c152805d07121d7c477867300a23ac46cd8e391cb20c6c75e405187220e6c152875f0ce601441398ddf1bc637c46c38dfb06371a341418c2684e714ac1c8839b054a1d7c33981df072e14bc1398e611b2238bc73485e9069e13c40de42738ebe19cc1398e3d1b1a39243468e6a84e71d7c3398ec51b3e36a4346812a80a310f472e8d9f1c7a01447694213872201bc02d852b00ba077c02f804b07360e2406e80e104e6084c21c835d06361fcc3a3827a86370e441cd82a51c6a365c18d8e5486bb37a414ccd7f0fe5084e025806f00b6017c02e80e104e60e441cd82a50ec61d84295852f053237d46f185c10b4617a42f384f10eaa084a14cc273072214ac0ef87630ec214bc14c8e411b1a17042d185e909e23f14726429984e60e441cd82a50ec61d8429583970a5e0a646d18d910b82168c2f485e7069e13c46d589071b510a663b1876103a20a64141828d1cc239a42e08d6885330e441cd82a5072214ac0ef8a8a84e70e441cd82a50a56077c6cd8e391bda0c6c72c4225869e1fc4761421387220e5c1a7852b03be084c6ef8ec51b0d084e1128d8d1b26084c6d54225844a38c47268e4909ba0c9c1438c00844b06f47418efd0427137482a40b99d6a022e74c84371d9501be01a807707120e5c05c803500de005403b8389072e4de40d1808b273e1fd4109408b806a01dc0258533073601bc04581a326f24bd442a87630ec20e241c885230eba0e5c043848701aa0314201827324ea375472b8e0d048e09ec2d186430cf2089414c84371c7239e472c8ded06460fe45a9429987120e44201852323e235ac71a8e551b7a39d46f481b907f20c8c51f42259d96397471e93b90bce3574769408b81ba035c043406f806a0e5c297808a80970e6c29983970a5e012c112803500c201bc06d80d5010e022e045801684e70e6c1c482130432171c13d408ba5ea4de407f406f8116012c112806f006a018403b8391072e09cc97a81a325ee23ca139c04b044a00d4030807707120e5c05cc0b91d0904ae1428b3881734bec2d5406f806a018403b88cf07360e241c88e990fe6173474293b1252e49642ef8c110be204ac05688ef1c823b846e58d7500de3984153827b050a1d1c765868d0372289a037c0e10445012e04588cf00963a6492c847704e602e41118edd00de16bc2678ee484e7233c2e68c111c8209cc3f942238a66148c05c936f091501be02588cf01163a642e693b10be23b8414c8edd0c0e14ac29187630a660e747778ee708ee12dc2e88e8505d6133c77286d70dde1f6c476404b8116112420287630a660e74295852304461fcc2e68e852762496423b824718223bbc17585d10be2115425b842900963bf42678efb0dae1bbc476867525f24da46fd404ba76217442e68c11084e012c2fe88010cf21a1c341806f0172103c77b87531d01012e025925908aa1fcc12388d311a20d7433a85930ba7181c33d86208b27109c2e98ecf0172164a2e9c52b0a461d8c299839d0b9a3bbc14c80c125f24da46fc44299c8a3924303867b1bd62002111ce9508523a941118e35246a01b435c831f11b2136c2748ea11d52174c3f486d710f5088e10e85d900961adc75087e911a219d4111831f26d24ddc6f4832d1d511fa62fe88010d0e3a743618e548853109c3b187610b961d3c60885a31ab639d471a86b70ba210a475086830e923ab2202c08b084e1d8c299839d071214ac1c88523072e16942d38c111dde39143f48e951122356c74e874f0e921b0c1a38e751d5a101472a832507f62d4a3f4ce8508ee1c1474f42258116233c6a18d371d0a11dc11285a90e0a3532112c08b1a6e17349d885f11a9614ac29187630a660e747778d510ba211dc4678d43107234fc14c82251a8e237430387e90dae133c6a6483988ee12dc9d885d11d0a0bac34284cf1a9a1b5c37792bb286d08969d885f11a96496422a87f3048e17344678d4307360e2414c865d04f6351c9ec934281171d8c1cd85330ec20e7429583910a460e5c41c8447044a304477785a30be2236c035806700c2348c1a782af1a3634ac6a8808b1a95236e41c8447044a304422188db1a561d843b185a30be2352c29585230a660e747778d511a7e0e441cb93691a460d3c196896127b21d7c5b18b5f0f021b246aa49619a9634ac1cd8391054e2d6469748db8ec21d8c2d185d118220e6c29983970a5e00d403b821725ea4de40d180ff002e) (ReplayFast.packedGroup 6 0xc7c095806d1c9e0d1403580719d8e435441d92570cb63c1439a8e911cda3baa036c045022a35543b1876100da08ac76385a300e2121608a85bf264504ae1c88397068e01a41a440459d1a0454295852f008a01b40348ec71c02121478384f1025512160368ec71aaa1d04038c4411dd501160228f0700e209ae9bb8ec680e3393c2f280451e0e3a340018e2b022a355400f87610ebe1cdc782865b105a19d43c790c71c02018c2768dad0e620a342f78f00808b393c0228e8d000638ac08a8d55003e4adc41d92570cb63c14038806b04d63b1a038ce8d000638ac08a8d55003e393c02292b710821fdc700818700e109ae1359322822b3a341cd8391072e0454738848500b6017c02e8dad054a393c7008345050627ca242ce8d090a21d40018e2b05e61d2c7824875890a000c1c48523072e14bc3a58f05062a4de443a8ddb1d5a13649b04e91800638ac17987371e0912167758e9110b23b1c2eb81151ce2121421e8ed89d233bac3ab8e951d213a7e2fc88369d2b4bec756843925fe3b1a748cf07000638ac746838907220e5c7278347064a4de46ed831305e22cfa242c0031c5616b4242925711a617f421c86931d5a1d1c77b4485800638ac8f380dd1b010456070811488bf1d0478341159db23a3429983910a460e5c7488e951d5a10dc76388e510b2045470083491e0e3bdc242832708be2d5274aced91d223a340018e2b07120e441cb937525f64e0c3a08313209e38041a48f07064e2cfa748ceeb087a110c7638ead10b24bec3ab4e838eaa3baa740c0f9242e0e048f84e6b87260e14189473b84921cea734d0d700ad0b7e04e82de9cab028c90243639fda3c5c0be8f2886bb0d8c1ae4e4b927e258c0f18922906b171c41a4e49801e4baa722c2bf0e92210a71ac23b1c2138ce06594229c5f08ec16282aa9c230fb48e24e0d89321b0c4ad4dfb8af616aa6fcc5750f1937b6291852b0b2137763e3933c822f045c6ee4dd58afa37526c9c3df1b250d961b292669bd715a44ad4de99fa63bd48a74de387c64e826ecc0a904e937563da877a9b571e6c9de4da9a09606247c84d978f8e11f26c9c36526392306460839e9b2314ec361487f87b621fa6c6c3e52451361e99782989aff18743704d6f8fa23b7a600c39b180135ae21e84491eb1191632286429ad31d542054d5d8f9e16426adc545094e04349994d4d87d2076a6a5cd4b07fa0fe489f4d4ba2de0ffc88c4d479b060bba69dd16922a610e48af4d2fa272449421c912e9a471b0c3c44d179ece345c7ba45ab819616aa1eed0b107b934860658e229a371ee42c84d1788723e22269c6f709a64fe2608c6971dd13006001827697f746648db843923a52d7e0de93ae96b3490c3a993e4968f1f1c9774ae98772100a4b0c0cb113d23b61f288ec920f23c439e879491e711047ad48ef8ea21d0426b48ed8f764f2a45fc899117d20361f7880c91bf0fc415648db8c6a4efa46cc6ff0f8e1bda468c6372821233e31a9410912304cc26c487b878a18dc3bb4839878a4cc23f4c7e9257e3d4a407c2d524b9203633382aa839b0f1c0e647ff87e20dea3f8c55f27e91fa67a78441088e45423edc3ad2432215a377c3e327ad1b1e2b493a88d8749f42c24645a3e6191235dc3e324350aee12482bb1f611ade16a93508cdf0fe4891465187fa0ffc88a462187da0dea303c51d23e10d6e32d926306b50aee70882ba8bb747fc8f345d1876e4daa2d7d2a124cd16ae1f691f8841309241044593888e3762267c2c721cd118e164905c8853206c45284bc884f0ed4204440f83d2079449c44058b2e16743234363821a0424500435d968e27dc085895e8637017c0ce42a7a5863d1214cc3b10c3614fc3b6402980520d7a139c4930932332a112d2330b09088e2a9935c842f348407f4213a5fe1ada095c4dd064e2d6a079c78116dd02ce3cd8b6c812f1d3c203405187120e44201404b84620d1a001c04b00a2000c2e0809724b21d0472580b30256084c3a880f32646088c6a582251a8e085c3a58d4c844b1d8c3ae86bb0c85085e3c082168447014404b92590166000c025812b0ea24c8c07985c104261d0472587630eba10ec750878104463a9411286431d3a085e33e8216844b19e435d82171d39088e3a58002842f1d743af87670bfe344a095c12b087e10ec74a412b9a7e10dc69b40f3800617043b087630b4502ce00185c10ec61d8405985ed0b4502ce028809724b2012c00185c10e82392c69d8e91088a3ac41098ebd0ea23b1c3c0875f15d202cc36186c71d7219f45c740b39d7a0e6c1c8875f054e4d1472c4097800602cc742847726ea025a059c0030b8201440258389072202cc3a08e4b0256084c0798ebd1cb2085c3a88408842f1d7c10b87511d8d085e345878107fe128466140f38006170405982130256014402587411c960e6c1c483910ea2102499184a120021d5457482a701e61d7c21d8ea11caa39d43c083fb16dd084e2f38362825702cc29985230d86345c24640f39a9634bc345812a816714cc291848703ee121204bc389072e1c1407940038166014402593af1a863ad43f98e8524b211dc21f824705d6115425b8ecb0ca213446ba8dcb101a06e40c480970006203c3ff40b380a2012c0de84770a0602ca0ded3c11a7610e469b4147a53e34fc2208eb08167012c028929f0a56)))) (q (q (ReplayFast.packedGroup 6 0xc542918505033e47c40ef9255169501461508045011600ac97f85fb00060e2429583910a461d743af83970a5e0144037814716be1d242c786c9062a1f5c39e83f500e2010427684d1032a108c20f83490b2e11ec11a81cb0e0101c60018071088239e47098dc1031e4342038c0031a4e34cc68f818b21a101be1c8839700be08b49c180e101710146028805f008a00ac97f85fb09e20e2404583910806000c1cb8389011601143a483150e7a014401592ff0bf614ac1c885230a5e01c40ef819f09da02e406e80d7039601ba038c05100be0a84045802b25fe17ec1c8839700e202e49c1822c8557072c46a4071808a1d2400183970712022c18a800307360e24022875d0ebe1f5c35f827700be148c9bc80dd23e201c45d18a0b03e22eb2028c045011600ac97f85fb00060e243ae875f072e051c5af858f022a1d2418a80510fae0aac0ef84d109424a0a150c04500564bfc2fd839b0a660e243ae875f072e14bc150829b0b62017c06d9379010e179405c86c90ba917969c180371f8d16c6150804500564bfc1c4875d0ebe16c40a385d58b1e2d643eb45b18d92051a150c045011600ac97f838907221d743af8403054217543eb85b10d66051a2eac0450056163c0a345cf894e16e62a293328b6300ac0de80450f9e00ac2fd808b07220e242018003072e1d2418a873d0736148c08a82ab03be1344020928308464e5c2cb86cf00ca11ec1a481cb25490aae01583890eba1d7c5a78b5116822d2c58e929f0ad222dc0f88b4306c227da150c39101160e242018003072e011401592ff0bf61d8c1cd87610a561d743af852f00be4de415082ab0b6216e49c1803701fe4d622dcc39b07220aac022802b25fe17ec2dc86bf017116e601585fb01ae1b3a2d8c75d0ebe1f5c278c58f0a0a16c2150c7490e7a4ac42f982a11b3247e41a4819927064bd42e78e490d4e13e43eb44ed89a2499428380f509e1121601b841e845b235c1a4822c86bf0c8c59f434f9dae39ec6f888731b8d0c4e1938dde85eb0bd41898ba50c322eba189c61f0c36314a17acc5517621874635402b80561d44022427f8066017407a817509e604e20efc00303be382c71282f51b65077e94e82f305ee36e2038c00300e2381c6b3824f1cc900ae04580450056077a135ce550395077e0018e1b1cfa39841c48391072e100c1fc8749062a3b941798b408057022c73e804507220e5c0158d4304d639040ef827f1dce0d1c1928b5684ff39040018e1b003e39f42778df5030e0c8c399835f1dc909ae73e826b07220e5c97b81de84d73a7c73e81df8006386c6a1801f0eba1d7c13586c90b1e1d243eb8ee5031e0fd417990cf0cb5016602084d1027100ae045834f03be17540018e1b1cfa3904979800f006600dc6e58e99005620b433a83131b4a13b477392b700b209fc75a43139c820e441cb831f068e43542778eb483bf0d3c0018e1b011639f40228389072e37d40ef82eb062a0c4c40580331d324d1c2dc802d1c820154103882d0cea4adc3998ee683bf37d41a780031c36022c73e85330a560e442918397090a0bcc1788ee51b96202c0198e99268e0d14720832301c2035406d8ecb1b46077c6ba848703a2118456b4485869e022c24285d580be038497f85b180ee00dc05c44859bea39f41c88397068a390422fc323030a26321a7c199011614ac1c881db1bea000c70d8e7d07120e5c0cf83131b960bc406a937f1b450cee56d861b15b90af615e8449088634da15ecef11a7d02e642a80b884d7051c7658d43087e3ad2115ce611cba10f472c42139b3e10f46cd412b9c8238e421e8e3c80e3000c09580711c3d04ae12582491af10456001839b071209d42408c0081cf017c853408b8ea60112038c24d1ac101b66788c250ca633b2022c12b008a1d140368ec700e217ec022839b0722068c073805d0116045419d92f5179a3484976408b80da3b1c0709383011504567388e4f00da3b1c2eb80031c5610e421e8ead1db24bec3a380dd1dee360406b824f0d2636b414182bc81cf3c1c0368ec70a560e441cb852f1c0213c426e80e71c9e0d3c1968b5a81cf01b4763805f00ee10e401b8eac80db0114741822b008a01b476c84491aaa018401b90a680db011411581151bb6039c92b88d3106223740368f0704263c0422f847b04d6360222fc5d5000638ac2d687630eba17f440086791f2a3bda135c0031c5616b422a84791dee093c2e94115800638ac115931f09a2165c2e292831dee115408a8d81004a093c86492df106236b43fe85b0822b08ac2689283263e165c23d8ed908920452073c0031c56039c3a78f04825704ac775422b9d5a000c715812b1dd6111c2218d551db2385478080dd1b0223342fc8e4f01c239c434382850e7504ae3aa8044822b23346aa406d8e8a011608a8d5500da0114775812b088209aa095c0451dd604546aa812b25fe1104763412b808a3c1c3ab8eeb1d1a000c71581151aaa393c995883b088e495c756928b1016376a022c45f00da011474680031c5604546aa801f0e963c1432d882d0cea4cac98c8e4e80db01b40958ec70d7217e41c88397106e1caa095c06d0ec61d840958eeb0bda12142d1412b822a01c62208d5480db0c7c74680031c5604546aa801f07220e5c7278347068a13bc03840459d1a000c71581151aaa007c1c88397008a) (ReplayFast.packedGroup 6 0x34de31b87b1277d34ce03388fe9a57395479d80869a4f046472a4d218aee05a40ed447988f243f2200c3a508011c062aa87009a3f06bc74085369a3b185c3cb93be9a3727ac8704c6b81b609040434c018786072a5e6c38b243d2ec69aa93fd080a4efa5d7c7b91bf10d161a78344975b170c30585a280ab01549904ba5838a071c1c08b8b8a3a076a5afc55d1d4d2d763a5831896a31c8c3ca4b4f87b647f25a5c5770aa6128c9684b43877e0d82598c3c70ff90a4e11c8292963b01e40124a5587624ef430f9300941714fc99788568fb34ab429b449d8aee12746ae43438da6182436a433f8f8a3e6a078c343067e0e7a027c0f1009e1f62303c60703b5039e01b80e68a8f151c08784be93ef002c21749f38c3e39424afc07f08de4a0237ec6fd282512b61e384ac846b07640eb851d046906360c6895e93d7003c0058174931b00d49a348d7876e490a359c6b30fad234e3d1879b1355230e5048b8b03de25b243ace85091121ce725886b90d6275c6c48a9090d707840f389fa8b63198c96b40b98f5e16c437e80b890b3128488346ef8bbe4c4a130c00304c1174e1da86ee8b4f169c2e945938886164a42ac3551d550a1616982848af31e7c6f544758f6215e21b2c3df06c9051e3dc8146808b11d402242998f4a0a62421c3d51b1509461d48250906f373468e42918eb60a42263c1b3098d20d61d48f688f1715b43c54833877e4a32416c57d24b5207e401886a85ff000c17f421f8f6e087a400c2e50dc91ff63d78eb28f1f0f943dd82ac88bf4c2c22f889e837b1ecc0de4285815a3592141c2b1050a3fa414191128ed71d74768420587863762012c0251b0a081217cc35305b60be23b1c6ff10851cee25a90f08e6b1e6c320472b8aee076a380c4a326e5054e16d81528d9315a43c446a78e8a135a0e6c56103990c1e3538313060e4182189c32d06264402353d121062641a233ac79912b518ae29f879b0ed50a163278de9050e0a147e44615903e47aa2fed0cd223a09247d145f99fda0d8c0c2818b1e2117963cc91e88bc31ee446f432f8e2a0cba2eac5d50bc240b4222901e8bc310ec21f90208bab3c6c78c84371e390cbe16d832e8b631c8438d9429263515e631285790f2614742949237070a18522bcc381071a48dc2908614815f1cb4938409f813e02bc00b45339382125c4d744f189e23cbc837818d1fe113c62788f1d030e4062278c18102fe3d4214bc3e30aee37349be830503621d741dd87850f9a4d3c2038297118113b62bb80708487090c31544d987da032c0eb44b98e4219ac9a044838aea346a23dc2b32525117e0618832872f0ee42aa8fe7072e47c21cdd1f91b9a19c21cbd37d05560c121afc23b054a487441a827486b715d43e083e50f2109c62bb90f31066076a0dec5750aa61e440de879284c30984138839e869f0d3c3cc87a116d90d3e5c887a716dd0d165b58b8f0f3a2e32191c5750ce50c4e193832322050c1e834832520bd0af63bc851d04421e42155c07b007220ca150d1f9046b0e040e5422b876a4f92109c5530aee0f1c8f88fe7285643cc0ed807b1065077e1e287df1ffe48dc31685a2837b17bc91b86090279051e39285e08257019c21740b99d664c6c1c1838124fe48a4045c663285101c62a8849f0b2101be1dd88c280a300f424184250b921df2022c60b00fe114a016c5790e461e32015c2cd055100a6022808b0056014439e874900e200a40168e8913d64da442c80611bfe3934191812a805b1cf40374029811600ac02880450052163c038802d037a0e5c1c8870f068e4da40a38b56805b0e2429583910a4602e4016819f26b603840ed840301ba0aaa016c70f072e0e441a3800307120c5429191f103be00b45a581f113ed02e6001839707120c54291852f1d0e39d421c8e7900c24de426c81df26c236e2016c003072e0e2418a85230a5e13640ef80b91b6636d46eb8dbd005a0c941ad40b98006062c8688e031c1e389419284b880e301c400183970712022c18a804500560144014858f07224e0c1a282130e7a37fc7448e4d01720d7a038c003072e0e240458315008a00ac02880290b1e0e44291873d068e01bc109819523e2077c4fb8b4b03e24da4038419589a206547fd421380060e5c1c483150a560e440ed8147167e2a3c5ae81df03ca1344941836113f1051e6f283131c6101be1cb8391068e000c1c483151d12393405c806f167e4da452a406f9aa21104761402980524da43a4802907220e5c1a2937700de38c47268e3d1bbe11241938d2b00c204aa037c02907220e5c1a2937700de0af4030812b1bca2954744412b80060e5c1c4831507220d1459f937903bd01be001839707120c541c8834526ee01bc0958de5167e077c268928306c204da095c003072e0e2418a8e891bfe02e422f406f80de069498f8597022b13f421640b980063a2471382f31e0501be030850325ca165c94b40298bf6000c1c883970256051c05c803725f61cf41a3806f25ea04540bd819f069e10f473c8ec31b823b047098de50051045639e81470bf602e497d8003072e0e2418a81470bf602e401b852300ee036c00981cb02660d3c0ef843d167e3794761406f828e17ec05c92fb006e04ac1cd83890a560e44201822b022a4e0c0ed806f00ee016c10982a505060c1c59881e712b901be00183970712)) (q (ReplayFast.packedGroup 6 0x58a474c3b1056a23a20b5cef11dde347c0b58797134213d40b680231ded12a62ad857b0952028c1504ef79952328c6398153188905ae68f8eef11be05ac46f8cab09ea008c2b4821b9952328c5058c4482d7347c05940238af6008c10d80a3013209e40b581d89deb1d64374835505b6043428c421b8af6008c774823502d609e410d4d1f9a3e3bc64d08ddf83d22b8a68fc75d0af63bbc408c561244e50ac4088d1f008a377a777c9a11dd707bc5274615875e06a416d86149dd30efc09681c49dc307a45704e83993a1e7c6504e8197da18645f74e6b8ca6329a10dd1f9071a3a0c15041cda362473421c91928077086c01f803b039937a60188e809b4300d40198e6b1b410a0e1418de884eb0edc770827485e70bcc9b642ff85fe09d2747c5bb1d1d3b9e28e930281ff0e4c07f92b89dcb26e40f48afa932b26540f48ace9dc30e342044ed39da62e3c76cc79b17193b5e3cd8cde9da71e943cf8b909da3165c7df4ecf8b36167c3014ecba27a3b1c8e5868723a93b1e340869323993b1654e879b15353b0e29f853d136d19de36983430ced3b06560879b157d25b64b6879b12d53af613d85c704e9027e00b809f010d3ae664f879b194102ce0598caa9d6f00b43be85a29d533aa43d587a30f52344a75ac7ab1d631ea467a4ead994e3aae3cf8caa9d533aa43cd879f19813aa666187a519893a9e1e983cd15bd3a962a0853b14a13a8e2a0853b14cd3a863db88de9d3f1ebc46f4e998c6e4c6a74ad1d30cf6476231ec3c50df618f2748c7950d6a135a746c27b03aa00fc95c4e898c1e1cfe04184528673121c19c848a8e671ccc39f83168603000c18048f39eee164c47991809a7f0f4c1ed9306841f083c0ea4c8f991e317268bcd3f1a2d3a1e3298cca9d0714840434e8180660732372c4af0dc939f600681390399323e6478ceb02a633e2134c3711cde1bfc6cb8ddd04d24a82686c4931a1939ee73d8b170f4a2c6273dc79b0f3e2c5273cc5110b7139d673a89d30f4a275273ac79b0f3e2742738c5791381054e1aa81528fcb15e424b86c28b2b1f942ca4d918ad215e424c8d909cdb011476a472d8e5a0a8a733c013001604e207bc01501ee415a390c3c51d6511d63d88474858f1f0c1e28637058e21ea23ac66708ea501c28e82a30e421c6c73094291d4539967ff82209cc308849a04d099a1232d43cf8cb89cbb1ebc7ff88f11cb2135a3efc7af1ffe077c3ef8b930e424d0272cc71b172539463d58cec9a131eac3d18d088c0f056408c86069c9f1f449e542918ca608e414889029c9b0f0c7e14e4b959a1ba45844e4186ee42b2465d2cd119538f62bc922510ad2f2e30c861b179538e630788368ec31d849354e318f3a1e9c6844e2b847a05a2713c3e1076e08ec99d90ac98bf04240858c5e8edf1514374876e8c8b16ec3224769a3f64a0c4d3450f877e387a128c9050eb23bcc3b4850f04a138963cd87a9197135f61f287bb27ad098690e827506be0b94130428f9afa0a3a6dcc2dd08fd36b63dd8db88143028400b4d93a41e400c2aa81af0ebe15d4235835b26e2257c6d693490a6d0d966c992c506c9387e2aa8fe723e200e470dc3e91a4201ec8794e138f764cf2187c30f0815383e3908df89c17189c36a42978c2e0c540ff8256822f15dc1f183bb0f9a045c14b4e078f623782701c5ef24be11f26a4c7d325dd17d63e88eb6840717d410142118422352215fc3c5057e107487e85c90eed36f61f18dbc89df0b2499e4203886a13bc033820290031d5c30088010b4505de3928e170a4e380c0bb92d70cc6197ca148ea30b45380e172864a8117184423e83c10dfe147c28e862f0c4a0af4110838b0dca022c3c647278e4e1c742d14e0186da48226ffc40524bd37d613c91f89be30eec3da87788efb197c23a463d8c7a1df26f5ce55244d117e1f8845e9bcb204c0ed41cb8fe202ac2af80b10232072a0b0c161235a048c08c8278895315ec254855b035e07648fc82a102d60e449574b4f84722d3a5d2c3c326a505860b0837b235a2e941c58381018e47c48828e54902315ec13c81d910220a826efd3bf0e9212b26edc57b0d760f8c91393f90556076a408c09902d512c61f287bf1b69058e9de82b31f69008e2588167023a008a016c6630059056e0ad81631ca908d613c8234897712ec94c8810884b399c3b641cb83960e0413c81d705420574212881284f3031c13c4dd9a846096413c4dd784b20fa42ad81d723f205942948e551a56367a12cc0c704b1372e1cd889e9b3f491487644258a5234aa1cdc0c71b3d05461dc83e3073501461e3856100a207340208151084a17142564dc780c24acc94b4dc18fa2174a5c5c3e3171620a26dec2d500dd36e62e9825c9b6b0b5491f4db3a61a489c9fc82ab113d36b62c385551052400c0d7875f08d6257c2664da3889e168a416c89f0b6a20b23d9d3fb0f664fda6cfc0c3248a1fc26cdc7b909d9362e3688d898de219826c2c03d2401360601485369af31f1415f4d7587023f9a210c42d085e165c00584209ae31ba494d4d67a61a20dc5f592809acb15542bb84ff0a0a1d7491393f928561f149cd8139277e011468f4d618f7223c26aec9f7083d06f61f781bc893b154424e4d558aee15542c84d5187821bfc6b84d3f9a7e468c6a1c43b238134fe223844123190b1e11d82c71cfd) (q (ReplayFast.packedGroup 6 0x14f4534856714e243a448d88a909261612874c641148543561e390d4a1cf09646eb81651caa23ac0718033038d43961e387c31b063acc868d42b21a1438665493bd1779435e3208c72a1ab1f0c6c18eb321a34b049fc485d8196380426c885d070a38a2700c2d51c01433e2b38cf0a19b1f1c73b50c785322f2282bd22f053140063d18cf69fd33fa43d5879f13593fa64e987a313513f4e4e08f598f3e2712603c61d198115ee2b48caa82a3301c2bd85ab02a1301e60389648c9707ac4d044af895e192a781cf03178e1eac5f64f038f461e7c5e24c3198621ea45434ed9955e187c58a4e8797b618645ec4e2f8ac204126edc1e9191d337e64582b91545301e0f981e9180d0f9e097811f018a032400b426187ce06bc1e1823b01520b141308e2e991f323c3d187ab162d323e575879f15dd32163d187ab19ed30c652c879b14b5301e571815107c20b24490923f0ea62ba25fbc9051b552fc6164823b17e2081248ec3b92156247472a4bf181520b0a560ca870f3e2a0a513c79b130307bc0f489f0924307bc474c1e913c9214624b8b028fcb125c45b416b81d203ac01880b482a305ac3c781508f131e244a581e5125d1e260f781e913c51aee30e8167892e144c42593c282a305ac3f286bb02ce26040f781e9143e2adc6ed80231ade15ec0b68c1f17e2415c0a88bfd02a6306235dc7e502d626e40f781e914ca2bec6ed80231ade15ec0b68ce318ae40040a88c8502a6335a0b3c7e5135e23a43f2816b03de059c3cd879f0d76376c6de8a608d77298c6b78cde82cf07bc474816b0d760f8c2bd81db02ce09e405b8dcd07b615a43f28a5d1fa635bc72a8e87274a1e240198919123621444548a2712420ac49658b20944f0b3c490c0ed09221612474c8e90fca26ba474c7e5110307a457847e582d63fa43f28881131630e40f781e914562b046ed80230af605b461d8bf902a2301c3d28153186122063f28fe902d6220447489830af61e7c24b856903de28840a880231bb630a46118a0b17e523a647487e5130523a60f487e5157122064c381ef03d2289c55e857b1bb605b40a8802320ae30dc6018c2f02a62fda3f2c96502d623a41dc888107c615ec6e681db0d7605440b387e50f2e160c76f852d1e06174c72a80d5274a4994275875511e51f960b58fe911d222043f2857b02a205b46ed8023191d1f966ed8ed90ad215ec0a8816d1bb614f401187e51eb12206490905e8a2714f445488810a25417e0f48b06924307a47f489210f3e2a62490c5690a7a1f940f48fe9160523a67f4816b11d227140b58fe91242431c474816b0d7602dc1f189c10af224644288293219a25d2490c8e9219e417c49050cf83ca23a44a650c791d227142b489c1138624c41d98ea691d307bc4748a7103de07a486390cf21a21e7c50250d18ad229b450984971afd433e1f190cd859e01ba863c53d13da27c424b85790f3e15a436148e9a5e207bc8668a71218e29b45378a13092e194c47450cd87c60edc167840306e629c42b48a6d14de28cc1d68ea69adf0b546b750a783de28827f4c16b0fa2429c7f490c59b7a4bc2853c16b0fa20b5485382e71dbe25940f790c521932824863c79b14dd4316538856914de483450950a7a14e2592858c1e5127542b682f894ca14f05ac3e882d508160db492e81e9214e36d41c6820509263b1454e8569160a22dc55450a783d207bc4f789f113be27743cd815309ea279a834c93d03ca256282fc1e512611e0e2b486c30f05417682b8c3b0f4a30e282bc79b0f3e30da82ac61d24f1413e24b8a6ca00333843d28ce29ff736d41c6925d04093fa61dd82d50ac204142054ed98f3e3b627e1cfc30da908161dc80a9040a43949d24ee387b61d6c7714fd38af6376c0a891de9f930edc7e3c2cf26113f0e38586769f7f4b040e24fb58ad22c1a7d8ccf5277a2f627d1c3b31f45184e30984529f470eb44ee4f9592f64ef44e84f918c3218745584bb98c3218745dc4f7787163822309c613073d3c0e20480d90d753b1e24c8af69d6f1eac3d48cde9d4f1e64862409fa572027a68dc1971a350c4e38783129ccb1e9c7814d7d8d323b1a188c7b11d6d0c0618883009a431ebc7324293856a0a4a421c3e91a410cbe1eb832e8db33aa436c43d187a23a9a163cd73058d022e3d7808a805b1edc01641778f6205da17fc3b51af90b0e856823b07c20b0c99383b705fd0af61f8884284ff1ebc15e4191832209fa197c145065d0d760bd835c9a8f1bf46a34f69879e0f345fe4811879e0f4c1e88ac082d720440b58d3583e607ac4a6481182d620440f989ae902305ac40881f103e634d44984f59991633d462d815319cd34d67ac853d1a6a260a7acc7970f461ea446f8cf8902305ac0f881f3102224c27a7c493192d05ae64b849302d53cee3ad86149e530f04a1387789e23329c24b8c969e0f1e8c4e24f038c323bca63dcc7b277a2ed2780c2b312f5185611c8614988f042c6234efd8c3a139a0b5c16b03d607cc4a6816b03e6260c0b581f3135e05ac0f98efd10223c047618d358af6270c78184a9018e030c3388d9f0702028c69a4f03804605b47818f0593320d4c4c84f0382c626644c889bb12ea1ba416d83c301524f349c64f018f2e1e8c3d488df13a920462bd875d10213bf60b58efb83e6347e0f8893088f70e9423d4163874e) (ReplayFast.packedGroup 6 0x9843cb8c4a8e0f146497884b11bbd131e0578663098e1c1ca1487611f7a39f4122472d828a050c56a451984c224846cb8e2f1b92392c39689211b2e38bc0d7826102a202cc3ae83c7285e504c37e93f92856351c2ce86e70202435426c80f707963114655875b0a7a3a3443783a918e6328c28c8c0a90df2e8c4378c5e9d1b2f0463b8cad181e0ea428cc3550a31392e39689211b2e392c71dd42f0b3a0f1c3ae83e9035e38ec9fc80f71a8d392e4908d971c5e02cc1304e3b81960b348734dd784b2375c06186711b3e49141c180a31caa05a49c44e2f84c21e5c6f1c3e31b69375643792149b93360c0594d979242377c1308d8d87721e5c16a840b1c5e363228cc2db047214626c6c1e91d8934961dc8b4698bf2ed45df8715028a24da490c92118be3baa5d1cbb5065e2e8a62fcdbd04c207bc8644b5987821bfc23e836905ba3822513cf771b2d1cb6130879702a2160439687210a0d1cb613087970e5a378c059481b8dd23bb222bc8171036115c28d4523878602a416985231dd20714404811d0a3a09e4876432b877a06c41f4836905ba4e7472d83150e060cac180871f16b126567128cb68e5b09843cb872d0c6e0f149df8d730e9a4e84169838d09651cb613089950e5a02ca4cac99503de07a44f7499584c2289c05982610e5b1e5c168c2d11ff509860f982608d531df43d8872d0c5e48da288c3c3015238ea19ac77d0f6220e443d851d1ffe3484378878d0cc6168a130c2610d5207bc19a8511132a36cc527499582a21aa419a8511194a159c29e8c5f1e2226542c24c5f84c20cd444f80c302a21aa42888eeb0afa0fc46e6930d0ebe14543db8e890102385c4f588372406156c77b451184c236b428881ef04c2159c0a888c10a7a317c8278585117a241453793bd1425317e3df8c4b85aa214626b874508151446130815103de36b453443358d523bc413082ff04c2248403e815104c20cd42b3892103d212c4324851110a20ee42b381e9116e2c5430e87bb25de05cc56e81452141144629e8ab115423afc557433585fe07a4556910309622c3c30e849700fa2c449de8909121a2294454853d0b0a144c2888089274a42ac0808b091c9612fa03ec4b107720f940d7875f0f6a4efc9fc9227256a20f45d8925f00fa36341cf833505d123062be83f11b9a4c3444f81b10ebe0eec6ea883d0102230235fcc5f146e043453946a998961aa41308eeb1b920ef40f480a9038a117c57146a9989607a477583c304c205440548e9b26aa07147338fb1261a349422f80f5006618a47888ca50ace086a314c2d31d1a03b431986290d7e1aa40574fb1958a2b9c5728d5b15d9312e13082cf18953afe24b8ebba65e3afa71dd30d113e27ac0fc81c484ff0ef43d786ff08fa3ffc316827e9c57125c6764d2581520f0c9868e9b13d63efa625c3b7262130061678ae884c307cc1304ab58ac21d741df8ab497e30fb48784b33819616ac12c84d90a3a14a40b28d2b1065148e05483c31b9230040e282590a46047495c8b328ed70b741f481b10ed608f41de87031d752ad66c186ff156a4a9a5dbc6ff06d2398a5acce2b11c12ad659983690c1a493c6924995917a24148704457914a115a361c715274d17d61dc93ce8a570eec5a342618bea14ac1308cab02a20ee482f8995032633c45ac856719ee1b0c913808917ba187461581670752236462e499587723f1c678856719ee2d1c361c49717ba22dc67c42618a5617d429e81510ad21b0c1308995092e2a7e6528585117647dc86b4995991632d4320871510aa051448b8c4b0fce200c90a8cae923b36fc45d42618d8615a429585f50a7a377c12c8f11194e161445d88bd23ee24142bc8c0b0196136413081651bd64382361c5690a5617d429e815103d224744ca83e3153e125c0c986c30b0a22ec8fb85790c822ffc5db82c9116e01bc64646c382a214ac48e85f507722d6454f84970ad214f436185791849064e1f180a910120b3c9d2851d15d237340c981da953f322c67686410e2a21540a289170fce24dc673880318b526562b4853d02a2265424b8a9f0b0a22ec8fb85790c822ad41f082c917e22a8c45b806f15b92a7e0a88a96932b322c58786410e2a21540a28917132a1f9c4018937161524760f4852b077215a42fa853d02a23f1c54f8259227a247471d84970b0a22ec8fb8579173222dc5a38c289c770ee46768bd906da4bbc3e393090562309c2b4853d0472339c7d88cf5094e242448588b70762187c6ad88a51092095462d808908c23ba416e93b51c752a7e7e383b90ad214f458184970b0a22ec8fb8579220a125c54f88b7227144f616480cb21cd44e65a38abe9f8f0ee47e34ebb86d21bfc1958e5b0e3e05a498e452b8a56389e0f78a708a57448449085f51dd6159c29e81ef0a5629b424b8585117647dc874452b8ace06c429e8a6d092e161445d88bd23ee24142bc8a21059216ac26c852b1c4e284c9de8ebb14dd44860a881ef14d1444e16483e3047643c2882c2c92611440e0f781e913d117d62fa8b66a1db076408380e2a1cf0fa48fc81d70a3a439a35ac6ab0d6a4efa2fac1e902a20b5487683b90fa249742fa923f1dbe102c1c692cf040a2a5c8818e2f16322b7442a8ad0a20707a454e81e9241a2a8442a8aa2a1db0b540f781510fa2102c1b690eca1e3032c71484d8a1db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x317e4cc87151379312e495871512692206440842c91630efc4b3811d04d51ef63de86631c1d214e4588852988743940eb45238046148a607c4f9022d297e87c827c86070c0c73f4a3188624b7c8f6488182562202468c92d1346043c4c748818be24bfc1544871a22a44642308f9c902f45747d2846122dd1c0e2dd86430b3a1ab2354c35b0aea11ac3af81af0aaa400c6c9937112be505a263c7b911e217842aa870287d7152473240afa77e18bc69b85610efa0f1c0d7875f07d602bc35484c68e0715f41f8875f1acd064e75b8c9682f305e40c9806f01f6054437e870305261cce1df875f07e215f4288930d1b9a227c5f589eb0e5e480c69c808111e21ccc3ca47038dfa03ec38146fd82f20bfc037417980de03ec0a886fd02f236cc3d788c10e0707cc0f78a4c82f31bf403780fb02f201f414946fd832601bc3af80fb02a21c0c1f8857d0f12227c0f98dad0dfa156c41b8e89120d1e2607d88168e07064c03780fb02a205cc0bc81f303d22bd456b8ac715f22b84130815309622bcc57b8e9b0c922a9c30d87bb214109860a2814315ad064e037819304c214940378261032636cc0f980fb02a2375c6fb86fd9936327c6218d5b193114969868259113e059472a8ee904f10a4e0f98ee0815f1ec43be8f290b2e02ba130c0fb1101064e03780fb03e607bc3c48df7149904c60988a31021a297a098c1090216313a057c663015d01be07d8ccf04c203ec0a88569032601bc292829303e607bc64d8c71149a215436193f91886129c0988c98852703ec130806f0a4a064c2b481f303de07a464e8a4d15c2489ca1583e926aa375c04c8f1117764a240b4858503ae136445d80b71812213c14945f581f6325a292c7a31d0501be0c9826101f605442fa83e30a4a332403781ef148229843e385d30f3e1c0a037d3f9244e50ac77c88d900de4b0406881d68beb098407d81510a4a17d437e879f03d22bda37ec56901f607a437e87888beb07a457a45258a56064e2b4826101f6054429281f303de07a40c98c9b240e2b845268c9f0bea31c43208855028a1c5448b8c430fce200c90a8c988beb32742b48dd719323c446ad8585188622ec59991f70af230220c9c0fb04c214942b481510bea21c440b8c0f199233340c988d10c8231f2607ccd91906190442a81450e2a245c62987e710064854669487181f6333443880fb0bea205c7e3913d11a215e460b48d1922a2414863487181f60984665481783de29722fac1e901f60984292856902a21e2457a85f50dfb2b5c3208855028a1c5448b8ac70fce200c90a8af28beb0ee457c8af71f8e2a9c14c890323ee15e48828ab68a4b1e7c76b42618bea149429d826101f61bf466345f58a4a14fc2fa46c38c82051436145f581f63332292c0fb0bea205c2fa85250f2e098407d8ce30f5232840f48de315f517d6292879704c203ec0a887a30f3607a44388561078e1de45bd88390dce234473b86fd1b7a310c64c8e3b1dda17d463848d181f6098429287a303d2363457048718f2e3ae46f18af88beb0cbc43888aa8a4b03ec2fa8525102f07cc0f48ca11b7a2bea292c5f504c2360c0a880fb03e62dec29288d11c7636f46388855188514960f481f301f62b8456382d510aa14941ef8ad68beb07cc07d85f5194209843e88de301f63b922fac26101f617d44078c968beb03ec0a88b7b102e17d46b78c428beb21542fa8d6f18e117d62fa8c9f1ab6375c64c481782a203ec0f48b7b15c22b1c1dc82d510aa4c2456b426183e605e407d881703de29345328dbd04c124863cb85d2902f44840bc80fb03de29345328e011b822904381c8551461183612080168a5b11f437f83c11ae60dcc7bb8e6e84c31e6c53141798f1203ee0f982610f2e14f40a880fb0a3205e4296860d1bc215841e393bf0dee342473b8eb30c2e1b9c9fc9227285604049608089194e1e7c6268cb3094e12fc9aa84d9114e2f1c60a884907524f0a306c17904c2260407d8179194d14b60bc8eea867b39741f888f109ae4c3470180bb067a1c0a199ca570f4a2962137c817115a24da0bcc519036203ec130879707c624843ae83bb181e3b7c296826f277e1bdc9fc92270b86034432381d70c1a0e7c1998178981f05441308921181e14643cb88c185ce2302607c0fb04c207bc536879f1411248628c80fb04c224846d68ed2924303ec13081ef140a1e94537451981f609843cb853d02a214649788921078e4efc37b86e70b86303c0f493f915ce4d540808aa50c8e18247108eb325ae2b145728ad507523bb41aa82db2729303e130879717470f94739807c93031e94654492181f609840f489210f4a2a6a490c1e91531206e1dc92428ec32bac3d28aec8a33417c13080fb1242376c13081510a321d8429e879f0f2e1bdc37383c703d2236477c8acf16163bb4450886925de0cbc40d476183d21d82490c26101f607a44c0879f10df07bc4f6481b95b61e7c56f4761961e1e7c5894707876a4bba28cced304c10e86542879b150503ee28c87070ec203ec7038eea81f71464383876104c21e5c26b870f11e2355c2be83f103621d7c29e815103de227c9868dcd1d1204fc6ca8341106e2fac4f580fb149e14442ad808124060e7c1d0886f124222846228ca91036328a490c8ad126e328a437cc0f178232dc6248c77195a0f5411c8ef48ec3) (ReplayFast.packedGroup 6 0x19041d78239122a245c1bf87e7126e0ca4190822f22fd225627e8ca4909b085c52742978822119c44a889d10f2213414b4ab59ae602ca4d7c8bb117a47dc482864118f631c2490c11b12e62ad449089ff156a219403789c510ca01bc46c89c310ca0f8c1b98dc1180239c448a8905135e4ef44ba4ab5934201bc52fcb43149d29562b3858493a315e4536497b8532266a4b9c1ef12c924964b8829913512166639884782da3292360c0ab0fe2117c019804101da1b0442c40bb8f5e157405d48458f6e21d4110876b8792020208dc11b1689027e5d288091c9a0464290809e8ec715a4329861d27c118065fb89148a4b02b431c92870509046e08d85250ec6085c30047638e5207c439982110f12249a399c06f13051ca627e81508c0307c45104525823607c45a18a2088c3413c52e427f8ad229c208dc461023609fc08d808b07821bfc3d7877711e238746ff411b94aa046a170c7891a3d046e08d8e2f02a20844170878909cf1eac3d489d085c305e468f42118a4a1cca08dc57d07e2046c10887a905c2054414f87330f1207c449d42e184221e5c25088f10cc60fc42c0821f1d420b8427342118afa0fc4300811b913e4c346e680c30236204c10f837504211806300817902a20a7c3998d1e8c63159c4de46018b02128410f8ea10f6e166c2cb84e78c0218c436a8a5f1b46141a230c461108a3214273872926aa3822394c84509ce1dac1be81f10ad24d543b184fd0a061ca49378a6d123622a49e38a5c8ed74d540f887630ed605e40a8892f189624e429e84970ca61e0a422cd7309cd1ca62bc8c8b0c8229ea273c4e703e24ffc4ff44e787ea139c3cb87a30e52376c7f447298782066c7038d8303e224f2273c4e70e5207c44228179137225f449e89d3074a1874913808902cd21160f893fd14e11ca60f88d7702f2360c49e44e78e5207c42b486ff186205e40a88925156a12b491386170112139c1d288472812272c6458dbf1089139e2b4897312f6125c27349258ad224bc4928939092e3bf2618d3fd1c1d1ca60f88d771b06148e0bc892288c30fd423087290f463aa429181f118611ca60f88729042e27fa394c1f103e6118471d89d5127a14fc1d3852300462d0c4e989cf1372125c2b3932f0e5138ee0f881f308c2270c71d8e47074e15a40f989af1d4e2702723d1f3124538ee29189309c6f43a453440ff815a0ef431c82d301fd11861fa81f303e211843d187a91862085c4ea4e0983e229c262fc0c3018e046c18c8e0905be033c0ac81a488c3118452ac21703e227fa230c1f3138a07cc4e1897503e638bc77d83bf1006054411c82b3074a14fc2b489af137a26ec9de861f02c6295425389031212242c1a881ff116e47dc45288490d8e095462f8461276a3fda717cb431df5383e0f98930842f482c9f180a30132085a704c4a11c8d381e3c48de100dd380e38a8641222224da50dcdab244a1cd2506ca1b0c8228326f7d32f1cc909fe1f8827e9bb701bc2ae8e7690eb1284056863910ea0a123f5c15d102902060d8875f07e223c426b889f01024c322a6c0eb01c6128405a42ed8a9a1d641d4808f1bb64ef4481890d10f21fac1764de3894202ac074485d87c61f4442e4ddb8c3e023c71b93bc9bab128486544a9873612a26d1c48924d2105c6d1425184a222126e4cf6f1f0a10e47b04659870619626dccf55031240726d3c0d9113d020604090489b2f035444f46c18d561b044784d9380c649840234d8d80d605c2386c7171a5a1c32145c00d00160a2a6bdc00d1af5297e068889e8a4f43f452f40ff83aa09ec105838d047a204c0ed81d70a4e031c08d80fe9b17165c48880649a4f0b3c6ee42179026147c28e81db03b20e2c063821704f117de09e85f705511df672b81a48c770dbc23f42218aba1f0c31a87750de2066c1c0863b0efa08846f785a2865f15b41978715028a3752152c23705491c9e312862f28521c9c2574d1d8f860b342ae8635094218ec6c58774815f1ec40574a2786e60eec73786ff144d2c06580818f030a3cd2580cf57030641ca04bc55d07761f1c04b8778851326fc1448b0097270ebc9f5466b8aba433205dc4d711e21c6c05d85031b4d10361f787af0c7619ac20683831a3a2e4c12185a29a3b1ebc378927e8cd716743358e60976f0b745db466586ae231a01dc3c70ac248b401d437d86ce0fa46dc42298ac20f1c8f89227285e349c33280c9045200aa14bc2d906fa0f0414b8776827b1df415194070a3a04f2431c2f910bf08e4159886310be212444282551a3a11ea5acc7c316b12fc608d81a4916b0fa423f486d916a21b496546ef858a08ec3774235858a08ec5f8409f815209e411a815d013d35be09181c6918f0f4c46347718ee238225f8ce3317e1359e1ff8d669a7334e48a64d6787fa447269cc3f922f519a61f787af0cd10cf63d783c503620cf2690c4950225046e08d8129002d1f7e92f92d68cd31f7c28e94030f2219a4690489b875a0ecc49448698c3e21a49de484b9136212a4faca5505e216e2434c9f512150af69498883109e21a415e4d37856203b2263c147098d34263dc914c8bdf194c1ee41bd878e06f42f74c9f993e3c044d44c9f856e0ad44b845ef8f7215d464f838121721e442f7873724be0cfa64fc5530f7248dc3bc84050e6e497c5d74c838f6e385a5d1c7b51745)) (q (ReplayFast.packedGroup 6 0x1d6443c825719c114666898ce3056a126430e847d882244a406f919086cf0d9c5e88bed1a1a22fc69043c183ca27fa1b8c5191c42073c28c8371078207ac0f2856b0b02235437f86110ffa1ebc6b1808b1aa211f41ba851d14a213f46af8a57147e294c24b814b0b0a22ec45689370e1e1d5c9b2878c86e30bac41e87b506e24ad4325451983d607a40e78a2714462d0c9ff8803133e26b40a889a313b214644cb8ab58296380a511ca27139f07ac3f749cd87164a8472d90da937322ec45e91f7120a26e49de8ad715ea190457d49b995ba2c643208b1093671edca0348d997ca2f2c5f343679d022f420adc36702b5234e6618299198917de33387b10bee4d02407c0631c851efe2b58fb486bf38a41c2835e8f0713640ae81590b5614a471980cb07da01d44098c6b0bd90d7e714835f01c519b63d489c288a3255c3d489488483273c3d189a4818b26cc4e693bd12f102763c187be810f09040628451013a021a2afcde700ed0a6e8f7866c844f157c326883281430a6c11380a08feb01bc7f440b3a5b202ca3b8c8d313891a9e3a986a68e1315a4867422b86e608aa37cc4531d9911f63d7847c8d9f47948e084dd213919861b482dd04761f5c1e0855d0ee24a9a306c96f0c8225f22f6c60d1c450d7e1c987f48487191c9d585368057128416683c10c6a37f438486f90cc2090c01586cf0bda509a11dc0cb07da06c4162823b077a38d40568d1506bd080e03582028c9717bc1be80ff0c96203c55a81e51446248c32588d914460bfc73a89b916b221942b38ec315812d6617f88d91cea22ec45e91f7120a2d646c786411f2a3f244cd4b5985fe27124dcc8651d8639d42b389b9136a363c48d88a9158314cc2c24ab5944624fa325ca230c96288c52fcd35129128a63d484971bdd288e9788a2305fe21940374a2383e607a42c0819b01f62b82398c59b0b2e1cc24acc9470c8225623cac53f0a8224ea273c4e713521e944d547618f2a1eac3b049d98ac22eda2f7c5ef16f5262e4c581e903ca24d24c5c95103de27a24c4c23904ad24862b48ea684af4ef41d8861f04ad245e4ec89f113da0f6c11743a195821e941d048cb9ce227122f7c4fd0bdd227673d8b151632364458642d985b22c1a2f7c5ef01fe2272460c6d10da617fc313489d82a22194978488b92ae07bc4f7486f90de255243cc239056a232c14c42d98ca62c0a12bc903121621e442482d91a82095a28cc519134921363d48cee908b49445714525894214923f3c53f0a8227ba3f2d2a901d91f8e02d807681d303a499b80ec8f7f3ac465347958ec21ea458a47838f4a1df63d58ca88ef707ac0f28a528ec707c44f445ef8bde03fc57f86c183d632922f7c0ff0bde1ca40f581f1168627922f7c72901fe2b8c0f28a5e875f186c1d885ee82cf0ebc30e808f02cd0df61348bf2803b105400e84bc84d30df407f82690bbe2ae40f28a2084d32ae40f28a210ec60bfc13486b720ba2ae42b5877b0a7e0dd424784fd02b61df43608783173a483460e47838a7e12642968585123a2e52360d05d1872308424986c08efb2e6c2968c328ef709a43b182ff06ea30ec55f81e51452123c09293a5101e177c27e815b183e022461b905d173e30d4602861d092e1904289891a84d31d8c1348a268ec72ae40f58c0a8e871e943f24733876a0dd40928e4f274a0e2c3fa466b94523be4511415b85ba0efc09293e302b61df2296c53f05321264997437d97e61ccc1be87970cd61d8c4c3852d13121e6c3a1476386e61e943cf8989107a262a335c37d0e6603fc0f4866b05fe3b02335c8d90cd61e221bec0ff06fa1cca3a1c2ff13150df64c186fd16860df2399c0ff0e6625fc0f589428e6707cc60546639ae62d621bec1e903de276a0cdcb4311a9046e1e0819a81ff046c07f866317e6085c1be84fd18160f8c6f986b708e2488482e82cf144230946138b9917fe30a44458c2a8d83159c5d08d871875198e08d80ff17e61b0433182ff0e651b064c18b43214d198e4bf80fb1811158e98681590afa227c3af81b11b5a1eec68784710ef6140c74485631b6102ee2be81b1017518ae986889f0186204c03a81590afa0fc46e681cb09420b7c07682d5108916ce3da88c088b31efc16a857d09ae102c25085b30cc61efc68787431c150ca625086c0864307bc51942979bae0e6c08f81d71b4a0392108c79f147903fe5a2811b01fe08446f98b668407080c9ab8794842303fc08d82ff13420bfc14b82111dd50a5e17f80231dd503fe08d892101fe2e0c1ed8569064204fc1f18371076a101c3cb86a30a060a5c3c38b7b122e1f9c49b8b7886430f8c9108371102a030c06380d517e10a5e1be82970e2a2d5a14bc6a316f503fe07f8caa845f0ad43b140ff89fa03fc1be8217149e15046398ca5194e1c543cf865309321e0a07fccab109a03fc2818ab50f2e0f6c3ad81a906ea02cc6518bbd0dfe35dc23e83af0472325c30b8f4f011e0a5a07fc895109a13f4a12837d045e1f0c19480ff0a060c82194c3750a0631cc6518bbd19520c8438a86410942245448b89050fce18ac50789370dce185c09f8c5f03b2075c77387f3254108be44a884d09fa50941be8503045e03fc6b983218a8231cc6518c9719521904253891512361f8c48288a9141e11642c2422f86ea0df41ed875b035231cc6518bbd0e2a) (q (ReplayFast.packedGroup 6 0x43c25385b90352161445d88bd0a3620644518fc1097a11741b8c47119990dae147810f094e16e4351870906d622f42c28ccf092e33dc6de8cf886d70f8c40c836b23d623dc5f7436b88e2338a147c6a30e120f8c01580ff0f0613640658e33059204fc0758491051e380c61f428f80562ecc62b88b711ee31ba131c26319560dac423802b051e325c5de8d3f0eb631cc30a8c0a86d71884652428f81fe1884624426384c600ac622810f0eb6129c2b381a9051e325c5de845723d50a3e2c288bd192e2ef440c91ea84c7159c0158ca1178e31348f58819117a3432116c36724de00ac519828f06e20dec116827f080229c2116c15f06d609641f1846105aa098c6db8383045910062c288bb23ee1adc062437b86ce49bc14786a314d209fc53890e9123622a42c286b708c10dc613f878309b2032c71982c9027e03ac24883710d46282c2388a7c86e30f8c50583711c0623dc524437188e22a1a147c36724de0dec2009423016e34442b2815f14e2284c147849314b90a3e2c288bb23ee213c1b8870f14420f6c11c8a4f05660dbc147440186f600ac5198a711426100444191f709fa38da200c3a9149e28842008a4288c70ea450f8a4d14821006159835325250dee0158367146618843c180cb1c6629a413f926f06f60b3407584910b0a22ec8fb847c86f709fc93784610b0a22ec46291f71112123c8748a4b14b62a141a983cd08010dc63638a4e86cf0d9c4ff8b790d462dec1b880ff021e129c2dc847117010dc63c184d901960b240ae815905be038a1b3c9ff03e22d9a115c2b31f6d056e1a9847a8253159c65241258ace29a2062c9d1144101ae54f8b6e805701ac2a0853b0a7a03140928b4300d6150429d853d018a0494015858111aa0bac28c412582f224bc40189b080570bac062864b0456049440180c500d6150429f802b0f2a07cc52c402b85d6031432580cb1bf62584092880300d6150428585090b020c3401586611df628fc4968a5b0d86294a092c0c500d62d0c175864b0a7615042858509126607cc75289611bf6118c53c8a730d862912062c06b0a72482c2818ea280d704a4134812502b605e452f82eb0252192c2d5851d019613644b083ed018a0b340ad815104d216041b383bf1666310c8f888b1020e203c03580eb0d661abc40f8d1686cf04a40ad817904d2148c0f889a086bf032c26c82cd13d62fac979854c818b04a40ad815102f209a40928581018a25044aa89511296235424b85670b0a22dc45d895723ee27647108958818b04a40ad817905d6192c13480c51666085e77d89a0818b04a40ad817904d2268417581290c9613640ad815117d616ac28e81790a6618c44b08efb106601a410b858502a205e445e8905018a0dc41b3421785d6192c2d5851d12c23bec1df80cb0dfe4a9c202924d179a0414731415b825209a45a18efb1ddd04a613482eb02b603fc1f6837b042e1e0c4b084d9019638cc384815d02b204a416f80e50922161445d91f706be07c4501847da1d228221afcb6f21ae3292094c15b05d603fc23e83ed09b2032c166815902ba38cc1af81290bd90d7e1f684d90f06032c16683751c660d7a23ec15b05d603fc11983751c66258410b83ed06f609a439981f10f1a118439981f10c9216043eb87090b0a4d8c23e905514b91e362c084a48e671c247888585117a11f448288d3135e1ccc65b423386ea13640ae85ab0a3a38cc06589611cee1bfc95387c3080a4934731823317991cbe2d5851d1cee1f0c252447d917647dc23e81f1091f283450b447d978e26bc5e0415b8f1a0efc90593e3091e1474051809902b611f41ba87b709fa207c729838b0e5e1e4403987412556345a23ec1250f1a200c9f1848f27fe09a432484fd103e1ff423e8af915ee2bd443cc5670a5911f6044849308fa4ef430f8513121911f658a8aed161a187415c847c8ffb49243fe415b90f21e340ad848f27fe049427e92cf1372161444ec49315e121e63c6815b091e200c0928ab315462aac553856909fa2ab448e8d0c8ffb2a945588aa714522aba3dacb15092e2be23b1c76315dd1e36092826910891d8e0f889f08ceb27b40f88aea8c232bb40f889ee8c1b1d8c573426985d609a428cc22b0c950dc645d88bd23ee2414306864112f626721b3c9d313aa25f482b8a5484d30bac13493c501fd09a635b82ff05d64f142f7826906ce04941b88a990ace0a6448191f70cea2a721b8c567155e3834559436785d60d9c11580fe86cf0bfc09282eb278a289c35b8503113a09a212bc167122d04960f481eb06ce26841ba83710eb214649f1808924161474092836716860efc12b81eb0ad606ac17586110a5a1e344d9826907b226245b2478d993a15ac78888b68e6732d43a18c9a8c230d9c0f58b1e86e30d9c1b881eb195114660f581e5149e0d9e17f825783d607a412b89a106ce200c12b8b4306e207ac28c815b09fa18445df8c99196231d450d8cac8c230d9c1b882570a3213f40ad81eb194a2ad4639451990062d0c0f5856b198a2f1c6508cb3277a24344548d0c86cf07ac0f28a4f04af0bac1da837304ae4f94325425786e20f041b98803076a15ac0d582eb024a1ccc24793a501124f140ad82690bde207c1ec82570eb638346458ab51a022f844c48cd284af022412b8d051a0621e45f14257811219241b382390a32) (ReplayFast.packedGroup 6 0x9cc0f28a0284e70dac1dd876506ee23dc5a3883d27ca0f2c13983af03ca29d21d7c1e519162ad454242738ad614f424b8585117a206413981e50cd608bc53c4273a3d627e455a8a0884af0eec1bb8b47107a123a0b3c36b0776048c00e802b04e60dac1bb883d02cd089611291ea82cf0dac1dd8123003a0ddc47b8b4727ca0f2c12b89e71616059c55d425784ae27b458b8adb1e762af212bc61d092e095c8bc89da84e72774567816706ee4f941be412386d61adc25681230a1600ac1b5851910ca477c1dc827319a63354476837719ae4f941d78c1884e715ac1b58865199a09cc505451990ca477c6298c5507722194476837718ae4f941d7837c8a17048c1b584ad10ca00740158ac715e62be457a85671d8e282a091c36b0d6e12b4285801d00560dac03e92cf10ca0ee454a81ab1a4a048c28c8cd319ae31fc1bb883527ca3062091c3a9077221941fa8c8119ba0ddc16d93e5024514661b5802b00fa21945bb8ab516a9142e015836b00fa0ee4432801d168e30f45638c4f18a22ad462b448f83ca123a284c10f0b9d12b600e83c187822a52247ca3d146a28dc55a8a2c88ff159c2b58ae688fb187c603436b86d62d9a231cd71277911761a98a8e88af0f349a54425896a3b5220ad3f90232489c2b0875d035e5044a17857f008a167c6d844018932329a1bdcca91416328a1b8c1eb16090dae0f5801d15290d9e16c8ab885db1edc25082cd0cce0a8c38d88c0857b00745544263a3d620745c9422b80562e9a100c80d070a17da0d6c1e515c5058e3bd860c82c3492c0f581f113b9056e0f58844824b02e4092414d85b60d4c47e4149a3ee031453841258f5e23c45e186090ab1048e64d8c1b0d6e21fc66c401d8a060072088c1f1194902360f88caa803b0524092801d1b6634f4046815d01fe4c340ac889f04f2048c1f8857d1b9a39549d2811119d2328c643835302c62c920a4c125039602346634111824a0574611808d803a04946d6808d01fe34f43ff8db3022230946528cef17aa08ac6444111824a00749868159113e09e403a83f10afa373472a8dad011a03fc0e5813f1a7a36cc2b3811102921244076814d10ae240c45689370e1e3a4416b414d892633320a4c53b0b0a282c4628bdb191a32a4444815a8223159c092801d261a056444f827900ea0fc42be8dcd1caa36b404680ff039634f46d981111852124c50541118ace2ff46048f69183e0d4c50587db092234da046c961003900be1f183b90c0e50ac6f582790fd500760928161003a2f4c672812504c60074017826b02ba03fc0e583a9011a33ac088836b120504461ed8111045e36ac68086b7196104468ef8c9919aa1adc14c8424811b098c00e8471194500be0ae8c22803b098c092815d02c21c240e5801d01fe2ef41f186b711ee2f245ed8bd9092e282a00ec263024a057407f81610e12072c00e8367005e33c40468857120647dc4ad8ca50d6e33b2046ccb706f6336a017c16108e2329200ec263024a09ac15e8b57094e14ec0ae80ff02c21c240e581b7039e05ec17683710c82380c48a8919029a052445189051dc607d442b81ad104a33343ee820102221054046801d005d0dc66558ccf19f21adc3a18cf685db129c29d81610e12072c9fc8471020232ac32089151236228c45484bf0b0a1b9ca098f10857b0494135815d17fe098c092815d18160ee41f186071856380c09f8b8b102a048c13c4263824a0af45e9826b02ba03fc0e5816104c632446168cd106a60dc40b18cfc84c709ac0ae80ff03962cd41768c8705660e8c1a982631a0a058c66b42ed82ba09ac07f93f9244e040404482ed190d0af6591812504d6057407f8161057a0d9c1b88c8905663edc677437182ba09ac07f816127f2489c080808905da32221b3c15d02c2309215ec26b02ba03fc0e584a7057a0acc11c836706e231f464689f502c50dc615983a304c63edc67c43678a76057407f83a304d6072c9fc92270202022417683671916504ca0886e70c2e12fc425940886cf1aec63e42ed84720acc1d1835310be11ec17c88850dce48c46b684ac857b09ac0ae80ff03960af41768c2b182e2ffc61486010c810bb6253853b04d6057407f93f92826040437384bf11561fb417c8bfe84d70574688825907d20dbc28e847f07060b8c13542bd984e0e8c15c8c2b04c62ffa0aec5ab09b2032c28e852902ba056472a8d2b1ade005a147c3cf07a628aa116cc410c82318a092c367045a1ffc092828f03e216042b18ca2851f299c092c22d06ce04940f887ff0b02158c5b34125845a25843ff836724de049469e8581051e158c527428f81fe0e8c1478a13148628841a982b302c60af43d78a6e851f03fc1d183f5143e2844520846305660d4c4438fb7057a22a453187b108c21612116c22d051e07c41768ca30d463392176c28f03e208b41b3926f19d6331c65181a906e203fc5e98c2307b608e40b382ed19ce36f467443718ace1e0c0658e33059203ac248858511760dae8fb8641190d0a3e1168a6684c70d4c463422d86ce49bc11681f104c61a8c384828f06e20daa1bdcc3517ce0f6c35b822f1a0d0dc63518cc906e238ac5ea8dbd27ba33ba1b8c585117a20648f58bd486d71a8c0158c58851f1a8c38484a7051e043c2dc836b06f60dc424b84710d6e33d21b8c10f094e16e41b8437b8eb6)))) (q (q (ReplayFast.packedGroup 6 0x8ac0dbc1b700f9071600e8875038a086c107807d09fa3d3c2bd85410b0a22ec8fb8cab1952329439a8c728437083c571801d0f8620e428e821b003a13f474c87c3057e20e428e887b0de23ffc1d7838d047e076c2d1933f0bfe345a10dc075075e0e3411e8de4838b0714107857b003a3d3c57185031952328c505822a841f07c403e41c580fa00743e188390a3a34440dbc1f115c506867358c0a82b706dc0f28674818b038c0ea8075043101f60d0856b02b600740629247015201f4169850d01da12449aa85df05a2086a0d0c15b00fa0074062809f05a22b8a0adc01d00fa0b4c062850d015203b424881eb07860d8492381c525064d542ef809f02b61edc1078ac71596104489681a107f24572107c01d018a027c2ef935501520f0c0e2924706c201f4169850d01da4a0c248880903d604040ad87b70a3a385c1078123003a03140f5809f248e2bf2107cad115f22c3456e841106a606848ae415b95922c143df8a0b15f9031603e86b7149e007403e80c5040a1adc0ad420585a6087c44f930d018e030c319815910264e7c10740c580fa1adc102807d003a09cc11580c514ba09fc53784931416140c53342738a061492102c27313c9052631c8285095a02b426740c580fa1adc00e82d304fe007431b83c50f861ddc3788cbf1ffe4cd49378d73058e0ebc11f85a30bfe1b5436684910c9e031450483db1a45031650e8a2b051e348a03ec01d018a052453680c5003a01f40a4c2cf0bbe0ddc574838d040901f61be814900fa0bac00e80c5076e0b3c7578e13057a0fac2b583dd075a3a9c53843eb93de27c47d1892087bb0524537437d803a03140a4807d05d60ddc1db82cf1d5e384c15e837d14de14fc1d68a710ca60f7430b87e1015a27f21bec2cf13de1f9c4f189f11f4602b42bc87e11aa6245215ec2bd144101f600e80c5057a0b3c709814906fa281c29f807d14e10af600e8e410189052600e8d27018b007406282bd26aa02a42ef83c3038a491c08083eb188a052422b8caf1982173c27e8cb488af00749aa85df1012311464b84970ad614e475d8ca88293052457183eb857a007405483c3038a040492385df26aa052406281eb07d6115c58a8b0b0b9e13f45874457803a4d5405485df248e0f0c0e2810103d60fac22b81eb08c213f457f446183d6159c2898b0488af2be457985cf09fa2bd21f5c1eb15910af6527815b0293007404f8a4f003a027c536801d013e052469e823504560af419e8a6f14420fac4878889056e115c52142bd803a027c06289fc8293007404f8a6d003a08d404f80c5057a11841f581491205118600e809f14b90af600e809f057a031429e801d013e09fc2308585003a027c11a81491175126624c8a0a818b00748f98a4f003a47cc0ad8455003a47cc15e80c51a7a140c527801d23e608ac11a8a6d14420adc5338fb71485103e207886e8a27152451445118f4a14b2165c2cb10b9142e8fd852685134bc4144430387260c0a259c56d0d850cf619a833c840b0b3c10244af813e144222bc3a308ad089e4018226827b1ec409e44ad90ea3752168c7d105a1123e0bd86fc88d31c74257446385d6192a209c2eb0bdd01be0bd806e82f305ec0bc40fb88aa03ea1ecc17b0f110ebe1e284b281ef06cc07b40c594da1264281801d045608d415e80c504fe0af41b5c53f0b09031645d88bd23ee2414062885714f10af615e81f1192e095e0f8825719510af652e825714dd09ce0f58a4e84af391400e422d82c208ae11a80fe844b035c6ce416783a2419200ec50302ce00745e9416782ce1adc1b54167803a2f6400e8167044a095c2b5822b06d60ddc1dc93e5045a21941398bdb075a3a9c5cc4273979e38f45cb4257803a08941b588ed17b908b61b5837707724f9443288ed0f8e4efc47b8ddd0c2e0f2c1588b2716562c6c590865327c1089600e816703ca284a0b3c01d0579048e73c8a0a803b13f400e407d8ad2383200ec36b0d6e0dac11288ed003a15ac091920d02ce01f45c64167803a15ac09184970e8618741b5807d044a09cc59d86e1172100760b3822500fa048c1b5801d11da06dc29e83f502f64b3c1398257277a1d0c4818b17161e2c2c55e91f7094e07d41ed87870d92118c41287110e26195420988c882cf08941b588ed00560074091807d02ce08941b58273045a0df2139c3b9045f0ddc9f2422d8ad600ac1ec8b4d0e8608bc63742258056048c03e801d045a08942b581e504e629d43a18a7684e707942b581ab04e614f454188b7075e129c53d43afa77a240c3ac8fb908c509ce0f2856b0e8629ba112c2250ace27a458493dd1621089611289ed0e8627ba112c53d08aa09cc3da8225161909ce9ee87431615095e22a8b190f6a2c546bf8abe845b059c2b581e514761d0c51c4167959a159c5688743159d01f61b586b7005600741b5812302ce095c03e92cf045a09cc5c3836b005601f41dd8b471916052c5c28e03171d09ce1d49227011214f430e84970d76161445e8897114611a428b93f902020eec1bb87c727ca1bdca078b34845b01f41dd822d18ca31846368b47156a322a116d227011201f429e861d092e144c2c2891b117a225c234851718b2161445e88a327f204041dd87c7168e1bdca07822c84af2a3454c83a9244e022435d83bb06ee4f94545416782ce0dac091802b04ae) (ReplayFast.packedGroup 6 0x39d20aec09f027a057405884630f2e09740bc819315f207a44db419381f625aa0bcc7a502f2064c0f489b4832703ec4b4417992aa03ec57b415d832603ec273413d813e3b4c476809f1d6a075c04fc09f027a2194059413d813e01bc09e87970ee20b5476f83b909b60b440588db50722102c0d785810a0e1d542ad90ab23e205742bf84cd008a257c366415d8f2e3f0a09ec6b7013e02ca054c6e90975027e04f8329096204f45b3409f8962027c05481c90cda027c2588168815302c404f84630962136c3cb80ff02f2145414f930d09ae227c054864f027e1c3c05b81690f5205720b4c5f5134104f63d48370813f04f43d48371027a1ea4058879701fe145414f930d09ae027c44f864f027e1c3c05b815d87ee0ffc6148bdb10da323209ec4b116cd02c60b480b127fa1e5c09e93bf0dee170c1e383ef0ebe06bc71084b90cd21bc468c90ef26824b5c17493f8827b0f1c15182cd0cce080409e85e90da6034c91340b181621ea40ae837081631e5c40d80b103af260465340b18f2e05a40ae881b01620bb44d081c981f60a4a058c1690f2e501c294851d05461c3c33382cd02ba206c377920b016232a46228ae3192e2ef430f93b718e6140c0a58ca3126e22cc3b740b18156128429a80b1090e4e5c368416982ba1e5c40d81c902d207ac647416983ae07243d18169045227120e4c1c903af1e5c40d80b2839305a40e48797103608a44d041c98f2e4efc37b83c70ac21d740b4815d103606bc26d85811fd207243788bb127f22eb408c8424836f32bc3cf8cb282d307cc3cb881b036e05a43cd8caa836f4ff4037416982ba1e5c40d83c282bb1e5c40d858102ba258426c816900de1fd4872877082d325843cb881b05c64ff436c414d8292032c0f78a6c819701d406580ff132204a411d802a819704a403a8217019605346e587f10202086a0a6c0cb12c2085c12b814d0a1201d44dd414d8252155c10f80cb07e215f43af814909b601d44d0814d1bee032a0a6c837089e1eec5e140cb842e032c09487f10202173c1b0838123e621940a484db00ea09cc0eb813f029a21e44bb8dd7036d05364e48dd70299032e10f8217075a1d943ac81490ace04a403a82570352142413d80cb0586083c0b4828512ea08744cc428580ea21e44be421d9b860a620b4c149041e1d940948075010e21e44bb40cb89b204fc06583ed1352274c4e482c9010e266c16d83d70c821c541988915043a0a941bf4087841e0b242d585290a3a13640438259261205940b4838505be106470888e7091909ee10b821f04ae06a41d6853f029204a403a8285134227144c188cb122a241414c876d12ea185c1db82cf1f9202b413d8999046e3a5a142c14900ea270212bc0751261085e094807504ae085c1f180751386025e04b8128843f01d468f4149843e049c0a4812900ea07a40f981ef050a14fc134886516862b12134c12900ea160446a89dd04d2118a142c28510ca4ff41e142858b020e6c3e588d4829304a409380ff029200ac171821f03e607bc1658a2e824f0f740948285065212c4055821f06f6356c25084db00ea07a40f987f115ca1edc1b781730e5a2b541aa812720e90a161ee821f06f604a403a81e903de275c22c876505d61edc43a828487bb0dec10f8d5b0252136c0f481f307ba2194571812910ca128403a8ca3052f0d841c087f101560a5a1eec21f03de01d42c083dd1c0227e442a88c287bb087c1e5c1ef03e6293a1e1c1e903e62bb21cdc1e911150df60f38b0486f7087c09481f306f621944678ca886f707bc0f9812913f61f2c5034377a7fa04a21b7c7b71a8a320c39285b10cbe353c37984ab0c4d0b8e16680cb1bc50b0e03a89a084d309a415fc0ad05850af6231807d03ca24a2147c0751a690a163b5874c84fb253c0f589a284e70e6c4dd4257a7fa270a10bc075042d08d64d581eb12ad08be4a081eb12e108ae49d81f11355087e03a89648153227c063930d174a02a41e184af258203d401986288437173c4dd420f9f92444a0a6c9cb1352274c0a68c8a838b26940f88934836f25f44bc8971029a25ba0bcc55b0ebe4c346eb889f0afa0fc45f580c7106e367c869851482bf249c0f8897e825301d40bc896480fb118c07f894480eb01f40f2801d007e0b3c1db837708060e3403a80ad04f6185c1e58ddd1c261adc1178eaf00fa2c14507890323ee0d9c3648b0680eb00fc00e82cf076e1adc99e8eaf06ee100c1c68e13045e19cc03e81e506ce140c2c0889d094a142c8c984fd0ea207348e692e7088e3dea01fc03f03ca01f201fc1b7007e01d410784fd0a060074169822b04ae2daa01fc20f15c601d4107801d04560b4c78882c50b021294281803f02be1ffc094837a82bf1604339857b0fae087c8ed806b9cd632aa01fc4fd003a0cf4169807d0a8200fc2bd8f1100d500fe00e83c50a06160416984a51e220b141b78d1107d2508c0af82590c76147406880c301aa0694217839305c618f400b9283007e09f4316871f06963e644794075803a01d411a81b680eb071410d81b7003a08ac44f930d0ffe0cf406180c702b2204c9cf807501da124410781290f1a140c1398257994604a403e849904ad09ce6608a0b195d087e6098a0b1819086e0e284fd0e12083c6058cab00fa15047068ca6838b071400e8205036d07160e2801d05d6)) (q (ReplayFast.packedGroup 6 0x1e5c0d888df0c5615f426b88f1113e140c9868e8902b21b7c29b8111010215845344081909a3292017c797013a02c405c809f010200bc95a812481730f84164924308160e141b690f08163027c05887ab1d5502c6040809f2002329a04fc09d0f2e027c95a802f0102027405880b90f4a258408d40b992c2103a058c09d0f2e13bc04fc09d12c2027c05887ab035902c604e8961013e02040ad409f813a1e5c040802f01621eac3d280b9013e4ad4537409f925a027c20683d8817302743cb84ef01621eac05c409d8232044c2318081005e027409f82111471027608c809d0f3e00bc50481ef022604647ac809d813a05841dd879725de02740b08ef90232044c040802f02d207bc0408113138105a65428c8b12720cbc53a416181020464769413f83de0af208cc119022600bc978411b873642c44454119813a044c040802f09b616cc08c87a514de07bc4e1411994da07bc4b44113813a04fc08c8081005e046c3cf811303ca282209fc09d07ca23dc08c87a5170104961d081e51cf5046e2388ed2823302045bf40b1810200bc536409d81620274040802f09b61e5c2c088d5018a1eac3cf811b03de3fa44bf833d1b2a135c478889f261a04944b88c9f132e1c3c32780b7027e268c1ea811882371d744968a5b07b236542be88f107e22f0c2ae8e38818b24040f781f314ad02ee1c192e88163020401780b10f5607c453640b1805e1fbc57180c50f3e0274058833d195502c604080c50f3e027401787971956136c986850302b202ec07f82eb0162293a062c081194d0276040809c813f0ccc3d587a91505020604086b7005e4314040802f011a1adc4b9408da1921adc2c0808d08b20a22046c3d91245020604f80c5005e136c2c086631ae60204231835f11a902060628797013e046c0408161011a1e8c6b981e515c60bac11980fe82c300bc0b087a3149d05863cb809f018a0c34017811b07b2020452d8a79127a29941ba9241092610441ba82eb0b0207ac1fe876322a61cbc07f40c5818a1e8c040802f1c110576468808b188d0316062802f1ddd043e468808b03de28ba062c5030f2e027c062855d0c6a1dd4250802f1a3a293c75285671946129c0d486e70b0605840878547114222ac4108fc101121224245880b089a371428d40c5817207940d4809f010200bc3cb815d058e0b4c7ff83c510f618dc41c822d075e1b9c37883030a3a0eac11b823d047e168c2ff86cd0c9e05a4253810f0a8e22ac41087ed1f82022406281d503fe086417e82fb00160d4416d80cd116a2d4a0b4ccb315ca1e2c6888c7482bb2ef401780b919463a940ae416181fe05820aecb65094e1044622810f085247aa05cc02f149d027e04080b2811704240868a508103022c0178081039e1d32040c08b005e0574040822105c102060ae87a9011600bc3cb80b908c6027c0b48875079202040f6845082d30574017808b0f5205a204fc93b13de027c1ec416987b2270a0aec08b02ba08840b4415d805e022c05c84630f2e057443a83c915c6020643a808082bb022c0b440b98f2e355c17681c908a1027e43a876a8117022c01789ce8117022c04f802f01720cd423a879707fe07c41fb884509ae23c444f930d0e1e193c05b813f14ce284c5108119926e214c965408b8efe19e404f87650f5a247c41580b904420cd4045817b0f2e07d4058cc9715c62ef46518c4509ae4c348f5870f027e09ba04fc09f03d600bc3f7809f8f2e027c6ab802f15c61ea430840af80ce038a04fc797005e027c57187a91609027e07f820505d61daa017c09f015e02c44328ba300de3f4c3cb809f277e1bdc2e180af016221949aa86470b421584414922b17461d740d784db0b024eec0178119096a39b2089ca990f3e2a72058c0af013e057405893fd0fe902c604f93fd013e2cc4058815d08c602bc3cb93551762044a0aec0af013e4d5405893fd27764ffc3cb8bb102263c0c37b93bf0de22eb49fc8119244e1d7426d84b50386040404486170dce16042bf80ff04d605dc3d587a3192a057461c417781fe0ea40db9289094e329c25f879f114e4f2460a4113a7f204043cb93bf244e022430b86f70dce37843ef81130f56322c0f58abd155e2b3c1a9817682274a246058c451946329c5de84a7056a08e41d484bf10960952057c797013e4efc2b0875d035e136c2c080af05aa2e8c6de830f245620a40eb8ef905de03e473640af8f2e027c46d80af00de044c783819283af4eec20a4193813e1e5c46d8169022702bc04f80b109b616049dd8113082a05e63d193f9023250ac07f8dd918561e8c3cb86f70ac220e43738b6302bb0d4c0bb8bdc8227027c9fc879711b64eec913810101121bdc9df86170dce3d3c9448b651946129c25f88a71132044a057c09f0f2e236c0ae80af03d605a2057c09f0f2e236c6f0815d039202c423180af0ac220e437b86e7128a25244a08943128e4b1c0bbc3a3244e4fe4044810110c505760ae81eb16cd057604f80b10f2e37842b088390dee1b9c09ed3ff02ee2a445648aa9151611741d193f90202489c044885f05f22a3a04fc581013e04f40ae88650db2139c0bc8dcb0ec2064c04f815d10ca1ea40eb4179827a027c0ae886509ce160436c80b108c6136c3cb817903d21d820c9c77d03ce33020bcd30d1b2a1fc44f592c082bb04f404f815d00de) (q (ReplayFast.packedGroup 6 0x1e645754125996e1e6465a411b8f72046c09140878aa6021a091c3ef029d046e72c940482330e0427b41118e92373c18c40ff856217f4125824d1f2503ee2aa89668197007467940c5803a29aa05ccc1723ae2bc2059c06726ad027631a8b5f1dce36146a7409786762a8a046d09b03a23f8a043c7c503bd01f63ce886880eb00745eb406f8f4e1e7458b403f8c3618645dd402d8a0a00ae5be801d803a07c40f98075126200ac016812900ea00740f981eb168600fc03e811b128900fe0158075003a07cc0f58111005a04a4037803f23e600ac03a801d03e6260c4de8975056612a40b689bb1f6e2662037c0751a6a007201fc08d00ea00740f989c2805700b40948075003a07cc0f583f50b020524065895511aa02348f980fb045d007603a8973012e01d404e80b300de0074519802d02520afc015401d80de24c405c8dfb14d200b46ad803f10aa290c00e82cb041e09fc01681290eca021c53a8511142901be29f802d126207a403780ff04d101be49880b9007e01bc70089f9005a054c0628a0309ea2802037ca21126202e401f80c5075a0074037853f005a274448a890510ae1db430b811914d213d453a82991429046605682cf05ce1d4c3f040c5805a0534510801d04fe14fc0168e0c817323a449840b3949e027604e801d017201bc06280b305c603140598dfb194a00b400e80b900de47cc0158c45012e007405c806f23e602cc091802d1ab621540928dd7023104960168097195e21e45df4123805a00746618879178d031604e8075012e00b405980ff025202e406281490942043c651815310b1031606280b300ea118c04b8c0b005a04a41b083810fe202ac07f83ad0a7e0f6c73586c9122a24143b68617024612448838d4f032a076a091c02d07b639ac364891b115200742bd836a80eb00b403a4097824629bc091812507820f8c0168096824b048c01680751ddd048e04e808d1951046e6fd8992823331e443c8bb4822704141a54111929a37ec4de410f89520a5a062c01d195502c60ae8a4e807f29c400ec03f018a02c400e802d0b0201d40cd8128816300fc05880c592c203fa058c02d00ea00fc05881eb03e62512058c02d00ea00fc00e8ac503d2263a01fc03f016200741e5403f8162007401681110afa227c01f85ab0196057c0e287231d422d4474f816d018a07f411584f5021e07c415b892b1f6e24ca087c99705b624b411582eb005a043c4d181370e1a1ba4745904d064a401a01fc01d005a00fa088c0b1003a4952058c2eb005a02c403a812903e61fc41b08381022215f498680cb1b9a117c07a803300820d044de816d105a1d4c4778f050fd10446058802d051d03ee016807510f208d2058c01d005a04a405884f501f636cc75087f1020210045b6812316d103ee00e80b39bbe02e2058c02d025201d42c080b11b96141a058c02d025201d400e847f01662cc407d80b123e6100429f802d0b0a22f4482892503d22bac2888aa481f700b400e8127194902e601682c2816700b40948075003a02343f88101016202cc0f48ae70b9e2b92059c02d04fa173c4d240b1878626aa04fc0f9027102360168376803b00b40948865003a258403a92f0803b0074016808d091e15746f8874f10790236046801d005a01d45d18930811b00743c7808d08e216ca046c1ef003a0f940f288f7127d0076016801d02f6123c2318865064200b400e848f10ca023404f878f14d1027e0f7801c811b00b400e848f10ca05ec04683e50ebe136c0f7809f1ab602c42be87bb1b2a23c45e1860f106e155c50040b1803a00b40f7848f10ca23a204fc02d003a07bc247886514dd00764b2937b013e36b404f802d003a02c4065878f130902c6016801d0056027c058889b01fe02e4016801d011a02ca05cc0cb126206a405c878f12f102e601680cb0eb20a6411c89031d9226f40b689988167032c3c789ca816300b400e89c2813b00b404e409f805a0274016801d215902764328128811b12c4016808d08b204a2046c08d0f1e00b40a4898a811b00b42e8801c810301740b8402fa5aa416c0e3402d805a1e5c04e83bb005e027c0a8855d0ef2219404680810e9e1e5c20383e3081e1e7c7139068813f13f4017409d811a0204769408d805a00bc35b81510f962194040808d03de25b2040c02d0f1e00be0178b7a805b02740168081190902760168ead010302043cb858111be0ab41c0809d0222054204ec4fd010300bc0168e51017100b604080b11a3a1ca4016808101623474037809f0f4600bc12082290139027e040802f0162347404f815101f5020604080b30f4600b470440b38102044c7774081805a020408981510f2e236c059411389fa0202058c02d0165020601780b10f2e00b404088db01721e8c04e40b1805e00b405c87a3016207ac58940b1805e00b405c87a300de09040408179013b07c453f40819c4a26543d18d0a805b1e5c016802f281a11d4040402d805e1e5c04e80b1044200b407d81f303d607146d9895081f7269407d8c9a816302743cb85810162054446f82ad070204461b088d4816300bc040409d805e1e5c04e81110162058c016c02d055a0e2c1c084690e4e3fac1884111813a00bc3cb80b10dee4d54a1786e7005a1b0409e40b9805e3292058c09d013e00bc3d481eb09fa2c4204fc02f1129027601784130ebe) (ReplayFast.packedGroup 6 0x4592090c18b030a04849ad9045111e40c2090d09b111e4232088d16d0316061481d935b2129026e02180e1058a0b4c3398001013613e497387550399026e02182c505a619cc1348443086e026c44792e700c20674275904502fa426a04dc7552375010e16282d30ce6010c04d8443088a1d547c2409b84d22c04222843726d23dba021c2c505a619cc0008269270200b402181111602026c3a088e502423d5c0c58f230e9613fc27c80f5026a04dc5948175041616ba090c18f08764592088c2c505a609a433981111ef606b421d93692361044616282d30ce600049c0802d059e021e06c80870eaa026e9b48202810f076443940439172080c93680690eaa2c02000c001003f4e0401682cf10e5000601685770002037c06c849f21e607640ee9259071a098c1f4850b242613cc4f540038dae1652000c001000613fc20e85c5003e026c061826321e5007e2bb84ff000206c4134938105a60b3c2cd85970b3217240438453003e0964421816d028e0cac21a800f008200dc25a834506ba00a429b858d1e4a40d421f9040803f17140018577005a007c052826303b6009627c89ea803f13fc20f8001800615dc134938105a60b141238455015a13b4137875101ca030c06381bb0b4a165c696863f082e106c96f8263108609c477f81db0ea6066c088835d0242010c000825b004a007c78441bb8aa2120c056857704de039406384ed0ea21e5c22a8003036209a49c082d3058a091c33984f909fe1d4c3a48029084610bc007801900820c64090819b04be06ec25a86e306ba099413681d3073d09961328fed1e3d09961b184f11fda061421e8f2c82430d74021825b0242063c78f4121a4ee20c409088dd0b4e40c212dc18f1e25048641888dd0b4e10f481d4043a0363c5c2209016800715dc0d8800304ce096c13285cd00863a1413780e50186031c13c91f503a604842114273a6d24bd4118426f81aa4e0c0ec426b89fe4a5c145842284d300b44b242638702356212ece4925e908c611888f30b2635aa12bc85b1b5d09562b88ea684834244844843720f508fe78c8f1d08863c7a11ec495027f04fc0f681e115d508ee0c2818f1e6508de130814115e908d60378b1484671254578423191e608c422284371ed508c67ae843f230506868f491e30d22476a035c1a100d63052117c27925f9073e2908f9682c315440388d4f0a524e62078c0f127a9057e6b38d388197032c9a681cf03c205840af84f914f505860e78ced02c208b42aa80ca845b4ecc0154161839e079c1158cb503ce13e40b0422b8fa600aa0e7c1e7039e00ac3e98ca6839f079c0f081cf005608ac9cd8cc0845700ac1158555219a33d2115ca830aa643320e7c1e7194e050c26d81e102f6073c38381730eca332c1b9840b059e2f64324861f20e2063c0658a051e66036c8014229885a4aac2f88bae844f50044b2422198b6043453a421f8f8a3aca10ec3b91a91085e06b889e842307b44b242039b92080c220843b2339080e8dd8447230d07d624f8482822f186c1d883cd05720d5c9c940b79f0a0624822408f89f20c14063937d23ae19e404787c1178613b42cc84ff083a14142e98df70406064c4b2813713d601dc42881931b4e0d742ea408fa3ae19e43398305016e303c0c980b90fa6174c27f84ed05ce045c0fa8211011e2f24329856d056a2d3c3cc8ccc8423194c2b68a13056a2d3c3cc8a6e811f194c33c8649011e3a1c8f4879917b5023e30e808e83eb33ac5388ccf17ba098c62e408f856a023c8a480d11f5d045e33c86490ce601b40fa811714fe33746348cff27ba2fa20faccfd14fa336c5f3826318cd045e5e585e4817313fc8eb8c230172303c10b84ed0cf20b9c32491d7042207d42828965043a1dfc08b87990ce647a427c806c843b02e410b82e709da08440c991d7043a174c10f82210bc228945cd93dd17e908865158ba127ba2fe210fcc210bc2306a10ed1d70422085c27680b905ce07d4282896511f230ac17f8bf2842f1f4c05c4211a3ae02e46078c28822f02e48eb84db022e0844109c7991851084610884a7096602e426d811723ae30a45ff8d5b17e61f4c38340b989fe084405c84f923ae309205cc2170a0a129c109857707e237348eb8983039e087405c8543082207b45108555270236cc4588b99185202a45f9421d893e254a109c21704261e9c253850523ae260c6158d5b09662fcc5ff850f03da2882109c21723ae30ac2828965094e1e842598212843715dc2a987c50b21084e8eb8c2917fe0fa40f682131441085e8eb8c0a8423475c611420f89fe308a102d4010aea0fc42638dcd044d08066cd84c683fb18645e440a181420aba0fdc5971c5907d630d8619172d07ce8489169030240da0f8d047213a06048ba41efa49a0a6a0f5ca110c36298a0f4cf91154e186c57c41e59db22bda0efca1920aa29820ebc143028a2b6a0e4c6931821071e1aa82db0dd221820e2d01103123d1a0dbc03300624e920d6cf7b030642520cdcdb9031e062c7904193872e00aa0bcc5bf0b8a1b520bbcd7d1d961a3434f91dc82d30e0c6dd4163874e4e4a039c0730461007600e81fa82c3007465d415f803a2a020adc01d137d05664f881e7127905463cb8d95068905368108149a06e10e4816413f94ae079c4f6413d9952079c0f689ee8253475c5e1412795da))))) (q (q (q (ReplayFast.packedGroup 6 0x182c3ec404380561414015896501060abc021408b831606147f9408384ca0f14045802b0b1e48dc3168587093e020c00080dd264e035c3ae90f303b20fa40cc84f9034a2fac37c41a580ba369487a817081070af4041802b0116127c1328001078a1d742c78587246e1de430b862d0042011429b84cb0db64ab425a80f9034a17e44b242bd89f200aa041c265078a0412022c04508a6020c07142b389961b6c95642af84ca00041e28105040501de007801300ed0ab615b806a80db0d9c0a1806c819b005400980cc840700ac3e6840a81170f14132810500564e6c3e287210a0a35e44b284f927223ffc9c3874b0002102c9c0841d02f604dc04592e706ba080a045c17b026e022a152c2a50d3a1a6c88c42a5a2d21a8488d408b829a04c4084808b092a2fec69783fb1a750a8e7a48189202509ce9df827284c70a8c34e82628547419c3419064853f171494b408b82f6022a14ec7cf094602ac3f880ed0066058214dc249049a438a0f9c1f328423d3421f915082f305e42114285a3ae00aa0ddc61b037509ce91c813684c314144b2423f8aea1f04038409d8056141404e420b885a167c2ce8112840708fc10190210892408a101c447088a40da089c42f0022004c39d40f789fe00aa04ec113005613fc2518b4b0aa602743e182030ef21d2c39b86d31bf20b5416683f304161f0c0158553246e18949c3939b0eba04dc07b8d46841700ac25186d305aa2d2c9fc8872840700ac5a583c7077621ca0f7c13702e60d340b54157828605045ad41138f8607bc31786250e3e00ac2a982030a0a044c2ff874b0eaa50a43bc82e507020d1c1a4806902ad044e0f7802b09fe18d487e84a30a0a13e410182730f8600ac251809d0da60b340f784ff0c6a43f42a9862f0c4a1c7c08988b904164e14118420b83de00ac25187c3013a1b4c166862f0c4a1c7c2a98113117213fc31a90fd0a0a25940b5c24102fa05360b5814c822719640894203969600aa0f7c09d0f8600ac2518285067d0276015809d0d4a1d2c19f409d89f2437c27f87c3013a2d7c19f90fd0a0a0a6427c82311696097428284ff0f8602745af833f21fa0a645a5939b270e4f4c73486250c5e4d7c09b896509f209840b586bf0482050c0f7871f0416137410182f7159105ae0b5902f086e408a0b5c43d02d50906120822485273fc47f9843d1fdd091657381e114a5089684890790872421a0f7c1ef048105ae221901e813b1f0c14c939b09f213fc37d829302d6154c35592370d6a437c5a5822501b61644118809d0839089628284ff026e437c3a7873704d608c4139829d0cb22594112814882d705ac14c84f90de21bec3a7873709fe14143e183430daa4ac431a90fd169609cc1a5830716ad05ae14c84f90de21bec86f874f0e6e0a4c27f8505270e4e6c3e1875d05620d0c36a85a32562185c31a877321fa1ef40108231169609cc1a5816b00ee004400982450dba0e7c20583f282d700346f48d7b02d509ce72482728533128c0154297867e00aa149c6fb1b110a46279841e851f42f43b390be851302141cf42858e961b2a119c1e1046509fe3e980648293052469d427d893e1344244406585924cf4032426f830606247f742638d16426a032c3e1059210241c2840b04c60194137827d093e128c3a284ff06b6362c20e427d87c20b2420483850816098c3a2875509fe0d6c076803d0902108c36a8d8a84df00dc2af40658592102c13783e1084e48fc8eb826300ca128c27c875509fe05cc440896504c2089611282418482110c21e907684c30d740a6422596f607be0a1814515b1019616483e108120e1446b934f04c608942a8849f00e23b9c24181fb03de0192112c8d707c20b249a7864912ca102c1378409070a109c91f826309f21d5427f888104fa089413f4237846e0984640427f8c920d7412d90252072110c821427d9a2e0a9c13e934d046109f634e869704f746e48cd843b1f0509be1f082c9084e48fc27f813684db060c7904267a28219fc8a142658aa600aa131c36d0592097e115840a81ff03fc71f41578dca055c0b8425b84b207f60fe865716e907f630d81fc84b3332c593861f171905762f5941c811705740458a2e844344640c5900e8213316c08482208343068474a867f0d0a4782128c69d2089082e105825123a210dc8d04251887a08e621c9196841746d48c58443237d080e8de91b3088646220f9d15322be10ec7a8414983e60524810818120f1052621c84430292060484341d38762186c3cc82910ed9073608681c683770f3c11c825108f506b64ff8965031b07b45b3412185e2063200fc5dd0bae478a000c02b005a0b4c16282cf270209a4000864f10d6358403581ed14da02e43298a7080030b3c169938104d2007c09082c51a5a20bc000802d035a13e486f82311b2e21aa0d6d381005a0b3c6d388728243007c1349381005a0b3c3dc88f110d50446696882e80874e04435401f808615dc00f409b83c2293a043ca5d03c207b45704043858a0b4c339800104d24e0401682cf008604448ac809b232603840434111831606140c7902720fe4d6c7b0409b80860b141698673000209a404d8f61030641fc21f9369230d026e02182c505a619cc000809b230e10f43aa919c813713e49734043858a0b4c33982690086038404d8111088610dc0909173111e) (ReplayFast.packedGroup 6 0x35601585770aaa03646aa80d109fe1d443b493690462035406d82a0859f00ac3e7802b094635544ff42c581a200ac1b087f116860b140ee40d180564bf439580d11ae9087e2bb81b10aa61f1410f92370ef210143788bad09a90b2624a8c9681c3038405c42c581aa065411840f581ea06920f5c17b10d5077e0ef8a130c3a07aa147c0a7000200fe654803f051e2f12136c26d031205f4799426d84da3fd2147c61b08fa332a145cafd03c2079c528426ba3f612140764267887244ca11fd12d226e10ec7a542339f0210ec8db4229811e05ca109d13722621a3c899420f8aa216440e78d4f10ce010417141f785e240f20f7c23109fe108a0f4c2cf05a206ae1678b5306aa2d020d0cf65086e3dca073d197236a10ec7bf407f80fe039a0b4cf71086e3df20adc767195100d6018803502d1052e0a58ca282770c0409d414b8822325a073c46f08a500160168004817b13f46ae4005829642ec0028f37088242dc0fb8005029642ec79b844900ae02f40c1849f02b502f60a590bb000a3cdc22390b512ca21dc0d04005829642ec0f790b3000a429407381e92169001615e814b21764b9c85b8439216a4bec85f85a903561d1c2ec81ef216601dc06b93831f7641440e880bd0e8a1d4c86090c30dae1374147871911ea23ec95d93670dd61bb400284b705d604349328ff8817b07bc859832d017906ae0a590bb0356015a0fbd36920a107be4b28185031641449ad8ff883d310e497f90b68357110c21e90b5093642da0a5c14b216e06ac79b802b03d2015c21b90b505ae00dc28084f30fc600220f4c02b0b1e430c01687552166102c1fe89a103563cdc3aa90b3005a00ac0c2818b20a23fe407a803301ba035c0d284f305964a120e9c3fd195106ae01581ab00ae052c85b843b216a4dd47fc8189093e099a0d5c14b087e42da0d0c17f1ff1052e015888f1e6e052c02b8445216a16fc27c84ff11fe066e005842282970a640a592dd2181052e2f5874b00562394828870f0d5a13e43a88755067e1ae4861831306960a3c5b04133a5ce04ac075412183ce2a4a088c1630a8a079c57e40e18cf2029c14082c281b300ac2aa857701be036415040a7814e0b545bf40a78242052c04781ab041e0b5401582c90002029c070849f0c9207a40888673028e2a3a088c08f0fa611ac16c91e91f16066c1b69177031e0982053c121011e06ac01587d3041e0b5416480010a0a073c05380db200609ac32481e912ca04cc088846b05b2475424a823314b9066e56f879915b904ce01580a70fa613fc164808f039e036c13584850a0a25940d58121000207a416a8649200613e410781330ce60d6c0a382ff03dd04ce235819a814f00ac3e984ff039e13e404781ab05aa0b2400081330c920b14053826a826700ac3e981cf0a0a13e4090808f0356083c16a82c90002074c43e81e912ca04cc118822921be066e16c81a105ce4752099c1110eaa1d04235819b05b204cc58041d3811e074c01e828a83a71f4c27f84f9011e107c211823f0b2e4af42df82d9085a06841738f7b239a11048d84121811e06ac01587d305aa0b2400081d3093e08fc432807109f214140e7867309fe07dc172826b01b6029c1628ee7084616fc0d082e70242084c5c142e78d121a6c34a91dc858b07ec6e89397058909ae2a8849f10ce122c2e2826a8243015c7ef81d1212a05cc12e8e49250a1c1c1b68f7b207604848b642e580561f4c24f84ff059235ec068816083a70004015820f0fa606ac16a82e517060b2433981d285cb00ac0a38b57029700ac27c814a83a7194c324825b23d21e645c0414b8296023c54a414b96f600ac0a584ff16f1052e0a5856f035600ac3e982d5059200040e9832300e2129c339835b05fe1c3c26f88af120a096c5c0876f1689074e0d5820f000200ac158846b17022e0c591854503a506ae015820f00021ce460782d309f214ac1728b57168a2a540d58b7b170620d459142e5805614ac27c82d30e7213fc16a8c5b0a0a322c6738cf719da0cbc4b4420f85aa00ac164820f05ca30dc27c850509fe1ce4169852b1866261c6178c3918b60cbc60142e585ce083c01582d50592000443283b91fce483c27c80db01be21dc17242e785922884047802b0592141454581e112b90b96172878516750b9620286ad058b10b4118420f857a0b24612802b0a0a0b244c182c505ca00ac164820e85cb0b9c1648001163642bc59642c585ce00ac3e982c900020ed4383837305fe0b14203838b05ca1c1459a8b3d165e1e6470c42e585ca1d5a173c2d505922ce2172c7310de90b1601583b500021f4c1b984070e962732092c2e5024a1e8416242e59a1638c465c42e389fe4e5a0fbc7f310fa07dc43342e188222bf20dec0430f6606f216fc38d1d26046216dc43d08724652054c5430151065e0cb825c82231ac408841178f4e045a114c2bd045108062828200821f14d408742d78b7e4a5a047c08f005502e605c802a85a74e6c01542d186b20d5c59f42cf9e0a258a165c555134e00cc47542c78086191a162ce311a0d03366bd80cd02690b0e00082d6857f0ae415b8b1a855f13fc2c585870991099e4b2850124f5087630985368267392409942138ca6084a099c0f502e608741b2813283cb07a40f2417782ee3b2c1338ecb0d0a1a448a44265846216d436940838b42)) (q (ReplayFast.packedGroup 6 0x10dc21f8f5e812f46142228f6c80cf00042aa88090166025c5ea929100cd025e00082230e9e080a033c09700ce02cc0478121024a09fc0594125952e2dcc5a48b89166e0ea412a40b381663292090c0b310ca3292059c0b3093e332404b83d300ce1e84059849f0aaa20240928803283e04840978cef18b215240b183590a062592097c67902d10496059849f00ce19e42aa880900021da40928649024205a40979128824b02cc03380970f4200a433c81af27f21f149af8bb1277e1bc45d682ae812f025c67840b389fe02ca090c2b917a902ce1fa80670cf2025c2aa8809000204841b080ab0fe24ff45a1820f070203b409280330a0a1cf43a9864d258202ec1388cef07a219e44de80b306b205640f387db02a6337a0accafd03ce271a090c067012e155440480010ed204846648679092a10440ac91250f8a0ae432488d92321048633c8bdf19fe334415c87a10c3a125489f913b0f8a1922033c26119da128c3e78d550242019a0acd19907fe4492033c26102f633b40338ca481a310448cc40b383ce2b32033c00109fe0a743b4855510521f5492e87551cce0674251855510120004075823104ca019c05984330f92057204bc0970402034204bc6a90e0206f4100809719522c440f38260812f15540fa86a9012e056464d4097840215544048bcb0e0206f432480010a0a25940dd809682b3152410081590aaa20245e586a90a0a25941d684ff028e32b40e68c7682b315544048bcb0e0206f432486a9000205646248bab03771e9c15c8d0882b315544048bd5044e1aa40ac8c9b03ce2bd20acc555090632f404488030d52124465287a713e604be2088ce481a31c0458780d118b6089c5a180ca81a31aa43808cb50aaa20245f283a5037a341c27f8483028e141467d8965093e324c08685451996187c0e3409783ce2ab2000c2bd000209a406880970243079c57f411f848a079c0f689e8822f3c7c21e8f1a81b7045c06d844508863d4a08bd1531ea2111c8b44111a44e192206fc1e71605036e7a6844922a9029e24a812105910286848844520f501f621d8445236101462aa88b08003014404e8b8104d2025c0f38269012e029c1ac80a1005601443e782cd01a200044eb8a8915162a34380820f197a2a74549808900f9029e134809703ce028406889e504d20ac404b80a703ce0344015805109fe1f3c16680010e02083c40880db0056014438080d1160d036e3ce811115e2187c55440a780a2027404b826901a20df2050c2c5012f029c5b3405184d2025c02882d30142045c06d802b0002014416980a10c9209a404b814309b605ec06880a70196079c08f80fb197a207c08e80df059246447bc9093087636348d740db8056014406d8cbd023d045e0f3828e814301445a1811e81371d545ae405184d2025c01581e709fe01440538c4480a3026c0538269012e0144050811704d200ac6ad88f90f2e083c147409b84d2025c0f3809704d2029c04d405189b6014408fc0a704d203440f54117814e328a050c1e71951025e14480970142094c06884db160a0146015826902f61f14a0f93fd244e4d7c9fc8bb100a2037c06d8e67086a1d2c11840a1851203444f28765012e09a406880010562090c05081e5022e0f4c3ce8b710a92058c1ac8a8c822f00040688765012e02840f2824304d2045c62d88f9023d045e13480d100021e9c08b8aa11ab6047e07b8afc822f1e9c13480d1005603dc57e85451ab6045c569814715850286015855501a2127c2418a9d01a22a6400080d115520ac4134802b041e1e5c000876504864b6c33287f10156047c050827c823f09a40688afd1ab62b22050c0010eca07ec0158361070a0e0410787970aaa127c24187f104d20344158812f023e49345648ad906b206ec55c83e70141025e06880a715220b4c14480d10056025c0ac82dd028e08ec03781ff04a703444f241ff85a60344000802b05622d0c40180fb077e32f40f28afd0202022425385451de6242448588a5109212fc25e86e7062a07fc1298411154d08ee0688b0482b3025c16984db04d205ec068800102e605644f78add16860d5c0a281e50c9241c20acc4db01a209a40bd8173012e0b4c000802b056205642aa8b43100632f40f2864915fa037c06d854509060f44037823b02c505661d384db02f605cc4f689df0f4e0d5c0a2866520ea1ee44f8409785aa029c161836906a20b4c134817b01a2000401582b109fe1d4c3a28afd024615141e8806f02c6079404b8b431c32056216ac0d105a62a6a168c7a116310b3e1b48a8e858b07b4134428984d2034405381ed15c5083e24f87f10156083a121c0d1014e2b8a00ec2431fad001e0e8800710460072121cf0f08763f6a0f1d07b211210ec79841df83be10dc21f8f6683bf3dd4222918c81b303648d98f7d087646520cad1cb088a3e0a0c6c443088e3de20b4c61d11b10396072835305e9044e7c791c7087646a2072cc8b177231f2041c2890a6d004604180130022114c12140e193ee10bc095842d002203942cf859d016a06bc08940d981b2462421f8f6281b311140b440d583ca078c0ef40d1805614144b280d1014e0632068c02b0aee06c406a8551093e01c43cb802901b203443f88b4301564ff49b4819506720b14883844f0d8a191206cc02b01aa038424e8a6c81ab0b3c06a80e114d9) (q (ReplayFast.packedGroup 6 0x4bc01542b19f3600aa059c0b30055019e033802a8047008c01542af997a00aa107c20f00550aae171802a85430b2c01541a5834a00aa14ec2af00550a6e43e802a852b4e3c0154291852200aa13fc27f00550196032802a851f414c015421b843600aa117c22f005505860b0802a839f073c015428d8e5600aa07dc0fb0055046e08d802a825304a40154123824600aa144c76900550a06948802a84fb2ebc0154271890600aa133cd55005509966fc802a829f053c0154147828e00aa130c35b0055096e276802a80e301c40154259a41e00aa111c223005509569af802a84a70c140154245a7f600aa121d391005508ee7f3802a846743cc0154227a69a00aa10ed2fd005508264d3802a83bb0774015420588d600aa101c573005508062c4802a83ff161c01541fb89e600aa0fcc501005507d627d802a83df153c01541df8aea00aa0e6c7cf0055072e2bb802a838f127c01541c18f8a00aa0d3c7b9005506762c8802a8327163401541918b1600aa0c7c551005506261648ca682db04b4356415d8bf64cb47a2412d880a010c76840458c16011207ac02b06a200040c7818504423d0c831803303f203d2095c12b025a3dfc2218f86825b111c22291d0825746847b28449232d049e21e84411efd047601584a30056163c01483910eba1d7c00084090689027e29b84cd013d043e01580290f2e37b2081d38b005503fe83d91a109ba460a037c06f024e2bba037c06f05a208d2076c5f1015f10c40008061015d017602e80e2800716dc001865a818f4c5401bc001006e031a070c1df0339031e01e80ec818744dc21c912c81530fe404140a38002102a04cc3f907fa08fa041d16707fe445c1fe913680a31044054402f81060872012d1a31a863e22008c02b0022008e000849f01560d8408781cb0fe203b41c0864d006609c2008c02d005600941df8193035e15547f380fb040a200c08e812d000201440119381013209e4117812b034a03ac14284a30ce601a40008577020600442c7923b068a0a0a012c965032601d401585770aaa000407f802f0146489c7f389a705420e0406380c30e5609c4922803301da128c012816d00ce038462d815184b2339c47c8cf481c30a1415f8b66814700ac2aa80a31c36038406781dd25fa06448f840e182a2070401580010146026409585550aee01d40ae80c701a619c46aa84f90ea20384135823082bb4bf427f92c082a300ac05180990256386c2aa857723e20e040ee8eff01a620dc6aa84530b321674875875103dd04ae2aa8391071209c48f840ff840200aa04bc09702b903c65908411164903962c7802a805f00ac2aa802f1c3e3f9c8f880e5019e064497e40e5832600ac0178e1f06f225942aa91f11fce000407280eb055603c479e818320c103c60c781851e4d039601580010aaa00bc8f88fe70132028c1388391071a064c70f837906c2259414280750362034c25192fd01e203fc0958d6501c904ae1428673000244047e5911f051a040e05c8b7e81ff19cc1bc81ab00d6447a017c0010056155403a802f03260e040ee83c70e5604ac1bc8103034e06240d580d30946192407f8b1e8257077406183810e560f1c000819302da375c421816501460b2c4d380ed24ca128c095858f02a208fa0d3c3c700020de408189650312035c251864901ca096c88e40e58c92063c0728f468313259400081a701da07040c4818f03163c520c4cf3d031240220d3c0cf0322269a081c001093e02ac3f8819101d901d69c0802a800f00ac00386af00e7179c30191a724221d040974007800e385406b807300ea040c7f084391fb9040e0008e15034e040c0cc805d01ba452c0e38fab2372082487b41c7887249cc7d485db21c5069e13391408207443c21c910a80eb066402e80dd01ae00048948fd91f4e44248cd92731076495c8f3914b21b101ce003819901ba035c00085f3131a4164039807522523f647d390d922ae16b48f3824907f220c458e92a308aa0b0433c869d175246a203ac001131a17cc82c805d1c2a037421c91331f52438c8b183f905760a044894073800207548a08fab005643dc2c791e107fe092400093ac800f385406e80d70002040c02f85f311c6071c0d38fe1213207340bd8075034601cc2c78d9902be0a0418f8006839b035c7f080dd1f5600048a0898d21ee259414a818520860c6c8b841a78872069a0e3c05f01ae238c06e800122523f647d3907d03a2071c4c690d903aa0a54124902512820c6c0c29156838f0004894817b034601cc6cc81c722ad069e0008fdd2266422c0e881a702f6068c0398d9922c6071e140831f07f2001a0d3cfa9226626340ea829b1511040e06e80d7034e00040e384391fba44cc7d4910b0206422a0e3c00122823eac7f091b927d2443c03c90dc834f00048948fd91f4e461483e81a72211031600080ec80eb03747d580750a1a031203ac00100ea3eac85493e3018b03140dc819f208501d67d5914121ee07541248074837b06f40e391b9086e472a0e3c443087246ba0ded19b230a10f48c841bb8d02058a03ec07d1ef5058e0b19124833b08cc8cc41699e163f3421d8fce82bb05748c8407d80fa464a0b1cf43087644ba0aed1af08763de20acc58f025d054e84981831ef104be6fc81231a5904960f68a5c8243025c34c867f225611147a44097812e) (ReplayFast.packedGroup 6 0xbe072819100020a64696808f0192071c097801307de077c3af859b002e038c6f38393070a0e6401784e30969023e00b8001009a0a6469683ef050a1d7c2cc859b038e05640a38745005a0c7404780d7013e114c0428e22813f166c3af80170002013414c81590e8a34b4142802d063a023c15e819103be14dc03b84b4811f00b44b282bd002e071c00080e30bf23a2414e407f85320a1410b8672803b00b400e4073802e03b2037c4110ca101760058013000208bc13c805c80d7005c057406983fe0644006800b08a601340e04045842229b200ec13f12c9005e0ff8191002e01fc2ce801d057a10b200ec01700fe16742cc800101ba05bc00e82a7002e03740b780e500fe16642ce801d020a000406e81c7002e0114869807f0b32167400e80e502de044c034806b0d16089a035c15d228101a68ee91c30872469200ec2990c05005e00b801d01ba0a64016875512ca3b3c0904039a59208ca00ec2bd01ca0a640168965011e005c0b780dd01a6029400e80fd00d61dd4037803900e60a1444f82330ce60fa40ba8069013e004414c80b5994e07b4536409f800202e4012828302ba19f48a14073838e0a6401f8075010e04fc30c813c80df034c0e380010816089c1298229066e05c491f8409076e4b8a035c5310a5e02d201cc0dd01ca023c0b780a50226005c00e80fd005a2594069803904660fa407b89eb00d6004409a406b81a6227c14c82850ce6037400081c507fe329c035869d016d00e606e80e5011e05bc0528113003a0a640168173028e0d1200ec0a501ca0a640168965011e005c298852f02de037406981c70002087407d811304da00e4262827301f2027c36f84b5050201cc00e806e81f7000406e816f01f6041611380258d2e1a4c01240fb9e8a05740c19064814b005c216842f0b3e004c07b84b480e709940918716803b00741ff816902ba059a00ec01d03a2078c0ae80a50d3a0aea00ec01d02d2029434e80731fa902960ae843908820ffc34e8f0d1e560744575408f802e071c000800f014a041499e81c7001e000414c8649076e10241ef909f025a019492f80d304a6089c298852f12ca0af414e808f01f504160e3800f014a000420583bb0209048607b82bd0a6214bc14e92ad0bf102960e3801701a60a640528043213e04840ec80f725590486052802d00ea21ca052c1c7001e005c29882990c9202949fc84d30dee03e436d82bd09690356298852f03ba07641598778816b130c26a40a5802e14bc0e382990c92034c0e38299005a0af44b2886b03ba087c0ec4017800207040108617000207040108387035e0e3c0d881c7053203942049237002e029406a401781ee05ec00081c1070e0e640da81af038e02d413b81b3002e00b409a812104321d541c38395042905ee00081c1070e0e640da81af038e02d413b81b3002e0e740b785c1041a172c10981c3005a04860e0838700020e3c0728409035e06c406e829912ca0484947817b027d084e0fc889082df071c000865d23f6496401e84810b3207bc03f81ff098205bc0e0c537023b0e2408e416f835e0e1c1cc816f286905ee0bd8213038a11043478f4a82f71a4c34e80211b0105be13b92e2829f0a6414288f1055a02e2047c29900ca023c12c820506ce078415f8a7081f7089c000840b02f603ec0e0807702de053c0be904b0eaa09420e0cda90d3a1d5405b414f8002428c3aa826281f705ec151901300ee05f40b7906680a3014415e8a690e2a290a028c14f00a229c413382090206034c0ee405194e24fe43f880fb04b22c1c15e806700ea03dc0f38cb3094e079c6548ca1178e0144626414f8e1e098426b814f0702040c0f541bb828a05044f4419388222b5a094c17d207e40cc21b902a824b421421b909680e303dc0bd819300e20204068c25b041e21aa040c00104d6034424a8081227e049457e81e71945049605c82b7194503460688267024a325a068caf103ce325a040c49501a101c60bd800100e2023c147817280e305ec07b933f00e20d3c10d82d321a221aa038c6790002077c122814700e205cc13584d70d4e04a448388ef0e6e0a943048081037a0ff40ad4193811e064a059c0b3023d064e00080651b260974075412184ae259203ec12100fa025c09081ba820f209c083803302cb0fa40b28df4810302040c98443086e46f20c9d189087a467a0a4d125224e10f48914111887a41ea045cf2f1e56110c7984081a39e0b6c8d9404ba36a08e48e8403595fa079c657400f839a003a014c0750221003e07281c100023b4451882c10002070432480751da208ac15e802d0ea61d44100873d12ca08c4014800f001600cc0188da1006a022c0a4808113d60a1402541498292076c11e408b87020b7a014c2c10ea208c439e820103261d4c07b802d00020af40e0864900ea08ac3cb80290116190c16192f5051a08741c0838d019e3af2161c965010e047c145823d0822465c8c0915309ba062c83c9285204108f611e80868117259430b80210b42182c29b92ad252a05240c482c3058a10f40459154858b19bc8a842c3886e110c0459160858300dc90940038bc6000a0f2c00125a634cc075403f83ca079c01f42bf8ca628820fbc2f303ed035606a803e857741dc039c073195d0ae61fc814a80e71044665402b80e600aa10fc21f005505660ac802a825f)))) (q (q (ReplayFast.packedGroup 6 0x316c15e92e7005a259400280f7000201d4107826700ce2f64665826b006a129c2a18411021a12f44538899003a0224067815121a21bdc01d874b0e9e1cdc004814901fe00841258466804310f40c4918d07fa454200ed22702a1005e06782530062068c4b28755000a000415e828f0502065c03b813904b2042414981d7002e07845874015802a096c055801c802b005437d82b0802b00140078031019e005407b91fb037a24440128345004100962cb805f007200b44b2803f00ea04fa010c00105520a0c6134015922200042de875525ea00b4158825f12ca08749a382a9184e329c14181e70469003e00280f7039e2444000800f0b7e16f43aa807d01c2025c14d82b101b2097c66587671a0201bc660400f800a03dc012800101d601ec488800f046209ac00a825b015a02ac116802700ca011c0168965019a2f641408109005600a41378020805702dc0368ff28053110421e8f1c804f09a40028231000203dc13580ab001e02d2012c4770b8208c2010cf411eda092c79c401fa38211247ba4017926a06ec523401583de063c8fd400581ee0012007c015013e0132003c1ef03fe13040e040058532001c01580050532071c0b68006800b039400381c7005e1074000801f000a453489487550816359c0a54005803e089c00081c7005e107400380050cfa44ac3aa840b223e0ff40a54005803e003c00081c7005e10740038017047e44b47d080d70eaa11942058c9700423e345e4824f000900860ff8017038e000403a811923f234c200fc2270002071c017841d000e007c34b868123561d5420582b922f9007e1138001038e00bc20e8007003e1a2c8d487550816057c0a5401f8002071c017841d000e46943aa840b057245da007c007002e0004447930501c5001e113800100ba003c00380e500e6005600a809f2281001e007805d038e00bc20e8227000203940108015000e009413d4015813e478434591dc800f035c01080e503fe06440e3802f083a003c02e8227002e0004003807f03921a5c7d691a31fca0934232802700f202543fc801f038250b49408069002a021497a909d03a22a9c027807503aa046409d9046803f039406b8fe5038e00cc00f909c804303940e3802f083a003c02e8227002e00048a391411f3e449c153808f08ca035c03f8fd1005200cc01040298002017406b8fd1044e03948a3800f2282023c03f80171f3e071c017841d224e119472f81ff032250b403492f50043419400fc1d115e1003e02e81c7005e107411382990002185c007812d010e008400f9147224e01ac15380d7032207fc7e880290066070430582c70c8500ce0cc84e501fa0692014c263043a074457e841115e1007e14c81c7025a01ac0008617004200bc043805d038e10741138299003e1a2c1ff91bb233a10ec7c2819103fe035c0148043213e190c30581c1255a023410e8afd08222be45708799040a2bea014c227003e1a2c02e802f010e46ec0e3841d233a10ec7c280d703fe064400083ff0c2e008400782990c8e19242d0860b03820354956808d15fa10445708aa700ca0ad455b401f838e00bc20e80010c2e00840438299001e017400b91e31f5a345c8e080d7003e3f940c881ff00f20a1c02980bf100a201c3fd888d0856136c01486470b42182c0e092ad096a1b3c01680f912ca1d140f84029802e01740e3800f1f5a035c7f2807903fe0644017841d2346009c14c80290002185c01082470086024432181b90c16411c0e0819f00664a5202ec1c7005e107411382990002017430b800f025a021c064806b01861a1c0524087838e0a64184804326510176113800100ba021c00380e500e6057434e8d16810f089c000868f0d26039403980c280bb089c000805d01ca027a02ec22700020394026c04d23d21a1c8a6404d8d3a1a0c8a4402f844e005c0e382990002165c0178911009a039402e809f010e034c05c80c9015d02e604f91e101724772069c5c70b86088c13a8648810f00041138299005e2444072805d013e01342cb81c7010e032405c914323ba11e48ce83ff0295032634e8683229211e4895844708723d24466913481731a2c8a291410f0211e48938ccf082233aa043c001044e0a64017891101ca017404f804d0b2e005c0e380af23c6451c8f291e1029e11e40358d17238200a406b80871fca25940fa81991f8a4272057c001044e0a64017891101ca017404f8597015e1a1c8a6847900d6030a057c001044e0a64017891101ca017404f859723d211e403580a5a35610e48e4409f811e027c33d8693229d027e04791e30d02451a047c67d0d2e1a3c8a1405d838e000400b8e8f0b7603942de82b100ba07f4113405d81ca00046b485bb01ca16f41588001002e3a3c2e085bf005e089c0e3834f21fe46a47d9914d049203c2026c0e503fe01341c48387070200bc2cc859b002e071c01682bd0e62023c02e8209055e0a7476d8452811f16642cd8017038e00040ed8165255a01a202ec001005e0af4398828f011d01360ff8191002e000402e804d013e16642cd81c704761024047823303b61cfc95681c0810f089c0e38001010e0a2c20891ab225a1a1c8d1405d813e005c000823b0812005c02e808e813f005c11d802f000200b415e87450e62102c1f48872805f00bc0d3801703be1e4c1c088f1040a08ec047c02d10e5) (ReplayFast.packedGroup 6 0x25940a1801d0032000c01481cb1a9900a6016896501ee2bf420881ed13c5007600c80270ea21d043a58005000600b44b28023057a03dc13386f716f6050c57e801d082208dc57c8029069602ec0708d5b270a4e74563401d804e1d44002826701ee00b44b282bd16f6050c57e874b0dee1d040018023005e08dc57c8545003900be0118741057a2dec3a8826701ee050c57e81450a86007456c402b805613748a88181203d00ae8ad81812055007625385fb069602ec01584bd114e224c00e9385020500760f9801d030e1374225402b8202040a00cc0270ea20014016896500a20af400c826716f6050c5714019805a008c4b28003000a009c01580190e96008c028802d01ee04040c080b103e6010c1c5828c803325940e5818503b207cc00c805b26f100ae01387510e821d2c0028003005a2594011805101ee00ac0a1872d15fa278457081470176129c08581a90a9610445778295097a1d6c2b68aed114222ac1d9851b104206140df845b22a500ae016896500a20af408f4029846e2be40a3879d15f5009e00280230072000c016896500a203dc0c28225004e073402683fd029600a483b402783120fe40134003800a00ec15e8003104e072c0834003800200ec01689650046014407b800300721d4487d80310136082400c80b10262205c1ff88708033406480a8437202d000e000803b005a25940118051000608840c583f9029a1d2c87d809b00ae07dc5a04003800200ec01689650046014415e80f703160534015874b0e821d4487d83f900e2026c65385ff04ba4bd40d58b6903960a1400c819d1a52147c4008605005e3ff48159005000640a2017c437082200ba018c03125e900ee01d802304621d2c01e8044809300b407b82d304aa04da022c5bb0e06180c1218404807b014401182310ea207cc35e809916cd00ee01182310ea203843a580d9000e1d9c14b81f300a2074a012c0251e5900de02490890892421a011c005006e000407b826b00a2008c01681ac806f00b407b8037051200ec0558044807700f40208208806f014407b8001006e00ec0bc80088077000407b826b031e09c401b93970076031c028802d039a25944888177027d014611580a2809f036c025834b0256055c1938a8e809b0494847402982220892012cf31087a3cba010c025004240bc21f90368043009401484492059004601091d11f0e10fc8df400f801a4e0c07b80c5007a108c2cd92ad23f6004400080eb021e018ca1a847303be0804240803d000205e4007401189d64c942cb803a801b01340cc935b12ca00349b4814d031600e400880f706ba0da415e8d1a801b0664979803101ee003403b92f300620a84439400d801a000413f80e8809b4da4118404b81160284223844920f1012621f84412121007e025801f009210fc7c4404ba3a646dc2208f80809310f400f40478396067201cc0391a75006e00280010036058a013c0050002009c0a48437088644c2019c0610065011600280010fc900e601c843708864582021c31706320ef47c6403b800a00dc2114039a2aa10f48a84033800a000496993570da500be0548b648037006c21b84451e81006e79f843f2245001e00d8007000a025c07b927b031e4c5401e8d4f033a1d4400dc005000e006c7b68f79087a3e0a00dc01b089210fc8dc401ba39611048d7401381ee052a003c005007e001c0c68194800f00bc003803b0026010c01992ff221e024c01c936925ba4264060832d00aa20ec41f925725c2011426d820309c207eca19847308ee410c7d590f7263e006c2d28597040e10c41758e66808b4b7406092ff221e4da484c805510821fdc01a84d10c46410a019c0330087001c8cd803f857a4ce2017c007007e466c99c88e5005d00fe2108291001610c42cb81fb083900ee76e8e9d0b7e374a017c1f5005e2592019c5bf2672494c00581fb0845001e00380139ebe0af401d4007889200cc009803f0842024c003803509a240e40bf9369212500fe0098449012613ac01f800702a500fe43b826c802711240498013000e00e401d84db03f613a427584770182424c02b931725fe01242d6910d065a015441d883f24ae4b84103943302aa0bac81c80ef00b100ee07b8035885e00d4216403983ea07e408a842f006b165c0cd401392ca07e405e4007832207fc236800703821384217842d002648f2019c449000a4642017d07d03063d7a015d00b086e4032012c1171e3900860938f73089246d200ec0e70342111421f918a80130014000802d057a25940998025003a00bc010802b0eaa1d14118804b0012032c1b480770066099c54c403392ca03dc7028ca703da0142017c25b041e04fa015c025000a00040108d4b194d0086012802d12ca0014010818904ce037a00ec025000a03dc000801d04d50096016896501a200b44b282bd000a01c4000813301ee09ac012802b005e00cc345869d0d2e00d40a5918e806b00b44b280050eaa00e40c29093212a04b401a4039a2da45ac2f380358b76497c08d924c80670af40168005000203d40138755223100be00280011a960ffc3aa8d2e8057001407b8080804f00140008d2e804b00b44b282bd000a01c407b84950312029c04087a10f4e086c9868ce28043329c0168044803b00140c7827100020af409980f7006e0aac211801502c100260168965016a)) (q (ReplayFast.packedGroup 4 0x8c9738013001e0902009c26900460af497381850071000e01182bd005a259400180270032004c0c8801d25ce006e0c280da8027001400182bd255600ac00d8029004e006415e80030d7200b44b2802301ee004c01781b10396082a017c0db030e0d2c11b802f092a2dec7ad814305c100be0eb8c9302822c3a015c1cd008e073400d8027057a000c016896500464aac35c8033009d00a608e810e804f4da4001401d857a000c0c881e480330af400c93390005006e01f80028033008c00980050095004e00182bd25cd000e01180030032004c013874b210200143a8804d00360ff4028801d008a0a5c0ad907c803b1d0401190830e964204028809d19521d9c83e86a504fa03cc83f4013804e0014001802300321d44026801b07fa0144009401ba0de41b421b906a8033009c0028003005a259402882bd00320074014801b023e1d443a0874b0046050c0a2802b009207b44f789df028e0d2c4f893850f3a038200dc029003a009c3a08003005a259401180f7005e00ac00d88e1026d00be15e8b7a80530af45bd802d12ca03dc0a181450052006c0c98afc8037009c01180050ea2006401781f301c20fec00d402f804e00b44b2801d00321d443a0874b000a000c011805101ee01dc000828d1c0a04a41c584dd008607a40414029805a) (q (ReplayFast.packedGroup 3 0x1d5415e80f70002371c14f9297090a006c0c7848b04e224440bb80170029002601689650006007400080050ea61d5415e802d01ee003401186a7050a086c133825b25ce002433b86d50e16003c0e5828d03b205ac1c0838d019e0c2c09b4023857a0034059801900060074002875525ce09040b58143028a0b3c07b802d1cce4de2006c01d000a000c3aa82bd005a03dc1b98077001a06dc09c8258801b003409b92e702d5007600280030eaa0af411880010265006e000829f0da9006600280030eaa003a009c0370049000e00282690006004c3a8825b041e01440f540138046004c11893690096006c1344013857a) (ReplayFast.packedGroup 2 0x2d12ca002400280030eaa0af407b8001000e357494180190019001e0008009000a000c3a9874f0e8a1d5415e80f7031e06740e5801900164e5c14b8007006a2dec00f80110026060c0a184dd1ee21d9c582400b80160104217800d804205f40094001801200140018753039e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34572 : (runProg 6 (evenMask 217) (s34572,get4 s34572 0) p34572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h80 h84 h100 h103 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u72 := (R (R (R (R (R Z4791 u8 8) u20 20) u39 39) u84 84) u103 103)
  have u36 := (R (R (R (R (R Z5374 u20 20) u39 39) u84 84) u100 100) u103 103)
  have good : Claims4 f s34572 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,Z7207,(R u1 Z4 1)⟩,⟨Z900,(R (R Z5081 u20 20) u84 84),Z900,Z900⟩,⟨Z1628,Z5526,Z1628,Z1628⟩,⟨(R u124 Z2665 124),Z6292,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,Z7359,(R u65 Z232 65)⟩,⟨Z1148,Z5183,Z1148,Z1148⟩,⟨Z1968,Z5674,Z1968,Z1968⟩,⟨Z2844,Z6516,Z2844,Z2844⟩⟩,⟨⟨Z459,Z3868,Z7567,Z459⟩,⟨Z1341,(R (R Z5287 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u108 Z2281 108),Z5848,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z2986 124),Z6700,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z568,Z4970,Z7733,Z568⟩,⟨(R u93 Z1484 93),(R (R (R (R Z5395 u20 20) u39 39) u84 84) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6100,Z2435,Z2435⟩,⟨Z3216,Z6862,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,Z7249,(R u1 Z39 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5107 u39 39) u103 103),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R (R Z1761 u97 97) u100 100),Z5558,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨Z2757,Z6386,Z2757,Z2757⟩⟩,⟨⟨Z282,Z3707,Z7391,Z282⟩,⟨Z1192,Z5209,Z1192,Z1192⟩,⟨(R u72 Z2072 72),Z5724,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2860,Z6556,Z2860,Z2860⟩⟩,⟨⟨Z495,Z4904,Z7641,Z495⟩,⟨Z1363,(R (R Z5318 u20 20) u84 84),Z1363,Z1363⟩,⟨(R u109 Z2315 109),Z5966,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3030 124),Z6759,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z5004 u39 39) u103 103),Z7757,(R u108 Z607 108)⟩,⟨Z1500,Z5430,Z1500,Z1500⟩,⟨(R u113 Z2515 113),Z6146,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3273,Z6981,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,Z7271,(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z5129,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u36 Z1828 36),Z5591,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2780,Z6428,Z2780,Z2780⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3762,Z7510,(R (R Z325 u8 8) u39 39)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5234,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u108 Z2164 108),Z5748,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2881,Z6592,Z2881,Z2881⟩⟩,⟨⟨Z518,Z4922,Z7673,Z518⟩,⟨Z1402,(R (R Z5341 u20 20) u84 84),Z1402,Z1402⟩,⟨(R u45 Z2333 45),Z6006,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6820,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z714,(R (R Z5032 u39 39) u103 103),Z7786,Z714⟩,⟨(R u93 Z1533 93),Z5458,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),Z6200,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3300,Z7086,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,Z7332,(R u65 Z118 65)⟩,⟨Z1128,Z5161,Z1128,Z1128⟩,⟨Z1937,Z5634,Z1937,Z1937⟩,⟨Z2817,Z6472,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z398 72),Z3821,Z7533,(R u72 Z398 72)⟩,⟨(R u93 Z1287 93),Z5259,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2217 108),Z5813,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2934 113),Z6660,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z545,(R (R Z4940 u20 20) u84 84),Z7699,Z545⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5361 u20 20) u84 84),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2365 109),Z6048,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6844,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z778 16),Z5062,Z7836,(R u16 Z778 16)⟩,⟨(R u93 Z1581 93),Z5490,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),Z6246,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3321,Z7158,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3386,Z7227,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z908 u17 17),(R (R Z5087 u20 20) u84 84),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1656 u80 80),Z5533,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2708 113),Z6358,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z3619,Z7364,Z247⟩,⟨Z1160,(R (R Z5193 u20 20) u84 84),Z1160,Z1160⟩,⟨Z1973,(R (R Z5681 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2848,Z6528,Z2848,Z2848⟩⟩,⟨⟨Z471,Z3876,Z7592,Z471⟩,⟨Z1345,Z5292,Z1345,Z1345⟩,⟨(R u45 Z2297 45),Z5859,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,Z6714,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z576 16),Z4977,Z7738,(R u16 Z576 16)⟩,⟨(R u93 Z1488 93),(R (R Z5406 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2467 108),Z6114,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3235,Z6873,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3472,Z7254,(R u1 Z43 1)⟩,⟨Z981,Z5113,Z981,Z981⟩,⟨(R u36 Z1774 36),(R (R Z5564 u39 39) u103 103),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2764,Z6398,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z287 72),Z3713,Z7491,(R u72 Z287 72)⟩,⟨Z1197,(R (R Z5214 u39 39) u103 103),Z1197,Z1197⟩,⟨(R u109 Z2110 109),(R (R Z5730 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2869,Z6564,Z2869,Z2869⟩⟩,⟨⟨Z499,Z4908,Z7647,Z499⟩,⟨Z1374,(R (R Z5325 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u109 Z2319 109),Z5978,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3034 124),Z6768,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5008,Z7762,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5436,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),Z6156,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3280,Z7004,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,Z7285,(R u1 Z90 1)⟩,⟨Z1107,Z5136,Z1107,Z1107⟩,⟨(R u36 Z1837 36),Z5602,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2784,Z6436,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z332 72),Z3767,Z7514,(R u72 Z332 72)⟩,⟨(R u72 Z1235 72),(R (R Z5239 u39 39) u103 103),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2173 108),(R (R Z5790 u39 39) u103 103),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2886,Z6606,Z2886,Z2886⟩⟩,⟨⟨Z528,Z4926,Z7678,Z528⟩,⟨Z1409,(R (R Z5346 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u45 Z2337 45),Z6014,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6825,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R Z720 u80 80),Z5038,Z7793,(R Z720 u80 80)⟩,⟨Z1552,(R (R Z5473 u39 39) u103 103),Z1552,Z1552⟩,⟨(R u113 Z2556 113),Z6210,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3304,Z7106,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,Z7341,(R u65 Z128 65)⟩,⟨Z1134,(R (R Z5166 u39 39) u103 103),Z1134,Z1134⟩,⟨Z1948,Z5642,Z1948,Z1948⟩,⟨Z2828,Z6480,Z2828,Z2828⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3827,Z7538,(R (R u72 Z403 72) u80 80)⟩,⟨(R Z1304 u81 81),Z5263,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u108 Z2223 108),(R (R Z5821 u39 39) u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2965,Z6670,Z2965,Z2965⟩⟩,⟨⟨Z555,(R (R Z4948 u20 20) u84 84),Z7706,Z555⟩,⟨(R u124 Z1443 124),(R (R Z5366 u20 20) u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2385 45),Z6062,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3180,Z6848,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z784 16),Z5067,Z7845,(R u16 Z784 16)⟩,⟨(R u93 Z1591 93),Z5498,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2603 113),Z6256,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3334,Z7169,Z3334,Z3334⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z7233,(R u65 Z24 65)⟩,⟨Z929,Z5093,Z929,Z929⟩,⟨(R u36 Z1723 36),Z5538,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2720 113),Z6366,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3649,Z7371,(R Z268 u8 8)⟩,⟨Z1170,(R (R Z5197 u20 20) u84 84),Z1170,Z1170⟩,⟨Z2030,Z5687,Z2030,Z2030⟩,⟨Z2852,Z6536,Z2852,Z2852⟩⟩,⟨⟨Z479,Z3880,Z7625,Z479⟩,⟨Z1350,Z5301,Z1350,Z1350⟩,⟨(R u45 Z2302 45),Z5868,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3011,Z6748,Z3011,Z3011⟩⟩,⟨⟨Z593,(R (R Z4983 u39 39) u103 103),Z7743,Z593⟩,⟨(R u93 Z1492 93),(R (R Z5417 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2485 u80 80),Z6124,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3260,Z6880,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,Z7261,(R u65 Z62 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5118,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z5571,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨Z2772,Z6408,Z2772,Z2772⟩⟩,⟨⟨Z291,Z3719,Z7498,Z291⟩,⟨Z1201,Z5220,Z1201,Z1201⟩,⟨(R u109 Z2122 109),Z5736,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2873,Z6572,Z2873,Z2873⟩⟩,⟨⟨Z504,(R (R Z4913 u39 39) u103 103),Z7654,Z504⟩,⟨Z1386,(R (R Z5329 u20 20) u84 84),Z1386,Z1386⟩,⟨(R u109 Z2324 109),Z5986,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,Z6773,Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5022,Z7772,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),Z5441,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2528 49),Z6178,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3292,Z7029,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,Z7308,(R u1 Z100 1)⟩,⟨Z1117,Z5141,Z1117,Z1117⟩,⟨(R u109 Z1906 109),Z5619,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2792,Z6450,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z382 72),Z3793,Z7521,(R u72 Z382 72)⟩,⟨Z1242,Z5245,Z1242,Z1242⟩,⟨(R u108 Z2177 108),Z5796,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2890,Z6614,Z2890,Z2890⟩⟩,⟨⟨Z534,Z4931,Z7688,Z534⟩,⟨Z1413,(R (R Z5351 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u109 Z2357 109),Z6024,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6831,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u16 Z729 16),Z5052,Z7806,(R u16 Z729 16)⟩,⟨(R u29 Z1556 29),Z5480,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,Z6218,Z2575,Z2575⟩,⟨(R u124 Z3308 124),Z7112,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3579,Z7348,(R (R Z162 u8 8) u20 20)⟩,⟨Z1139,(R (R Z5171 u39 39) u103 103),Z1139,Z1139⟩,⟨Z1956,Z5654,Z1956,Z1956⟩,⟨(R Z2836 u103 103),Z6492,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z3847,Z7543,(R u1 Z408 1)⟩,⟨Z1321,(R (R Z5277 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2241,(R (R Z5827 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u124 Z2973 124),Z6680,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z560,Z4955,Z7718,Z560⟩,⟨Z1451,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),Z1451,Z1451⟩,⟨(R u45 Z2398 45),Z6070,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3195,Z6853,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z793 16),Z5072,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1595 93),Z5512,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2613 113),Z6264,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3352,Z7180,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3452,Z7240,Z35⟩,⟨(R (R Z933 u81 81) u84 84),Z5098,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1756,Z5552,Z1756,Z1756⟩,⟨Z2748,Z6378,Z2748,Z2748⟩⟩,⟨⟨(R u72 Z275 72),Z3675,Z7383,(R u72 Z275 72)⟩,⟨Z1179,(R (R Z5204 u20 20) u84 84),Z1179,Z1179⟩,⟨(R u36 Z2047 36),Z5718,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2856,Z6548,Z2856,Z2856⟩⟩,⟨⟨Z486,Z3884,Z7635,Z486⟩,⟨Z1357,Z5312,Z1357,Z1357⟩,⟨(R u45 Z2308 45),Z5958,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3023 u60 60),Z6754,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4994 u39 39) u103 103),Z7747,(R u108 Z600 108)⟩,⟨(R u93 Z1496 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),Z6134,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3266,Z6951,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,Z7267,(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z5123,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u36 Z1821 36),Z5583,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2776,Z6416,Z2776,Z2776⟩⟩,⟨⟨Z314,Z3756,Z7504,Z314⟩,⟨Z1216,(R (R Z5227 u39 39) u103 103),Z1216,Z1216⟩,⟨Z2156,Z5742,Z2156,Z2156⟩,⟨Z2877,Z6584,Z2877,Z2877⟩⟩,⟨⟨Z509,Z4917,Z7661,Z509⟩,⟨Z1393,(R (R Z5336 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2329,Z5994,Z2329,Z2329⟩,⟨(R u124 Z3082 124),Z6797,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z682 16),Z5028,Z7782,(R u16 Z682 16)⟩,⟨(R u93 Z1529 93),Z5452,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2532 49),Z6192,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u124 Z3296 124),Z7082,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,Z7312,(R u1 Z104 1)⟩,⟨Z1121,Z5146,Z1121,Z1121⟩,⟨Z1927,(R (R Z5626 u39 39) u103 103),Z1927,Z1927⟩,⟨(R Z2810 u39 39),Z6460,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 Z389 72),Z3800,Z7526,(R u72 Z389 72)⟩,⟨Z1254,(R (R Z5250 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2187,Z5803,Z2187,Z2187⟩,⟨(R u113 Z2921 113),Z6628,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z539,Z4936,Z7693,Z539⟩,⟨Z1425,(R (R Z5356 u20 20) u84 84),Z1425,Z1425⟩,⟨(R u109 Z2361 109),Z6034,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6839,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z772 u80 80),Z5058,Z7811,(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5484 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2579 49),Z6230,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3317,Z7132,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3589,Z7354,(R u1 Z195 1)⟩,⟨Z1144,Z5177,Z1144,Z1144⟩,⟨Z1962,Z5659,Z1962,Z1962⟩,⟨Z2840,Z6500,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),Z3855,Z7554,(R u65 Z441 65)⟩,⟨Z1330,Z5283,Z1330,Z1330⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z5837 u39 39) u103 103),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z2979,Z6690,Z2979,Z2979⟩⟩,⟨⟨Z564,Z4960,Z7725,Z564⟩,⟨(R Z1460 u84 84),(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2420 109),Z6084,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3207,Z6858,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R (R Z5076 u20 20) u84 84),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u16 Z1623 16),Z5520,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2617 113),Z6276,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3372,Z7203,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,Z7209,(R u1 Z5 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z5082 u20 20) u84 84),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),Z5528,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2677 u84 84) u100 100),Z6352,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,Z7360,(R u65 Z233 65)⟩,⟨Z1154,Z5188,Z1154,Z1154⟩,⟨Z1969,Z5676,Z1969,Z1969⟩,⟨Z2845,Z6520,Z2845,Z2845⟩⟩,⟨⟨Z460,Z3873,Z7576,Z460⟩,⟨Z1342,(R (R Z5288 u39 39) u103 103),Z1342,Z1342⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5849,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z2987 124),Z6704,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4971 u39 39) u103 103),Z7735,(R u16 Z570 16)⟩,⟨(R u93 Z1485 93),(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u16 Z2455 16),Z6102,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3232,Z6869,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3469,Z7251,(R u1 Z40 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z5108,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z5559 u39 39) u103 103),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2760,Z6390,Z2760,Z2760⟩⟩,⟨⟨(R u72 Z284 72),Z3708,Z7394,(R u72 Z284 72)⟩,⟨Z1193,Z5210,Z1193,Z1193⟩,⟨(R u72 Z2076 72),(R (R Z5725 u39 39) u103 103),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2864,Z6558,Z2864,Z2864⟩⟩,⟨⟨Z496,(R (R Z4905 u20 20) u84 84),Z7643,Z496⟩,⟨Z1368,(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2316 109),Z5968,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3031 124),Z6760,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u108 Z611 108),Z5005,Z7758,(R u108 Z611 108)⟩,⟨(R u29 Z1501 29),Z5432,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6148,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3274,Z6987,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,Z7278,(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u36 Z1830 36),Z5599,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2781,Z6430,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z328 72),Z3763,Z7511,(R u72 Z328 72)⟩,⟨Z1229,Z5235,Z1229,Z1229⟩,⟨(R u108 Z2165 108),Z5749,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2882,Z6596,Z2882,Z2882⟩⟩,⟨⟨Z519,Z4923,Z7674,Z519⟩,⟨Z1403,(R (R Z5343 u20 20) u84 84),Z1403,Z1403⟩,⟨(R u45 Z2334 45),Z6008,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3087 124),Z6821,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z715,(R (R Z5034 u39 39) u103 103),Z7787,Z715⟩,⟨(R u93 Z1534 93),Z5459,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z6202,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u124 Z3301 124),Z7087,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3568,Z7335,(R u65 Z125 65)⟩,⟨Z1131,Z5163,Z1131,Z1131⟩,⟨Z1940,Z5637,Z1940,Z1940⟩,⟨Z2818,Z6474,Z2818,Z2818⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3823,Z7534,(R (R u72 Z400 72) u80 80)⟩,⟨(R u93 Z1292 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2218 108),Z5816,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u113 Z2939 113),Z6662,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z546,(R (R Z4941 u20 20) u84 84),Z7700,Z546⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5362 u20 20) u84 84),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2381,Z6050,Z2381,Z2381⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6845,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z780 16),Z5064,Z7839,(R u16 Z780 16)⟩,⟨(R u93 Z1582 93),Z5493,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2590 49),Z6248,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3323,Z7159,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3390,Z7228,(R u65 Z19 65)⟩,⟨Z926,Z5089,Z926,Z926⟩,⟨(R Z1657 u80 80),(R (R Z5534 u39 39) u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2713 113),Z6360,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z256,Z3620,Z7365,Z256⟩,⟨Z1165,(R (R Z5194 u20 20) u84 84),Z1165,Z1165⟩,⟨Z1974,(R (R Z5683 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2849,Z6530,Z2849,Z2849⟩⟩,⟨⟨Z472,Z3877,Z7600,Z472⟩,⟨Z1347,Z5294,Z1347,Z1347⟩,⟨(R u45 Z2298 45),Z5862,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2991,Z6736,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z577 16),Z4978,Z7739,(R u16 Z577 16)⟩,⟨(R u93 Z1489 93),(R (R Z5411 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2472 108),Z6118,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3237,Z6874,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3475,Z7255,(R u1 Z44 1)⟩,⟨Z982,Z5114,Z982,Z982⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z5565 u39 39) u103 103),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2768,Z6400,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z288 72),Z3715,Z7492,(R u72 Z288 72)⟩,⟨Z1198,Z5215,Z1198,Z1198⟩,⟨(R u109 Z2115 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2870,Z6566,Z2870,Z2870⟩⟩,⟨⟨Z501,Z4909,Z7648,Z501⟩,⟨Z1375,(R (R Z5326 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u109 Z2320 109),Z5980,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3035 124),Z6769,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5010,Z7765,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z5437,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2525 49),Z6164,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3284,Z7022,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,Z7289,(R u1 Z91 1)⟩,⟨Z1108,Z5137,Z1108,Z1108⟩,⟨(R (R u36 Z1842 36) u44 44),Z5604,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨Z2785,Z6440,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z334 72),Z3769,Z7516,(R u72 Z334 72)⟩,⟨Z1236,Z5240,Z1236,Z1236⟩,⟨(R u108 Z2174 108),(R (R Z5792 u39 39) u103 103),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2887,Z6608,Z2887,Z2887⟩⟩,⟨⟨Z531,Z4928,Z7680,Z531⟩,⟨Z1410,(R (R Z5347 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u45 Z2338 45),Z6016,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6828,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R Z721 u80 80),Z5043,Z7803,(R Z721 u80 80)⟩,⟨Z1553,Z5475,Z1553,Z1553⟩,⟨(R u113 Z2557 113),Z6212,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3305,Z7107,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,Z7343,(R u65 Z129 65)⟩,⟨Z1135,(R (R Z5167 u39 39) u103 103),Z1135,Z1135⟩,⟨Z1950,Z5648,Z1950,Z1950⟩,⟨Z2831,Z6482,Z2831,Z2831⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3830,Z7540,(R (R u72 Z404 72) u80 80)⟩,⟨Z1307,Z5264,Z1307,Z1307⟩,⟨(R u108 Z2224 108),(R (R Z5822 u39 39) u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2967 u60 60),Z6672,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z556,(R (R Z4950 u20 20) u84 84),Z7707,Z556⟩,⟨Z1445,(R (R Z5369 u20 20) u84 84),Z1445,Z1445⟩,⟨(R u45 Z2386 45),Z6064,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3181,Z6850,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z787 16),Z5068,Z7846,(R u16 Z787 16)⟩,⟨(R u93 Z1592 93),Z5504,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2604 113),Z6258,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3337,Z7174,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,Z7234,(R u65 Z25 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5094 u39 39) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1729,Z5540,Z1729,Z1729⟩,⟨(R u113 Z2726 113),Z6368,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3656,Z7372,(R Z269 u8 8)⟩,⟨Z1172,(R (R Z5199 u20 20) u84 84),Z1172,Z1172⟩,⟨(R u36 Z2041 36),Z5694,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2853,Z6538,Z2853,Z2853⟩⟩,⟨⟨Z482,Z3881,Z7629,Z482⟩,⟨Z1354,Z5302,Z1354,Z1354⟩,⟨(R u45 Z2303 45),Z5871,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3016,Z6750,Z3016,Z3016⟩⟩,⟨⟨Z594,Z4985,Z7744,Z594⟩,⟨(R u93 Z1493 93),Z5418,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2495 49),Z6128,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3261,Z6948,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,Z7263,(R u65 Z63 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5119 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5573,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2773,Z6410,Z2773,Z2773⟩⟩,⟨⟨Z293,Z3722,Z7501,Z293⟩,⟨Z1203,Z5221,Z1203,Z1203⟩,⟨(R u109 Z2128 109),Z5737,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2874,Z6578,Z2874,Z2874⟩⟩,⟨⟨Z506,Z4914,Z7655,Z506⟩,⟨Z1389,(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),Z1389,Z1389⟩,⟨(R u109 Z2325 109),Z5988,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3079 124),Z6774,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5023,Z7773,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z5442,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2529 49),Z6180,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3293,Z7030,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,Z7309,(R u1 Z101 1)⟩,⟨Z1118,Z5142,Z1118,Z1118⟩,⟨(R (R Z1920 u97 97) u103 103),Z5621,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2796,Z6454,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z383 72),Z3794,Z7522,(R u72 Z383 72)⟩,⟨(R u72 Z1243 72),Z5246,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 Z2178 108),Z5798,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2891,Z6616,Z2891,Z2891⟩⟩,⟨⟨Z535,Z4932,Z7689,Z535⟩,⟨Z1414,(R (R Z5352 u20 20) u84 84),Z1414,Z1414⟩,⟨(R u109 Z2358 109),Z6026,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6833,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z767,Z5053,Z7807,Z767⟩,⟨(R u29 Z1557 29),(R (R Z5481 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2576 49),Z6220,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u124 Z3309 124),Z7117,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3581,Z7349,(R u72 Z172 72)⟩,⟨Z1140,Z5172,Z1140,Z1140⟩,⟨Z1957,(R (R Z5655 u39 39) u103 103),Z1957,Z1957⟩,⟨(R Z2837 u103 103),Z6494,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u1 Z420 1),Z3850,Z7544,(R u1 Z420 1)⟩,⟨Z1322,Z5278,Z1322,Z1322⟩,⟨(R u108 Z2269 108),(R (R Z5828 u39 39) u103 103),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z2975 124),Z6682,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z561,Z4957,Z7719,Z561⟩,⟨(R u124 Z1452 124),(R (R Z5384 u20 20) u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2409 109),Z6078,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3202,Z6854,Z3202,Z3202⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z5073 u20 20) u84 84),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1604,(R (R Z5513 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u113 Z2614 113),Z6270,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3353,Z7182,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3454,Z7242,(R u1 Z36 1)⟩,⟨(R Z934 u81 81),Z5101,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1757,Z5553,Z1757,Z1757⟩,⟨Z2749,Z6380,Z2749,Z2749⟩⟩,⟨⟨(R u72 Z276 72),Z3677,Z7384,(R u72 Z276 72)⟩,⟨Z1180,(R (R Z5206 u20 20) u84 84),Z1180,Z1180⟩,⟨(R (R Z2054 u8 8) u39 39),Z5719,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2857,Z6550,Z2857,Z2857⟩⟩,⟨⟨Z488,Z3885,Z7637,Z488⟩,⟨Z1358,(R (R Z5313 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u45 Z2312 45),Z5960,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3026 124),Z6755,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u108 Z601 108),Z4998,Z7754,(R u108 Z601 108)⟩,⟨(R u93 Z1497 93),Z5425,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),Z6136,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3267,Z6953,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,Z7268,(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z5125,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u36 Z1822 36),Z5586,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2777,Z6418,Z2777,Z2777⟩⟩,⟨⟨(R Z321 u8 8),Z3758,Z7506,(R Z321 u8 8)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5228,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z2157 u44 44),Z5743,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2878,Z6586,Z2878,Z2878⟩⟩,⟨⟨Z510,Z4919,Z7662,Z510⟩,⟨Z1394,(R (R Z5338 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u45 Z2330 45),Z5996,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3083 124),Z6798,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z5029 u39 39) u103 103),Z7783,(R u16 Z685 16)⟩,⟨(R u93 Z1530 93),Z5455,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),Z6194,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u124 Z3297 124),Z7083,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,Z7314,(R u65 Z115 65)⟩,⟨Z1122,Z5147,Z1122,Z1122⟩,⟨Z1928,(R (R Z5628 u39 39) u103 103),Z1928,Z1928⟩,⟨(R Z2811 u39 39),Z6462,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u72 Z391 72),Z3811,Z7528,(R u72 Z391 72)⟩,⟨(R u29 Z1255 29),Z5254,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z5805,Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z6654,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,(R (R Z4937 u20 20) u84 84),Z7695,Z541⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5357 u20 20) u84 84),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2362 109),Z6036,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6840,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z773 u80 80),Z5059,Z7814,(R Z773 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5486 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2586 49),Z6232,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3318,Z7139,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3591,Z7356,(R u65 Z221 65)⟩,⟨Z1145,Z5179,Z1145,Z1145⟩,⟨Z1963,Z5661,Z1963,Z1963⟩,⟨Z2841,Z6504,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),Z3857,Z7555,(R u65 Z446 65)⟩,⟨Z1332,Z5284,Z1332,Z1332⟩,⟨(R u108 Z2275 108),Z5839,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 Z2983 124),Z6692,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z565,Z4962,Z7726,Z565⟩,⟨(R u29 Z1470 29),(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2421 109),Z6086,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3208,Z6859,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z5077 u20 20) u84 84),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1624,Z5521,Z1624,Z1624⟩,⟨Z2628,Z6280,Z2628,Z2628⟩,⟨Z3373,Z7204,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3384,Z7217,(R u1 Z9 1)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5084 u20 20) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1654,Z5530,Z1654,Z1654⟩,⟨Z2681,Z6354,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3615,Z7361,(R u65 Z239 65)⟩,⟨Z1155,Z5189,Z1155,Z1155⟩,⟨Z1971,Z5679,Z1971,Z1971⟩,⟨Z2846,Z6522,Z2846,Z2846⟩⟩,⟨⟨Z462,Z3874,Z7577,Z462⟩,⟨Z1343,(R (R Z5290 u39 39) u103 103),Z1343,Z1343⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5852,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 Z2988 124),Z6708,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4973,Z7736,(R u16 Z571 16)⟩,⟨(R u93 Z1486 93),(R (R Z5399 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2456 u44 44),Z6106,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3233,Z6870,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3470,Z7252,(R u1 Z41 1)⟩,⟨(R Z962 u17 17),Z5109,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1763 u97 97),(R (R Z5560 u39 39) u103 103),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2762,Z6392,Z2762,Z2762⟩⟩,⟨⟨(R u72 Z285 72),Z3710,Z7489,(R u72 Z285 72)⟩,⟨Z1195,Z5211,Z1195,Z1195⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5726 u39 39) u103 103),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2867,Z6560,Z2867,Z2867⟩⟩,⟨⟨Z497,Z4906,Z7644,Z497⟩,⟨Z1369,(R (R Z5320 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u109 Z2317 109),Z5974,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3032 124),Z6763,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z612 u80 80),Z5006,Z7759,(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),Z5434,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z6150,Z2522,Z2522⟩,⟨Z3278,Z6991,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z7279,Z88⟩,⟨(R Z1091 u81 81),Z5131,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u36 Z1831 36),(R (R Z5600 u39 39) u103 103),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2782,Z6432,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z329 72),Z3764,Z7512,(R u72 Z329 72)⟩,⟨(R u72 Z1230 72),Z5236,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2166 108),Z5752,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2884,Z6598,Z2884,Z2884⟩⟩,⟨⟨Z522,Z4924,Z7676,Z522⟩,⟨Z1407,(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2335 45),Z6010,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6823,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5035 u39 39) u103 103),Z7789,(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),Z5460,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),Z6203,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u124 Z3302 124),Z7089,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,Z7337,(R u65 Z126 65)⟩,⟨Z1132,Z5164,Z1132,Z1132⟩,⟨Z1943,Z5639,Z1943,Z1943⟩,⟨Z2820,Z6476,Z2820,Z2820⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3825,Z7536,(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1293 93),Z5261,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2219 108),(R (R Z5817 u39 39) u103 103),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2942,Z6664,Z2942,Z2942⟩⟩,⟨⟨Z550,(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),Z7701,Z550⟩,⟨Z1440,(R (R Z5364 u20 20) u84 84),Z1440,Z1440⟩,⟨Z2382,Z6054,Z2382,Z2382⟩,⟨Z3158,Z6846,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z5065 u39 39) u103 103),Z7842,(R u16 Z781 16)⟩,⟨(R u93 Z1583 93),Z5495,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2591 49),Z6252,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3328,Z7162,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z7229,(R u65 Z20 65)⟩,⟨Z927,Z5090,Z927,Z927⟩,⟨(R Z1658 u80 80),Z5535,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2714 113),Z6362,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z266,Z3645,Z7366,Z266⟩,⟨Z1167,(R (R Z5195 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1975,(R (R Z5685 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2850,Z6532,Z2850,Z2850⟩⟩,⟨⟨Z475,Z3878,Z7607,Z475⟩,⟨Z1348,Z5296,Z1348,Z1348⟩,⟨(R u45 Z2299 45),Z5864,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2997,Z6738,Z2997,Z2997⟩⟩,⟨⟨Z579,Z4979,Z7740,Z579⟩,⟨(R u93 Z1490 93),(R (R Z5413 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2473 108),Z6120,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3258,Z6876,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,Z7257,(R u1 Z45 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z5115,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z5566,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2769,Z6402,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z289 72),Z3716,Z7493,(R u72 Z289 72)⟩,⟨Z1199,Z5216,Z1199,Z1199⟩,⟨(R u109 Z2116 109),Z5732,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2871,Z6568,Z2871,Z2871⟩⟩,⟨⟨Z502,Z4910,Z7651,Z502⟩,⟨Z1380,(R (R Z5327 u20 20) u84 84),Z1380,Z1380⟩,⟨(R u109 Z2321 109),Z5982,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3038,Z6770,Z3038,Z3038⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5011,Z7770,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1507 29),Z5438,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2526 49),Z6168,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3286 u60 60),Z7026,(R Z3286 u60 60),(R Z3286 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3534,Z7290,(R u1 Z92 1)⟩,⟨Z1111,Z5139,Z1111,Z1111⟩,⟨Z1871,Z5607,Z1871,Z1871⟩,⟨Z2786,Z6444,Z2786,Z2786⟩⟩,⟨⟨(R Z352 u103 103),Z3771,Z7517,(R Z352 u103 103)⟩,⟨(R u72 Z1237 72),Z5241,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2175 108),(R (R Z5794 u39 39) u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2888,Z6610,Z2888,Z2888⟩⟩,⟨⟨Z532,(R (R Z4929 u39 39) u103 103),Z7681,Z532⟩,⟨Z1411,(R (R Z5348 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u45 Z2339 45),Z6020,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3093 124),Z6829,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z722,Z5045,Z7804,Z722⟩,⟨(R u29 Z1554 29),Z5476,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2558 113),Z6214,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3306,Z7108,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3577,Z7344,(R u65 Z130 65)⟩,⟨Z1136,(R (R Z5168 u39 39) u103 103),Z1136,Z1136⟩,⟨Z1951,Z5649,Z1951,Z1951⟩,⟨(R Z2834 u103 103),Z6486,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3842,Z7541,(R (R u72 Z405 72) u80 80)⟩,⟨Z1315,Z5266,Z1315,Z1315⟩,⟨(R u108 Z2225 108),(R (R Z5824 u39 39) u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2968 u60 60),Z6674,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z557,(R (R Z4951 u20 20) u84 84),Z7708,Z557⟩,⟨(R u124 Z1446 124),(R (R Z5371 u20 20) u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2394 45),Z6066,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3182,Z6851,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z789 16),Z5069,Z7848,(R u16 Z789 16)⟩,⟨(R u93 Z1593 93),Z5505,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2605 113),Z6260,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3339,Z7177,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3430,Z7238,(R u65 Z28 65)⟩,⟨(R (R Z931 u81 81) u84 84),Z5095,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1730,Z5541,Z1730,Z1730⟩,⟨Z2731,Z6370,Z2731,Z2731⟩⟩,⟨⟨(R Z270 u8 8),Z3671,Z7373,(R Z270 u8 8)⟩,⟨Z1175,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z1175,Z1175⟩,⟨(R u36 Z2042 36),Z5704,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2854,Z6540,Z2854,Z2854⟩⟩,⟨⟨Z483,Z3882,Z7633,Z483⟩,⟨Z1355,Z5308,Z1355,Z1355⟩,⟨(R u45 Z2305 45),Z5935,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3018,Z6752,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z595 108),Z4987,Z7745,(R u108 Z595 108)⟩,⟨(R u93 Z1494 93),Z5419,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6130,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3263,Z6949,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,Z7264,(R u65 Z64 65)⟩,⟨(R Z988 u81 81),Z5120,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5575,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2774,Z6412,Z2774,Z2774⟩⟩,⟨⟨Z298,Z3733,Z7502,Z298⟩,⟨Z1205,Z5223,Z1205,Z1205⟩,⟨(R Z2133 u97 97),Z5739,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2875,Z6580,Z2875,Z2875⟩⟩,⟨⟨Z507,Z4915,Z7656,Z507⟩,⟨Z1390,(R (R Z5333 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u109 Z2326 109),Z5990,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3080 124),Z6775,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5025,Z7774,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z5443,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),Z6184,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3294,Z7039,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3545,Z7310,(R u1 Z102 1)⟩,⟨Z1119,Z5143,Z1119,Z1119⟩,⟨Z1924,Z5623,Z1924,Z1924⟩,⟨Z2802,Z6456,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z385 72),Z3795,Z7523,(R u72 Z385 72)⟩,⟨(R u72 Z1247 72),Z5247,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2180,Z5800,Z2180,Z2180⟩,⟨Z2892,Z6618,Z2892,Z2892⟩⟩,⟨⟨Z536,Z4933,Z7691,Z536⟩,⟨Z1416,(R (R Z5354 u20 20) u84 84),Z1416,Z1416⟩,⟨(R u109 Z2359 109),Z6028,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6834,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z768,Z5056,Z7808,Z768⟩,⟨(R u29 Z1564 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2577 49),Z6222,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3310,Z7128,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3582,Z7352,(R u72 Z178 72)⟩,⟨Z1142,Z5174,Z1142,Z1142⟩,⟨Z1960,Z5656,Z1960,Z1960⟩,⟨(R Z2838 u103 103),Z6496,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z3852,Z7545,(R u65 Z434 65)⟩,⟨Z1323,Z5279,Z1323,Z1323⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z5833 u39 39) u103 103),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z2976 124),Z6684,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z562,(R (R Z4958 u39 39) u103 103),Z7722,Z562⟩,⟨(R u124 Z1455 124),(R (R Z5388 u20 20) u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2411 109),Z6080,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3205,Z6855,Z3205,Z3205⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z5074 u20 20) u84 84),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1606,Z5515,Z1606,Z1606⟩,⟨(R u113 Z2615 113),Z6272,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3355,Z7183,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3455,Z7243,(R u1 Z37 1)⟩,⟨Z936,Z5104,Z936,Z936⟩,⟨(R (R Z1759 u97 97) u100 100),Z5555,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2750,Z6382,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z277 72),Z3679,Z7387,(R u72 Z277 72)⟩,⟨Z1181,(R (R Z5207 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2070,Z5721,Z2070,Z2070⟩,⟨Z2858,Z6552,Z2858,Z2858⟩⟩,⟨⟨Z491,Z3886,Z7638,Z491⟩,⟨Z1359,(R (R Z5314 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u109 Z2313 109),Z5962,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3028 124),Z6756,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z605,Z5000,Z7755,Z605⟩,⟨(R u93 Z1498 93),Z5427,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),Z6138,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3268,Z6971,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,Z7269,(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z5126,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u36 Z1824 36),Z5589,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2778,Z6420,Z2778,Z2778⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3759,Z7507,(R (R Z322 u8 8) u39 39)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5231,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z2158 u44 44),Z5745,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2879,Z6588,Z2879,Z2879⟩⟩,⟨⟨Z511,Z4920,Z7663,Z511⟩,⟨Z1396,(R (R Z5339 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u45 Z2331 45),Z5998,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6818,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z5030 u39 39) u103 103),Z7784,(R u16 Z686 16)⟩,⟨(R u93 Z1531 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z6196,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3298,Z7084,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,Z7317,(R u65 Z116 65)⟩,⟨Z1124,(R (R Z5157 u39 39) u103 103),Z1124,Z1124⟩,⟨Z1931,(R (R Z5631 u39 39) u103 103),Z1931,Z1931⟩,⟨(R Z2812 u39 39),Z6464,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u72 Z392 72),Z3813,Z7529,(R u72 Z392 72)⟩,⟨(R u93 Z1281 93),Z5256,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z5806,Z2209,Z2209⟩,⟨(R u113 Z2928 113),Z6656,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z543,(R (R Z4938 u20 20) u84 84),Z7696,Z543⟩,⟨(R Z1436 u60 60),(R (R Z5358 u20 20) u84 84),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2363 109),Z6038,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6842,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z774 u80 80),Z5060,Z7833,(R Z774 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5487 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2587 49),Z6238,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3319,Z7140,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3595,Z7357,(R u65 Z226 65)⟩,⟨Z1146,Z5181,Z1146,Z1146⟩,⟨Z1966,(R (R Z5672 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2842,Z6512,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z447 65),Z3861,Z7559,(R u65 Z447 65)⟩,⟨Z1333,(R (R Z5285 u39 39) u103 103),Z1333,Z1333⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5841,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 Z2984 124),Z6696,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4965,Z7729,(R u16 Z566 16)⟩,⟨(R u29 Z1477 29),(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2424 109),Z6090,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3209,Z6860,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z5079 u20 20) u84 84),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u16 Z1625 16),Z5523,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6286,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3375,Z7205,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3385,Z7224,(R u1 Z12 1)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5086 u20 20) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1655 u80 80),Z5531,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2682 49),Z6356,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3618,Z7362,Z244⟩,⟨Z1158,Z5192,Z1158,Z1158⟩,⟨Z1972,(R (R Z5680 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2847,Z6524,Z2847,Z2847⟩⟩,⟨⟨Z465,Z3875,Z7587,Z465⟩,⟨Z1344,(R (R Z5291 u39 39) u103 103),Z1344,Z1344⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5858,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z2989,Z6712,Z2989,Z2989⟩⟩,⟨⟨Z573,Z4975,Z7737,Z573⟩,⟨(R u93 Z1487 93),(R (R Z5404 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2466 108),Z6108,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3234,Z6872,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3471,Z7253,(R u1 Z42 1)⟩,⟨Z979,Z5111,Z979,Z979⟩,⟨Z1765,(R (R Z5562 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2763,Z6396,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z286 72),Z3712,Z7490,(R u72 Z286 72)⟩,⟨Z1196,Z5213,Z1196,Z1196⟩,⟨(R u45 Z2084 45),(R (R Z5728 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2868,Z6562,Z2868,Z2868⟩⟩,⟨⟨Z498,Z4907,Z7646,Z498⟩,⟨Z1370,(R (R Z5323 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u109 Z2318 109),Z5976,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3033 124),Z6767,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z618,Z5007,Z7761,Z618⟩,⟨(R u29 Z1504 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2523 49),Z6154,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3279,Z6996,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,Z7282,(R u1 Z89 1)⟩,⟨Z1095,Z5132,Z1095,Z1095⟩,⟨(R u36 Z1834 36),Z5601,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2783,Z6434,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z331 72),Z3765,Z7513,(R u72 Z331 72)⟩,⟨Z1231,Z5238,Z1231,Z1231⟩,⟨Z2171,(R (R Z5789 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2885,Z6600,Z2885,Z2885⟩⟩,⟨⟨Z524,Z4925,Z7677,Z524⟩,⟨Z1408,(R (R Z5345 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u45 Z2336 45),Z6012,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3089 124),Z6824,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z719 u80 80),Z5036,Z7790,(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),Z5463,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),Z6204,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u124 Z3303 124),Z7092,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3570,Z7339,(R u65 Z127 65)⟩,⟨Z1133,(R (R Z5165 u39 39) u103 103),Z1133,Z1133⟩,⟨Z1947,Z5641,Z1947,Z1947⟩,⟨Z2822,Z6478,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z402 72),Z3826,Z7537,(R u72 Z402 72)⟩,⟨(R u93 Z1299 93),Z5262,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2220 108),(R (R Z5819 u39 39) u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2946,Z6668,Z2946,Z2946⟩⟩,⟨⟨Z551,(R (R Z4947 u20 20) u84 84),Z7704,Z551⟩,⟨Z1442,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z1442,Z1442⟩,⟨(R u45 Z2383 45),Z6056,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3169,Z6847,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z783 16),Z5066,Z7844,(R u16 Z783 16)⟩,⟨(R u93 Z1590 93),Z5497,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),Z6254,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3333,Z7165,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7230,(R u65 Z21 65)⟩,⟨Z928,Z5091,Z928,Z928⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u113 Z2719 113),Z6364,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z267,Z3647,Z7369,Z267⟩,⟨Z1169,(R (R Z5196 u20 20) u84 84),Z1169,Z1169⟩,⟨Z1976,(R (R Z5686 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2851,Z6534,Z2851,Z2851⟩⟩,⟨⟨Z478,Z3879,Z7618,Z478⟩,⟨Z1349,Z5299,Z1349,Z1349⟩,⟨(R u45 Z2301 45),Z5865,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,Z6742,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z582 16),Z4980,Z7742,(R u16 Z582 16)⟩,⟨(R u93 Z1491 93),(R (R Z5414 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2478 108),Z6122,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3259,Z6877,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z61,Z3489,Z7259,Z61⟩,⟨(R (R Z984 u81 81) u84 84),Z5116,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z5568,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2771,Z6404,Z2771,Z2771⟩⟩,⟨⟨Z290,Z3718,Z7495,Z290⟩,⟨Z1200,Z5218,Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z5734,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2872,Z6570,Z2872,Z2872⟩⟩,⟨⟨Z503,Z4912,Z7652,Z503⟩,⟨Z1383,(R (R Z5328 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u109 Z2323 109),Z5984,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3043,Z6771,Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5021 u39 39) u103 103),Z7771,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5439,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2527 49),Z6170,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u124 Z3291 124),Z7027,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,Z7291,(R u1 Z99 1)⟩,⟨Z1114,(R (R Z5140 u39 39) u103 103),Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z5618,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z6448,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z380 72),Z3774,Z7518,(R u72 Z380 72)⟩,⟨(R u72 Z1241 72),Z5243,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2176 108),(R (R Z5795 u39 39) u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2889,Z6612,Z2889,Z2889⟩⟩,⟨⟨Z533,Z4930,Z7684,Z533⟩,⟨Z1412,(R (R Z5350 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u109 Z2356 109),Z6022,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6830,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z724,Z5046,Z7805,Z724⟩,⟨(R u29 Z1555 29),Z5479,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2574,Z6216,Z2574,Z2574⟩,⟨(R u124 Z3307 124),Z7109,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z141,Z3578,Z7345,Z141⟩,⟨Z1137,(R (R Z5170 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1954,Z5652,Z1954,Z1954⟩,⟨Z2835,Z6490,Z2835,Z2835⟩⟩,⟨⟨Z406,Z3843,Z7542,Z406⟩,⟨Z1316,Z5267,Z1316,Z1316⟩,⟨Z2235,(R (R Z5826 u39 39) u103 103),Z2235,Z2235⟩,⟨(R Z2970 u60 60),Z6678,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z559,Z4954,Z7711,Z559⟩,⟨(R u124 Z1449 124),(R (R Z5372 u20 20) u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2395 45),Z6068,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3183,Z6852,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z790 16),Z5071,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1594 93),Z5508,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2612 113),Z6262,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3351,Z7179,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3451,Z7239,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z932 u81 81) u84 84),Z5096,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1755,(R (R Z5551 u39 39) u103 103),Z1755,Z1755⟩,⟨Z2734,Z6372,Z2734,Z2734⟩⟩,⟨⟨(R Z273 u8 8),Z3672,Z7376,(R Z273 u8 8)⟩,⟨Z1177,(R (R Z5202 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2044,(R (R Z5717 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2855,Z6546,Z2855,Z2855⟩⟩,⟨⟨Z485,Z3883,Z7634,Z485⟩,⟨Z1356,Z5309,Z1356,Z1356⟩,⟨(R u45 Z2306 45),Z5954,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3021 u60 60),Z6753,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z599,Z4991,Z7746,Z599⟩,⟨(R u93 Z1495 93),Z5422,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),Z6132,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3264,Z6950,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,Z7266,(R u65 Z65 65)⟩,⟨Z1042,Z5121,Z1042,Z1042⟩,⟨(R u36 Z1819 36),Z5582,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2775,Z6414,Z2775,Z2775⟩⟩,⟨⟨Z300,Z3735,Z7503,Z300⟩,⟨Z1210,Z5226,Z1210,Z1210⟩,⟨Z2136,Z5741,Z2136,Z2136⟩,⟨Z2876,Z6582,Z2876,Z2876⟩⟩,⟨⟨Z508,Z4916,Z7659,Z508⟩,⟨Z1392,(R (R Z5334 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u109 Z2328 109),Z5992,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6794,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z671,Z5027,Z7775,Z671⟩,⟨(R u93 Z1528 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),Z6186,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u124 Z3295 124),Z7054,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3546,Z7311,(R u1 Z103 1)⟩,⟨Z1120,Z5144,Z1120,Z1120⟩,⟨Z1925,Z5624,Z1925,Z1925⟩,⟨Z2809,Z6458,Z2809,Z2809⟩⟩,⟨⟨(R u72 Z386 72),Z3797,Z7525,(R u72 Z386 72)⟩,⟨(R Z1249 u84 84),Z5249,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2182,Z5801,Z2182,Z2182⟩,⟨(R u49 Z2895 49),Z6620,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z537,Z4935,Z7692,Z537⟩,⟨Z1419,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),Z1419,Z1419⟩,⟨(R u109 Z2360 109),Z6030,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3100 124),Z6835,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5057 u20 20) u84 84),Z7810,(R Z771 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5483 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2578 49),Z6224,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3314,Z7131,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3585,Z7353,(R (R Z191 u84 84) u100 100)⟩,⟨Z1143,Z5176,Z1143,Z1143⟩,⟨Z1961,Z5657,Z1961,Z1961⟩,⟨(R Z2839 u103 103),Z6498,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,Z7552,(R u65 Z440 65)⟩,⟨Z1327,Z5281,Z1327,Z1327⟩,⟨(R u108 Z2272 108),(R (R Z5834 u39 39) u103 103),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2978,Z6688,Z2978,Z2978⟩⟩,⟨⟨Z563,Z4959,Z7723,Z563⟩,⟨(R u124 Z1458 124),(R (R Z5389 u20 20) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2412 109),Z6082,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3206,Z6857,Z3206,Z3206⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z5075 u20 20) u84 84),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u16 Z1616 16),Z5517,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2616 113),Z6274,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3357,Z7202,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3456,Z7248,(R u1 Z38 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z5106,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R (R Z1760 u97 97) u100 100),Z5557,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨Z2754,Z6384,Z2754,Z2754⟩⟩,⟨⟨Z281,Z3696,Z7390,Z281⟩,⟨Z1190,Z5208,Z1190,Z1190⟩,⟨(R u72 Z2071 72),Z5723,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2859,Z6554,Z2859,Z2859⟩⟩,⟨⟨Z492,Z3892,Z7639,Z492⟩,⟨Z1360,(R (R Z5316 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u109 Z2314 109),Z5964,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3029 124),Z6758,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u108 Z606 108),Z5003,Z7756,(R u108 Z606 108)⟩,⟨(R u93 Z1499 93),Z5429,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),Z6140,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3272,Z6976,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3503,Z7270,(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z5127,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u36 Z1825 36),(R (R Z5590 u39 39) u103 103),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2779,Z6426,Z2779,Z2779⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3761,Z7509,(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5233,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2159 u44 44),Z5746,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2880,Z6590,Z2880,Z2880⟩⟩,⟨⟨Z512,(R (R Z4921 u20 20) u84 84),Z7666,Z512⟩,⟨Z1400,(R (R Z5340 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u45 Z2332 45),Z6000,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3085 124),Z6819,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z696,(R (R Z5031 u39 39) u103 103),Z7785,Z696⟩,⟨(R u93 Z1532 93),Z5457,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),Z6198,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3299,Z7085,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,Z7320,(R u65 Z117 65)⟩,⟨Z1125,Z5158,Z1125,Z1125⟩,⟨Z1936,Z5632,Z1936,Z1936⟩,⟨Z2815,Z6470,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z395 72),Z3818,Z7531,(R u72 Z395 72)⟩,⟨(R u93 Z1286 93),Z5257,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2212 u44 44),Z5812,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2933 113),Z6658,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z544,(R (R Z4939 u20 20) u84 84),Z7697,Z544⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5359 u20 20) u84 84),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2364 109),Z6046,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6843,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z776,Z5061,Z7835,Z776⟩,⟨(R u93 Z1580 93),Z5488,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),Z6244,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3320,Z7148,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3596,Z7358,(R u65 Z227 65)⟩,⟨Z1147,Z5182,Z1147,Z1147⟩,⟨Z1967,Z5673,Z1967,Z1967⟩,⟨Z2843,Z6514,Z2843,Z2843⟩⟩,⟨⟨Z455,Z3866,Z7560,Z455⟩,⟨Z1335,(R (R Z5286 u39 39) u103 103),Z1335,Z1335⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5842,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z2985 124),Z6698,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z567,Z4968,Z7732,Z567⟩,⟨(R u29 Z1483 29),(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2433 u103 103),Z6098,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3211,Z6861,Z3211,Z3211⟩⟩,⟨⟨Z883,(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),Z883,Z883⟩,⟨(R u16 Z1626 16),(R (R Z5524 u39 39) u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u124 Z2659 124),Z6288,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3376,Z7206,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34572 ok34572)
